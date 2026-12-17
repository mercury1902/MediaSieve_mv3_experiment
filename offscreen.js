// Media Sieve v2.0.0 — Offscreen Blob & Stream Host
(() => {
  "use strict";

  const OFFSCREEN_TTL_MS = 15 * 60_000;
  const MAX_MSE_BYTES = 1024 * 1024 * 1024;
  const DEFAULT_MSE_OPFS_FLUSH_BYTES = 2 * 1024 * 1024;
  const MAX_MSE_GENERATIONS = 3;
  const BASE64_ALPHABET =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

  const blobStore = new Map();
  const objectUrlToToken = new Map();
  const chunkBuffers = new Map();

  // Phase 2 state: lazy stream worker + pending RPCs + MSE sessions
  let streamWorker = null;
  let reqCounter = 0;
  const pendingWorkerRequests = new Map();
  const activeStreamJobs = new Map();
  const activeZipJobs = new Map();
  const completedZipResults = new Map();
  const mseSessions = new Map();

  let tokenCounter = 0;

  function errMsg(err) {
    if (!err) return "Unknown offscreen error";
    return typeof err.message === "string" && err.message ? err.message : String(err);
  }

  function generateTokenId() {
    if (typeof crypto !== "undefined" && typeof crypto.randomUUID === "function") {
      return crypto.randomUUID();
    }
    tokenCounter += 1;
    return (
      "off_" +
      Date.now().toString(36) +
      "_" +
      tokenCounter +
      "_" +
      Math.random().toString(36).slice(2, 10)
    );
  }

  function nextReqId() {
    reqCounter += 1;
    return "req_" + Date.now().toString(36) + "_" + reqCounter;
  }

  function normalizeMime(rawMime) {
    if (typeof rawMime !== "string") return null;
    const base = rawMime.split(";")[0].trim().toLowerCase();
    return base || null;
  }

  function normalizeExt(rawExt) {
    if (typeof rawExt !== "string") return null;
    const cleaned = rawExt.trim().replace(/^\.+/, "").toLowerCase();
    return cleaned || null;
  }

  function extractParams(message) {
    if (message && typeof message.payload === "object" && message.payload !== null) {
      return Object.assign({}, message, message.payload);
    }
    return message || {};
  }

  function unrefTimer(timerId) {
    if (timerId && typeof timerId.unref === "function") {
      timerId.unref();
    }
    return timerId;
  }

  function decodeBase64PureJs(cleanBase64) {
    let normalized = cleanBase64;
    if (normalized.length % 4 === 1) {
      throw new Error("Invalid base64 length");
    }
    if (normalized.length % 4 === 2) {
      normalized += "==";
    } else if (normalized.length % 4 === 3) {
      normalized += "=";
    }

    let padding = 0;
    if (normalized.endsWith("==")) padding = 2;
    else if (normalized.endsWith("=")) padding = 1;

    const outLen = Math.floor((normalized.length * 3) / 4) - padding;
    const bytes = new Uint8Array(outLen);
    let outIdx = 0;

    for (let i = 0; i < normalized.length; i += 4) {
      const c0 = normalized.charAt(i);
      const c1 = normalized.charAt(i + 1);
      const c2 = normalized.charAt(i + 2);
      const c3 = normalized.charAt(i + 3);

      const v0 = BASE64_ALPHABET.indexOf(c0);
      const v1 = BASE64_ALPHABET.indexOf(c1);
      const v2 = c2 === "=" ? 0 : BASE64_ALPHABET.indexOf(c2);
      const v3 = c3 === "=" ? 0 : BASE64_ALPHABET.indexOf(c3);

      if (v0 < 0 || v1 < 0 || v2 < 0 || v3 < 0) {
        throw new Error("Invalid base64 character");
      }

      const triple = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
      if (outIdx < outLen) bytes[outIdx++] = (triple >> 16) & 0xff;
      if (outIdx < outLen) bytes[outIdx++] = (triple >> 8) & 0xff;
      if (outIdx < outLen) bytes[outIdx++] = triple & 0xff;
    }
    return bytes;
  }

  function decodeBase64ToBytes(rawBase64) {
    if (typeof rawBase64 !== "string") {
      throw new Error("Invalid base64 payload");
    }
    const clean = rawBase64.replace(/\s+/g, "");
    if (!clean) {
      return new Uint8Array(0);
    }
    if (typeof atob === "function") {
      let binary = atob(clean);
      const len = binary.length;
      const bytes = new Uint8Array(len);
      for (let i = 0; i < len; i += 1) {
        bytes[i] = binary.charCodeAt(i);
      }
      binary = null;
      return bytes;
    }
    return decodeBase64PureJs(clean);
  }

  function encodeUtf8Bytes(text) {
    if (typeof text !== "string") {
      throw new Error("Invalid UTF-8 payload");
    }
    if (typeof TextEncoder === "function") {
      return new TextEncoder().encode(text);
    }
    const out = [];
    for (let i = 0; i < text.length; i += 1) {
      const cp = text.codePointAt(i);
      if (cp > 0xffff) i += 1;
      if (cp < 0x80) {
        out.push(cp);
      } else if (cp < 0x800) {
        out.push(0xc0 | (cp >> 6), 0x80 | (cp & 0x3f));
      } else if (cp < 0x10000) {
        out.push(0xe0 | (cp >> 12), 0x80 | ((cp >> 6) & 0x3f), 0x80 | (cp & 0x3f));
      } else {
        out.push(
          0xf0 | (cp >> 18),
          0x80 | ((cp >> 12) & 0x3f),
          0x80 | ((cp >> 6) & 0x3f),
          0x80 | (cp & 0x3f)
        );
      }
    }
    return new Uint8Array(out);
  }

  function decodeDataUrl(dataUrl) {
    if (typeof dataUrl !== "string" || !/^data:/i.test(dataUrl)) {
      throw new Error("Invalid dataUrl");
    }
    const commaIdx = dataUrl.indexOf(",");
    if (commaIdx === -1) {
      throw new Error("Malformed dataUrl");
    }
    const header = dataUrl.slice(5, commaIdx);
    const body = dataUrl.slice(commaIdx + 1);
    const parts = header
      .split(";")
      .map((part) => part.trim())
      .filter(Boolean);
    let isBase64 = false;
    let parsedMime = null;
    for (let i = 0; i < parts.length; i += 1) {
      const part = parts[i];
      if (part.toLowerCase() === "base64") {
        isBase64 = true;
      } else if (!parsedMime && part.includes("/")) {
        parsedMime = normalizeMime(part);
      }
    }
    if (isBase64) {
      return { bytes: decodeBase64ToBytes(body), mime: parsedMime };
    }
    let decodedText = body;
    try {
      decodedText = decodeURIComponent(body);
    } catch (_) {
      decodedText = body;
    }
    return { bytes: encodeUtf8Bytes(decodedText), mime: parsedMime };
  }

  // --- OPFS Helpers ---
  function hasOpfsSupport() {
    return (
      typeof navigator !== "undefined" &&
      Boolean(navigator.storage) &&
      typeof navigator.storage.getDirectory === "function"
    );
  }

  async function removeOpfsFile(fileName) {
    if (!fileName || typeof fileName !== "string" || !hasOpfsSupport()) {
      return false;
    }
    try {
      const root = await navigator.storage.getDirectory();
      await root.removeEntry(fileName);
      return true;
    } catch (_) {
      return false;
    }
  }

  async function removeOpfsFiles(fileNames) {
    if (!Array.isArray(fileNames) || fileNames.length === 0 || !hasOpfsSupport()) {
      return;
    }
    try {
      const root = await navigator.storage.getDirectory();
      for (let i = 0; i < fileNames.length; i += 1) {
        const name = fileNames[i];
        if (!name || typeof name !== "string") continue;
        try {
          await root.removeEntry(name);
        } catch (_) {
          // Ignore missing entries
        }
      }
    } catch (_) {
      // Ignore OPFS root errors
    }
  }

  function sanitizeOpfsToken(raw) {
    const str = String(raw || "x").replace(/[^a-zA-Z0-9_-]/g, "_");
    return str.slice(0, 48) || "x";
  }

  async function readOpfsFile(fileName) {
    const root = await navigator.storage.getDirectory();
    const fh = await root.getFileHandle(fileName);
    return await fh.getFile();
  }

  async function readOpfsFileBytes(fileName) {
    if (!fileName || !hasOpfsSupport()) return new Uint8Array(0);
    const root = await navigator.storage.getDirectory();
    const fh = await root.getFileHandle(fileName);
    if (typeof fh.getFile === "function") {
      const file = await fh.getFile();
      if (file && typeof file.arrayBuffer === "function") {
        return new Uint8Array(await file.arrayBuffer());
      }
      if (file && file._buf) {
        return new Uint8Array(file._buf.buffer, file._buf.byteOffset, file._buf.byteLength);
      }
    }
    if (typeof fh.createSyncAccessHandle === "function") {
      const handle = await fh.createSyncAccessHandle();
      try {
        const size =
          typeof handle.getSize === "function" ? await Promise.resolve(handle.getSize()) : 0;
        if (size > 0 && typeof handle.read === "function") {
          const buf = new Uint8Array(size);
          await Promise.resolve(handle.read(buf, { at: 0 }));
          return buf;
        }
      } finally {
        if (typeof handle.close === "function") {
          await Promise.resolve(handle.close());
        }
      }
    }
    return new Uint8Array(0);
  }

  async function appendChunksToOpfsFile(fileName, chunks, startOffset) {
    const root = await navigator.storage.getDirectory();
    const fh = await root.getFileHandle(fileName, { create: true });
    let totalWritten = 0;

    if (typeof fh.createWritable === "function") {
      const writable = await fh.createWritable({ keepExistingData: true });
      try {
        if (typeof writable.seek === "function") {
          await Promise.resolve(writable.seek(startOffset));
        }
        for (let i = 0; i < chunks.length; i += 1) {
          const ch = chunks[i];
          if (!ch || ch.byteLength === 0) continue;
          await Promise.resolve(writable.write(ch));
          totalWritten += ch.byteLength;
        }
      } finally {
        if (typeof writable.close === "function") {
          await Promise.resolve(writable.close());
        }
      }
      return totalWritten;
    }

    if (typeof fh.createSyncAccessHandle === "function") {
      const handle = await fh.createSyncAccessHandle();
      let curOffset = startOffset;
      try {
        for (let i = 0; i < chunks.length; i += 1) {
          const ch = chunks[i];
          if (!ch || ch.byteLength === 0) continue;
          const w = await Promise.resolve(handle.write(ch, { at: curOffset }));
          const inc = typeof w === "number" ? w : ch.byteLength;
          curOffset += inc;
          totalWritten += inc;
        }
        if (typeof handle.flush === "function") {
          await Promise.resolve(handle.flush());
        }
      } finally {
        if (typeof handle.close === "function") {
          await Promise.resolve(handle.close());
        }
      }
      return totalWritten;
    }

    throw new Error("OPFS handle lacks createWritable and createSyncAccessHandle");
  }

  async function writeOpfsFileViaWritable(fileName, bytesOrChunks) {
    const root = await navigator.storage.getDirectory();
    const fh = await root.getFileHandle(fileName, { create: true });
    const list = Array.isArray(bytesOrChunks) ? bytesOrChunks : [bytesOrChunks];

    if (typeof fh.createWritable === "function") {
      const writable = await fh.createWritable();
      try {
        for (let i = 0; i < list.length; i += 1) {
          if (list[i] && list[i].byteLength > 0) {
            await Promise.resolve(writable.write(list[i]));
          }
        }
      } finally {
        if (typeof writable.close === "function") {
          await Promise.resolve(writable.close());
        }
      }
      return typeof fh.getFile === "function" ? await fh.getFile() : null;
    }

    if (typeof fh.createSyncAccessHandle === "function") {
      const handle = await fh.createSyncAccessHandle();
      let offset = 0;
      try {
        for (let i = 0; i < list.length; i += 1) {
          const ch = list[i];
          if (!ch || ch.byteLength === 0) continue;
          const w = await Promise.resolve(handle.write(ch, { at: offset }));
          offset += typeof w === "number" ? w : ch.byteLength;
        }
        if (typeof handle.flush === "function") {
          await Promise.resolve(handle.flush());
        }
      } finally {
        if (typeof handle.close === "function") {
          await Promise.resolve(handle.close());
        }
      }
      return typeof fh.getFile === "function" ? await fh.getFile() : null;
    }

    return null;
  }

  // --- BlobStore Lifecycle ---
  function detachBlobEntry(tokenId) {
    if (typeof tokenId !== "string" || !tokenId) {
      return null;
    }
    const entry = blobStore.get(tokenId);
    if (!entry) {
      return null;
    }
    if (entry.timerId != null) {
      clearTimeout(entry.timerId);
      entry.timerId = null;
    }
    if (entry.objectUrl) {
      if (objectUrlToToken.get(entry.objectUrl) === tokenId) {
        objectUrlToToken.delete(entry.objectUrl);
      }
      if (typeof URL !== "undefined" && typeof URL.revokeObjectURL === "function") {
        try {
          URL.revokeObjectURL(entry.objectUrl);
        } catch (_) {
          // Ignore revoke failures
        }
      }
    }
    blobStore.delete(tokenId);
    return entry;
  }

  function revokeBlobEntry(tokenId) {
    const entry = detachBlobEntry(tokenId);
    if (!entry) return false;
    if (entry.opfsFileName) {
      removeOpfsFile(entry.opfsFileName).catch(() => {});
    }
    return true;
  }

  function storeBlobEntry(blob, rawTokenId, hintMime, hintExt, opfsFileName = null, options = {}) {
    if (typeof URL === "undefined" || typeof URL.createObjectURL !== "function") {
      throw new Error("URL.createObjectURL unavailable");
    }

    const tokenId =
      typeof rawTokenId === "string" && rawTokenId.trim()
        ? rawTokenId.trim()
        : generateTokenId();

    if (blobStore.has(tokenId)) {
      revokeBlobEntry(tokenId);
    }

    const objectUrl = URL.createObjectURL(blob);
    const resolvedMime =
      (blob && typeof blob.type === "string" && blob.type) || hintMime || null;
    const resolvedExt = hintExt || null;
    const size = blob && typeof blob.size === "number" ? blob.size : 0;
    const resolvedOpfsName =
      typeof opfsFileName === "string" && opfsFileName ? opfsFileName : null;

    let timerId = null;
    if (!(options && options.noAutoRevoke === true)) {
      timerId = unrefTimer(
        setTimeout(() => {
          const current = blobStore.get(tokenId);
          if (current && current.timerId === timerId) {
            revokeBlobEntry(tokenId);
          }
        }, OFFSCREEN_TTL_MS)
      );
    }

    const entry = {
      tokenId,
      objectUrl,
      blob: resolvedOpfsName ? null : blob,
      size,
      mime: resolvedMime,
      ext: resolvedExt,
      opfsFileName: resolvedOpfsName,
      timerId
    };

    blobStore.set(tokenId, entry);
    objectUrlToToken.set(objectUrl, tokenId);

    const res = {
      ok: true,
      tokenId,
      objectUrl,
      byteLength: size,
      mime: resolvedMime,
      ext: resolvedExt
    };
    if (resolvedOpfsName) {
      res.opfsFileName = resolvedOpfsName;
    }
    return res;
  }

  // --- Phase 1 Handlers ---
  function handleCreateBlobUrl(params) {
    let mime = normalizeMime(params.mime);
    const ext = normalizeExt(params.ext);
    let bytes = null;

    if (typeof params.base64 === "string" && params.base64.length > 0) {
      bytes = decodeBase64ToBytes(params.base64);
    } else if (typeof params.dataUrl === "string" && params.dataUrl.length > 0) {
      const decoded = decodeDataUrl(params.dataUrl);
      bytes = decoded.bytes;
      if (!mime && decoded.mime) {
        mime = decoded.mime;
      }
    } else if (typeof params.textUtf8 === "string" && params.textUtf8.length > 0) {
      bytes = encodeUtf8Bytes(params.textUtf8);
    } else if (typeof params.dataUrl === "string") {
      return { ok: false, error: "Invalid dataUrl" };
    } else if (typeof params.base64 === "string" || typeof params.textUtf8 === "string") {
      bytes = new Uint8Array(0);
    } else {
      return { ok: false, error: "MISSING_PAYLOAD" };
    }

    const blob = new Blob([bytes], { type: mime || "" });
    bytes = null;
    return storeBlobEntry(blob, params.tokenId, mime, ext, null);
  }

  function handleChunkAppend(params) {
    const transferId =
      typeof params.transferId === "string" && params.transferId.trim()
        ? params.transferId.trim()
        : "";
    if (!transferId) {
      return { ok: false, error: "MISSING_TRANSFER_ID" };
    }
    if (typeof params.base64Chunk !== "string") {
      return { ok: false, error: "MISSING_BASE64_CHUNK" };
    }

    const chunkBytes = decodeBase64ToBytes(params.base64Chunk);
    let buf = chunkBuffers.get(transferId);
    if (!buf) {
      buf = {
        chunks: [],
        totalBytes: 0,
        mime: normalizeMime(params.mime),
        ext: normalizeExt(params.ext),
        timerId: null
      };
      chunkBuffers.set(transferId, buf);
    } else {
      if (!buf.mime && params.mime) {
        buf.mime = normalizeMime(params.mime);
      }
      if (!buf.ext && params.ext) {
        buf.ext = normalizeExt(params.ext);
      }
      if (buf.timerId != null) {
        clearTimeout(buf.timerId);
        buf.timerId = null;
      }
    }

    buf.chunks.push(chunkBytes);
    buf.totalBytes += chunkBytes.byteLength;

    let timerId = null;
    timerId = unrefTimer(
      setTimeout(() => {
        const current = chunkBuffers.get(transferId);
        if (current && current.timerId === timerId) {
          current.chunks.length = 0;
          chunkBuffers.delete(transferId);
        }
      }, OFFSCREEN_TTL_MS)
    );
    buf.timerId = timerId;

    return {
      ok: true,
      transferId,
      totalBytes: buf.totalBytes
    };
  }

  function handleChunkFinalize(params) {
    const transferId =
      typeof params.transferId === "string" && params.transferId.trim()
        ? params.transferId.trim()
        : "";
    if (!transferId) {
      return { ok: false, error: "MISSING_TRANSFER_ID" };
    }

    const buf = chunkBuffers.get(transferId);
    if (!buf) {
      return { ok: false, error: "CHUNK_BUFFER_NOT_FOUND" };
    }

    if (buf.timerId != null) {
      clearTimeout(buf.timerId);
      buf.timerId = null;
    }
    chunkBuffers.delete(transferId);

    const chunks = Array.isArray(buf.chunks) ? buf.chunks : [];
    buf.chunks = [];

    const resolvedMime = normalizeMime(params.mime) || buf.mime || null;
    const resolvedExt = normalizeExt(params.ext) || buf.ext || null;

    const blob = new Blob(chunks, { type: resolvedMime || "" });
    chunks.length = 0;

    return storeBlobEntry(blob, params.tokenId, resolvedMime, resolvedExt, null);
  }

  function validateHttpUrl(rawUrl) {
    if (typeof rawUrl !== "string") return null;
    const trimmed = rawUrl.trim();
    if (!trimmed) return null;
    try {
      const parsed = new URL(trimmed);
      if (parsed.protocol !== "http:" && parsed.protocol !== "https:") {
        return null;
      }
      return trimmed;
    } catch (_) {
      return null;
    }
  }

  async function handleFetchToBlobUrl(params) {
    const url = validateHttpUrl(params.url);
    if (!url) {
      return { ok: false, error: "INVALID_URL" };
    }
    if (typeof fetch !== "function") {
      return { ok: false, error: "FETCH_UNAVAILABLE" };
    }

    const timeoutMs =
      typeof params.timeoutMs === "number" &&
      Number.isFinite(params.timeoutMs) &&
      params.timeoutMs > 0
        ? params.timeoutMs
        : 15000;

    const controller = typeof AbortController === "function" ? new AbortController() : null;
    let timeoutId = null;
    let timedOut = false;

    if (controller) {
      timeoutId = unrefTimer(
        setTimeout(() => {
          timedOut = true;
          try {
            controller.abort();
          } catch (_) {
            // Ignore abort errors
          }
        }, timeoutMs)
      );
    }

    try {
      const fetchInit = {
        method: "GET",
        credentials: "include"
      };
      if (controller && controller.signal) {
        fetchInit.signal = controller.signal;
      }

      const res = await fetch(url, fetchInit);
      if (!res || !res.ok) {
        const status = res && typeof res.status === "number" ? res.status : 0;
        return {
          ok: false,
          error: status === 403 ? "SERVER_FORBIDDEN" : "HTTP_" + status
        };
      }

      const blob = await res.blob();
      if (!blob || !(blob.size > 0)) {
        return { ok: false, error: "EMPTY_BLOB" };
      }

      const headerMime =
        res.headers && typeof res.headers.get === "function"
          ? normalizeMime(res.headers.get("content-type"))
          : null;
      const hintMime = normalizeMime(params.mime) || headerMime || null;
      const hintExt = normalizeExt(params.ext);

      return storeBlobEntry(blob, params.tokenId, hintMime, hintExt, null);
    } catch (err) {
      if (timedOut || (err && err.name === "AbortError")) {
        return { ok: false, error: "FETCH_TIMEOUT" };
      }
      return { ok: false, error: errMsg(err) };
    } finally {
      if (timeoutId != null) {
        clearTimeout(timeoutId);
        timeoutId = null;
      }
    }
  }

  function collectRevokeWork(params) {
    const opfsToRemove = [];

    if (params.revokeAll === true) {
      let revokedCount = 0;
      const keys = Array.from(blobStore.keys());
      for (let i = 0; i < keys.length; i += 1) {
        const detached = detachBlobEntry(keys[i]);
        if (detached) {
          revokedCount += 1;
          if (detached.opfsFileName) {
            opfsToRemove.push(detached.opfsFileName);
          }
        }
      }
      objectUrlToToken.clear();
      return {
        response: { ok: true, revoked: revokedCount > 0, revokedCount },
        opfsToRemove
      };
    }

    let targetTokenId =
      typeof params.tokenId === "string" && params.tokenId.trim()
        ? params.tokenId.trim()
        : "";
    if (
      (!targetTokenId || !blobStore.has(targetTokenId)) &&
      typeof params.objectUrl === "string" &&
      params.objectUrl
    ) {
      const mapped = objectUrlToToken.get(params.objectUrl);
      if (mapped) {
        targetTokenId = mapped;
      }
    }

    const detached = targetTokenId ? detachBlobEntry(targetTokenId) : null;
    if (detached && detached.opfsFileName) {
      opfsToRemove.push(detached.opfsFileName);
    }
    if (
      typeof params.opfsFileName === "string" &&
      params.opfsFileName &&
      !opfsToRemove.includes(params.opfsFileName)
    ) {
      opfsToRemove.push(params.opfsFileName);
    }

    return {
      response: { ok: true, revoked: Boolean(detached) },
      opfsToRemove
    };
  }

  // --- Phase 2: Stream Worker RPC Bridge ---
  function sendRuntimeMessage(payload) {
    if (
      typeof chrome === "undefined" ||
      !chrome.runtime ||
      typeof chrome.runtime.sendMessage !== "function"
    ) {
      return Promise.resolve(null);
    }
    try {
      const maybePromise = chrome.runtime.sendMessage(payload);
      if (maybePromise && typeof maybePromise.then === "function") {
        return maybePromise.catch(() => null);
      }
      return Promise.resolve(maybePromise);
    } catch (_) {
      return Promise.resolve(null);
    }
  }

  function relayWorkerProgress(msg) {
    sendRuntimeMessage({
      type: "STREAM_JOB_PROGRESS",
      streamJobId: msg.streamJobId,
      percent: msg.percent,
      fetchedSegments: msg.fetchedSegments,
      totalSegments: msg.totalSegments,
      bytesWritten: msg.bytesWritten,
      phase: msg.phase
    });
  }

  function relayWorkerZipProgress(msg) {
    sendRuntimeMessage({
      type: "ZIP_JOB_PROGRESS",
      jobId: msg.jobId,
      completedItems: msg.completedItems || 0,
      failedItems: msg.failedItems || 0,
      totalItems: msg.totalItems || 0,
      zipBytesWritten: msg.zipBytesWritten || 0,
      recoveredItems: msg.recoveredItems || 0,
      splitTracksCount: msg.splitTracksCount || 0,
      activeStreamProgress: msg.activeStreamProgress || null
    });
  }

  function postWorkerRpcResponse(payload, transferables) {
    if (!streamWorker || typeof streamWorker.postMessage !== "function") {
      return;
    }
    try {
      if (Array.isArray(transferables) && transferables.length > 0) {
        streamWorker.postMessage(payload, transferables);
      } else {
        streamWorker.postMessage(payload);
      }
    } catch (_) {
      // Ignore worker post errors if terminated
    }
  }

  function toStandaloneArrayBuffer(u8) {
    if (!u8) return new ArrayBuffer(0);
    if (u8 instanceof ArrayBuffer) return u8;
    if (u8.byteOffset === 0 && u8.byteLength === u8.buffer.byteLength) {
      return u8.buffer;
    }
    return u8.slice().buffer;
  }

  async function handleWorkerRpcReadBlob(msg) {
    const tokenId = typeof msg.tokenId === "string" ? msg.tokenId.trim() : "";
    const entry = tokenId ? blobStore.get(tokenId) : null;
    if (!entry) {
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: false,
        error: "BLOB_NOT_FOUND"
      });
      return;
    }

    let buffer = null;
    if (entry.blob && typeof entry.blob.arrayBuffer === "function") {
      buffer = await entry.blob.arrayBuffer();
    } else if (entry.opfsFileName && hasOpfsSupport()) {
      const bytes = await readOpfsFileBytes(entry.opfsFileName);
      buffer = toStandaloneArrayBuffer(bytes);
    } else if (entry.objectUrl && typeof fetch === "function") {
      const res = await fetch(entry.objectUrl);
      if (!res || !res.ok) {
        throw new Error("BLOB_FETCH_FAILED");
      }
      buffer = await res.arrayBuffer();
    } else {
      throw new Error("BLOB_UNREADABLE");
    }

    const mime = entry.mime || null;
    const ext = entry.ext || null;
    const byteLength = buffer.byteLength;

    revokeBlobEntry(tokenId);

    postWorkerRpcResponse(
      {
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: true,
        buffer,
        mime,
        ext,
        byteLength
      },
      [buffer]
    );
  }

  async function handleWorkerRpcFallback(msg) {
    const bgRes = await sendRuntimeMessage({
      type: "ZIP_NEED_FALLBACK",
      jobId: msg.jobId,
      itemId: msg.itemId,
      seqNum: msg.seqNum,
      tabId: msg.tabId,
      frameId: msg.frameId,
      url: msg.url,
      localId: msg.localId,
      mime: msg.mime,
      ext: msg.ext,
      kind: msg.kind
    });

    if (!bgRes || !bgRes.ok || typeof bgRes.dataUrl !== "string") {
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: false,
        error: (bgRes && bgRes.error) || "FALLBACK_FAILED"
      });
      return;
    }

    const decoded = decodeDataUrl(bgRes.dataUrl);
    const buffer = toStandaloneArrayBuffer(decoded.bytes);
    const mime = normalizeMime(bgRes.mime) || decoded.mime || normalizeMime(msg.mime) || null;
    const ext = normalizeExt(bgRes.ext) || normalizeExt(msg.ext) || null;

    postWorkerRpcResponse(
      {
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: true,
        buffer,
        mime,
        ext,
        byteLength: buffer.byteLength
      },
      [buffer]
    );
  }

  async function handleWorkerRpcFinalizeMse(msg) {
    const captureId =
      typeof msg.captureId === "string" && msg.captureId.trim()
        ? msg.captureId.trim()
        : "";
    if (!captureId) {
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: false,
        error: "MISSING_CAPTURE_ID"
      });
      return;
    }

    const session = mseSessions.get(captureId);
    if (!session) {
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: false,
        error: "MSE_SESSION_NOT_FOUND"
      });
      return;
    }

    await session.appendQueue;

    if (session.timerId != null) {
      clearTimeout(session.timerId);
      session.timerId = null;
    }
    mseSessions.delete(captureId);

    const allTrackOpfsFiles = collectSessionOpfsFiles(session);
    const tracks = [];
    for (const track of session.tracks.values()) {
      const bestGen = pickBestTrackGeneration(track);
      if (bestGen && bestGen.totalBytes > 0) {
        tracks.push({
          trackId: track.trackId,
          kind: track.kind,
          mimeType: track.mimeType,
          opfsTrackFile: bestGen.opfsTrackFile,
          chunks: bestGen.chunks
        });
      }
    }
    session.tracks.clear();

    if (tracks.length === 0) {
      if (allTrackOpfsFiles.length > 0) {
        removeOpfsFiles(allTrackOpfsFiles).catch(() => {});
      }
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId: msg.rpcId,
        ok: false,
        error: "EMPTY_MSE_CAPTURE"
      });
      return;
    }

    postWorkerRpcResponse({
      type: "WORKER_RPC_RESPONSE",
      rpcId: msg.rpcId,
      ok: true,
      tracks,
      allTrackOpfsFiles
    });
  }

  async function handleWorkerRpcRequest(msg) {
    const rpcId = msg.rpcId;
    if (!rpcId) return;
    try {
      if (msg.action === "WORKER_RPC_READ_BLOB") {
        await handleWorkerRpcReadBlob(msg);
        return;
      }
      if (msg.action === "WORKER_RPC_FALLBACK") {
        await handleWorkerRpcFallback(msg);
        return;
      }
      if (msg.action === "WORKER_RPC_FINALIZE_MSE") {
        await handleWorkerRpcFinalizeMse(msg);
        return;
      }
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId,
        ok: false,
        error: "UNKNOWN_WORKER_RPC_ACTION"
      });
    } catch (err) {
      postWorkerRpcResponse({
        type: "WORKER_RPC_RESPONSE",
        rpcId,
        ok: false,
        error: errMsg(err)
      });
    }
  }

  async function publishZipJobFailure(jobId, errorMessage, failedItems, itemOutcomes) {
    await removeOpfsFiles(["ms_zip_" + jobId + ".part", "ms_zip_" + jobId + ".zip"]);
    const donePayload = {
      type: "ZIP_JOB_DONE",
      jobId,
      ok: false,
      error: errorMessage || "ZIP_JOB_FAILED",
      completedItems: 0,
      failedItems: Number(failedItems) || 0,
      recoveredItems: 0,
      splitTracksCount: 0,
      itemOutcomes: Array.isArray(itemOutcomes) ? itemOutcomes : []
    };
    completedZipResults.set(jobId, donePayload);
    const ack = await sendRuntimeMessage(donePayload);
    if (ack && ack.ok === true) {
      completedZipResults.delete(jobId);
    }
  }

  async function handleWorkerZipDone(msg) {
    const jobId = typeof msg.jobId === "string" ? msg.jobId : "";
    if (!jobId) return;

    const active = activeZipJobs.get(jobId);
    activeZipJobs.delete(jobId);

    if (msg.aborted || (active && active.aborted)) {
      return;
    }

    if (msg.ok) {
      try {
        let blobOrFile = null;
        let resolvedOpfsName = null;
        if (msg.opfsFileName && hasOpfsSupport()) {
          blobOrFile = await readOpfsFile(msg.opfsFileName);
          resolvedOpfsName = msg.opfsFileName;
        } else {
          const chunks = Array.isArray(msg.fallbackChunks) ? msg.fallbackChunks : [];
          blobOrFile = new Blob(chunks, { type: "application/zip" });
          if (msg.fallbackChunks) {
            msg.fallbackChunks = null;
          }
        }

        const stored = storeBlobEntry(
          blobOrFile,
          "zip_" + jobId,
          "application/zip",
          "zip",
          resolvedOpfsName,
          { noAutoRevoke: true }
        );

        const donePayload = {
          type: "ZIP_JOB_DONE",
          jobId,
          ok: true,
          tokenId: stored.tokenId,
          objectUrl: stored.objectUrl,
          opfsFileName: resolvedOpfsName,
          byteLength:
            typeof msg.byteLength === "number" ? msg.byteLength : stored.byteLength,
          entryCount: Number(msg.entryCount) || 0,
          completedItems: Number(msg.completedItems) || 0,
          failedItems: Number(msg.failedItems) || 0,
          recoveredItems: Number(msg.recoveredItems) || 0,
          splitTracksCount: Number(msg.splitTracksCount) || 0,
          itemOutcomes: Array.isArray(msg.itemOutcomes) ? msg.itemOutcomes : []
        };

        completedZipResults.set(jobId, donePayload);
        const ack = await sendRuntimeMessage(donePayload);
        if (ack && ack.ok === true) {
          completedZipResults.delete(jobId);
        }
        return;
      } catch (err) {
        await publishZipJobFailure(jobId, errMsg(err), msg.failedItems, msg.itemOutcomes);
        return;
      }
    }

    await publishZipJobFailure(jobId, msg.error, msg.failedItems, msg.itemOutcomes);
  }

  function resetWorkerWithError(reason) {
    const err = new Error(reason || "Stream worker terminated");
    for (const pending of pendingWorkerRequests.values()) {
      pending.reject(err);
    }
    pendingWorkerRequests.clear();
    for (const [jobId, zipJob] of activeZipJobs.entries()) {
      activeZipJobs.delete(jobId);
      if (!zipJob || !zipJob.aborted) {
        publishZipJobFailure(jobId, err.message, 0, []).catch(() => {});
      }
    }
    if (streamWorker && typeof streamWorker.terminate === "function") {
      try {
        streamWorker.terminate();
      } catch (_) {
        // Ignore terminate errors
      }
    }
    streamWorker = null;
  }

  function ensureStreamWorker() {
    if (streamWorker) return streamWorker;
    if (typeof Worker !== "function") {
      throw new Error("Web Worker unavailable in offscreen context");
    }
    streamWorker = new Worker("stream_worker.js");
    streamWorker.onmessage = (event) => {
      const msg = event && event.data ? event.data : event;
      if (!msg || typeof msg !== "object") return;
      if (msg.type === "WORKER_PROGRESS") {
        relayWorkerProgress(msg);
        return;
      }
      if (msg.type === "WORKER_ZIP_PROGRESS") {
        relayWorkerZipProgress(msg);
        return;
      }
      if (msg.type === "WORKER_ZIP_DONE") {
        handleWorkerZipDone(msg).catch(() => {});
        return;
      }
      if (msg.type === "WORKER_RPC_REQUEST") {
        handleWorkerRpcRequest(msg).catch(() => {});
        return;
      }
      if (msg.reqId && pendingWorkerRequests.has(msg.reqId)) {
        const pending = pendingWorkerRequests.get(msg.reqId);
        pendingWorkerRequests.delete(msg.reqId);
        pending.resolve(msg);
      }
    };
    streamWorker.onerror = (err) => {
      resetWorkerWithError(err && err.message ? err.message : "Stream worker error");
    };
    return streamWorker;
  }

  function callStreamWorker(payload) {
    const worker = ensureStreamWorker();
    const reqId = payload.reqId || nextReqId();
    const outPayload = Object.assign({}, payload, { reqId });
    return new Promise((resolve, reject) => {
      pendingWorkerRequests.set(reqId, { resolve, reject });
      try {
        worker.postMessage(outPayload);
      } catch (err) {
        pendingWorkerRequests.delete(reqId);
        reject(err);
      }
    });
  }

  async function handleInspectManifest(params) {
    const url = validateHttpUrl(params.url);
    if (!url) {
      return { ok: false, error: "INVALID_URL" };
    }
    const res = await callStreamWorker({
      type: "WORKER_INSPECT_MANIFEST",
      url,
      streamType: params.streamType || null
    });
    if (!res || !res.ok) {
      return {
        ok: false,
        drmProtected: Boolean(res && res.drmProtected),
        error: (res && res.error) || "INSPECT_FAILED"
      };
    }
    return {
      ok: true,
      streamType: res.streamType,
      drmProtected: Boolean(res.drmProtected),
      isMaster: Boolean(res.isMaster),
      variants: Array.isArray(res.variants) ? res.variants : []
    };
  }

  async function handleDownloadStream(params) {
    const url = validateHttpUrl(params.url);
    if (!url) {
      return { ok: false, error: "INVALID_URL" };
    }
    const streamJobId =
      typeof params.streamJobId === "string" && params.streamJobId.trim()
        ? params.streamJobId.trim()
        : "strm_" + generateTokenId();
    const partName = "ms_stream_" + streamJobId + ".part";
    activeStreamJobs.set(streamJobId, { opfsPartName: partName, aborted: false });

    try {
      const workerRes = await callStreamWorker({
        type: "WORKER_DOWNLOAD_STREAM",
        streamJobId,
        url,
        streamType: params.streamType || null,
        variantUrl: params.variantUrl || null,
        audioUrl: params.audioUrl || null,
        opfsFileName: params.opfsFileName || null,
        concurrency: params.concurrency || 4
      });

      if (!workerRes || !workerRes.ok) {
        await removeOpfsFile(partName);
        return {
          ok: false,
          drmProtected: Boolean(workerRes && workerRes.drmProtected),
          error: (workerRes && workerRes.error) || "STREAM_DOWNLOAD_FAILED"
        };
      }

      const ext = normalizeExt(workerRes.ext) || "mp4";
      const mime = normalizeMime(workerRes.mime) || "video/mp4";

      if (workerRes.opfsFileName && hasOpfsSupport()) {
        const file = await readOpfsFile(workerRes.opfsFileName);
        const stored = storeBlobEntry(file, params.tokenId, mime, ext, workerRes.opfsFileName);
        return {
          ok: true,
          tokenId: stored.tokenId,
          objectUrl: stored.objectUrl,
          opfsFileName: workerRes.opfsFileName,
          ext: stored.ext,
          mime: stored.mime,
          byteLength: stored.byteLength,
          totalSegments: Number(workerRes.totalSegments) || 0
        };
      }

      const chunks = Array.isArray(workerRes.fallbackChunks) ? workerRes.fallbackChunks : [];
      const blob = new Blob(chunks, { type: mime });
      if (workerRes.fallbackChunks) {
        workerRes.fallbackChunks = null;
      }
      const stored = storeBlobEntry(blob, params.tokenId, mime, ext, null);
      return {
        ok: true,
        tokenId: stored.tokenId,
        objectUrl: stored.objectUrl,
        opfsFileName: null,
        ext: stored.ext,
        mime: stored.mime,
        byteLength: stored.byteLength,
        totalSegments: Number(workerRes.totalSegments) || 0
      };
    } catch (err) {
      await removeOpfsFile(partName);
      return { ok: false, error: errMsg(err) };
    } finally {
      activeStreamJobs.delete(streamJobId);
    }
  }

  async function handleAbortStream(params) {
    const streamJobId =
      typeof params.streamJobId === "string" && params.streamJobId.trim()
        ? params.streamJobId.trim()
        : "";
    if (!streamJobId) {
      return { ok: false, error: "MISSING_STREAM_JOB_ID" };
    }

    const active = activeStreamJobs.get(streamJobId);
    const partName = (active && active.opfsPartName) || "ms_stream_" + streamJobId + ".part";
    if (active) {
      active.aborted = true;
    }

    if (streamWorker) {
      try {
        await Promise.race([
          callStreamWorker({ type: "WORKER_ABORT_STREAM", streamJobId }),
          new Promise((resolve) => unrefTimer(setTimeout(resolve, 400)))
        ]);
      } catch (_) {
        // Ignore worker abort race errors
      }
    }

    await removeOpfsFile(partName);
    activeStreamJobs.delete(streamJobId);
    return { ok: true, aborted: true, streamJobId };
  }

  async function handleSweepOrphans(params) {
    if (!hasOpfsSupport()) {
      return { ok: true, deletedCount: 0, deletedFiles: [] };
    }

    const keepSet = new Set(
      Array.isArray(params.keepOpfsFiles)
        ? params.keepOpfsFiles.filter((n) => typeof n === "string" && n)
        : []
    );

    for (const active of activeStreamJobs.values()) {
      if (active && active.opfsPartName) {
        keepSet.add(active.opfsPartName);
      }
    }
    const activeZipStreamPrefixes = [];
    const activeZipMsePrefixes = [];
    for (const [jobId, zipJob] of activeZipJobs.entries()) {
      if (zipJob && !zipJob.aborted) {
        keepSet.add("ms_zip_" + jobId + ".part");
        keepSet.add("ms_zip_" + jobId + ".zip");
        activeZipStreamPrefixes.push("ms_stream_zip_" + jobId + "_");
        if (zipJob.captureIds) {
          for (const capId of zipJob.captureIds) {
            activeZipMsePrefixes.push(
              "ms_mse_" + capId,
              "ms_mse_trk_" + sanitizeOpfsToken(capId) + "_"
            );
          }
        }
      }
    }
    for (const [jobId, completed] of completedZipResults.entries()) {
      keepSet.add("ms_zip_" + jobId + ".part");
      keepSet.add("ms_zip_" + jobId + ".zip");
      if (completed && completed.opfsFileName) {
        keepSet.add(completed.opfsFileName);
      }
    }
    for (const entry of blobStore.values()) {
      if (entry && entry.opfsFileName) {
        keepSet.add(entry.opfsFileName);
      }
    }
    for (const [captureId, session] of mseSessions.entries()) {
      keepSet.add("ms_mse_" + captureId + ".part");
      keepSet.add("ms_mse_" + captureId + "_audio.part");
      const activeTrackFiles = collectSessionOpfsFiles(session);
      for (let i = 0; i < activeTrackFiles.length; i += 1) {
        keepSet.add(activeTrackFiles[i]);
      }
    }

    const root = await navigator.storage.getDirectory();
    const deletedFiles = [];

    function isProtectedByActiveZip(name) {
      for (let i = 0; i < activeZipStreamPrefixes.length; i += 1) {
        if (name.startsWith(activeZipStreamPrefixes[i])) {
          return true;
        }
      }
      for (let i = 0; i < activeZipMsePrefixes.length; i += 1) {
        if (name.startsWith(activeZipMsePrefixes[i])) {
          return true;
        }
      }
      return false;
    }

    if (typeof root.entries === "function") {
      for await (const [name] of root.entries()) {
        if (
          typeof name === "string" &&
          (name.startsWith("ms_stream_") ||
            name.startsWith("ms_mse_") ||
            name.startsWith("ms_zip_")) &&
          !keepSet.has(name) &&
          !isProtectedByActiveZip(name)
        ) {
          try {
            await root.removeEntry(name);
            deletedFiles.push(name);
          } catch (_) {
            // Ignore remove errors
          }
        }
      }
    } else if (typeof root.keys === "function") {
      for await (const name of root.keys()) {
        if (
          typeof name === "string" &&
          (name.startsWith("ms_stream_") ||
            name.startsWith("ms_mse_") ||
            name.startsWith("ms_zip_")) &&
          !keepSet.has(name) &&
          !isProtectedByActiveZip(name)
        ) {
          try {
            await root.removeEntry(name);
            deletedFiles.push(name);
          } catch (_) {
            // Ignore remove errors
          }
        }
      }
    }

    return { ok: true, deletedCount: deletedFiles.length, deletedFiles };
  }

  // --- Phase 2: MSE Capture Assembly ---
  function inferMseTrackKind(mimeType) {
    const lower = String(mimeType || "").toLowerCase();
    if (lower.startsWith("video/")) return "video";
    if (lower.startsWith("audio/")) return "audio";
    return "unknown";
  }

  function decodeMsePayloadBytes(params) {
    if (params.data instanceof Uint8Array) return params.data;
    if (params.data instanceof ArrayBuffer) return new Uint8Array(params.data);
    if (ArrayBuffer.isView(params.data)) {
      return new Uint8Array(params.data.buffer, params.data.byteOffset, params.data.byteLength);
    }
    if (Array.isArray(params.data)) return new Uint8Array(params.data);
    if (typeof params.base64 === "string" && params.base64.length > 0) {
      return decodeBase64ToBytes(params.base64);
    }
    if (typeof params.base64Chunk === "string" && params.base64Chunk.length > 0) {
      return decodeBase64ToBytes(params.base64Chunk);
    }
    if (typeof params.base64 === "string" || typeof params.base64Chunk === "string") {
      return new Uint8Array(0);
    }
    throw new Error("Missing MSE append payload");
  }

  function collectSessionOpfsFiles(session) {
    const files = [];
    if (!session || !session.tracks) return files;
    for (const track of session.tracks.values()) {
      if (!track || !track.generations) continue;
      for (const genEntry of track.generations.values()) {
        if (genEntry && genEntry.opfsTrackFile) {
          files.push(genEntry.opfsTrackFile);
        }
      }
    }
    return files;
  }

  function createGenerationEntry(gen) {
    return {
      gen,
      chunks: [],
      pendingBytes: 0,
      totalBytes: 0,
      mediaChunks: 0,
      mediaBytes: 0,
      opfsTrackFile: null,
      opfsWrittenBytes: 0
    };
  }

  function createTrackRecord(trackId, mimeType) {
    return {
      trackId,
      mimeType: typeof mimeType === "string" ? mimeType : "",
      kind: inferMseTrackKind(mimeType),
      activeGen: 0,
      generations: new Map()
    };
  }

  function refreshMseSessionTimer(session) {
    if (session.timerId != null) {
      clearTimeout(session.timerId);
      session.timerId = null;
    }
    let timerId = null;
    timerId = unrefTimer(
      setTimeout(() => {
        const current = mseSessions.get(session.captureId);
        if (current && current.timerId === timerId) {
          const staleOpfs = collectSessionOpfsFiles(current);
          current.tracks.clear();
          mseSessions.delete(session.captureId);
          if (staleOpfs.length > 0) {
            removeOpfsFiles(staleOpfs).catch(() => {});
          }
        }
      }, OFFSCREEN_TTL_MS)
    );
    session.timerId = timerId;
  }

  function getOrCreateMseSession(captureId) {
    let session = mseSessions.get(captureId);
    if (!session) {
      session = {
        captureId,
        tracks: new Map(),
        totalBytes: 0,
        appendQueue: Promise.resolve(),
        timerId: null
      };
      mseSessions.set(captureId, session);
    }
    refreshMseSessionTimer(session);
    return session;
  }

  function enqueueSessionOp(session, fn) {
    const run = session.appendQueue.then(() => fn());
    session.appendQueue = run.catch(() => {});
    return run;
  }

  function handleMseInit(params) {
    const captureId =
      typeof params.captureId === "string" && params.captureId.trim()
        ? params.captureId.trim()
        : "";
    if (!captureId) {
      return { ok: false, error: "MISSING_CAPTURE_ID" };
    }
    const session = getOrCreateMseSession(captureId);
    if (params.trackId) {
      const trackId = String(params.trackId);
      if (!session.tracks.has(trackId)) {
        session.tracks.set(trackId, createTrackRecord(trackId, params.mimeType));
      }
    }
    return { ok: true, captureId };
  }

  async function handleMseAppend(params) {
    const captureId =
      typeof params.captureId === "string" && params.captureId.trim()
        ? params.captureId.trim()
        : "";
    if (!captureId) {
      return { ok: false, error: "MISSING_CAPTURE_ID" };
    }

    const bytes = decodeMsePayloadBytes(params);
    const session = getOrCreateMseSession(captureId);

    return enqueueSessionOp(session, async () => {
      refreshMseSessionTimer(session);

      if (session.totalBytes + bytes.byteLength > MAX_MSE_BYTES) {
        return { ok: false, error: "MSE_CAPTURE_TOO_LARGE" };
      }

      const trackId = params.trackId ? String(params.trackId) : "default";
      let track = session.tracks.get(trackId);
      if (!track) {
        track = createTrackRecord(trackId, params.mimeType);
        session.tracks.set(trackId, track);
      } else if (typeof params.mimeType === "string" && params.mimeType) {
        if (!track.mimeType || params.reinit === true) {
          track.mimeType = params.mimeType;
          track.kind = inferMseTrackKind(params.mimeType);
        }
      }

      let gen = track.activeGen || 0;
      if (
        typeof params.generation === "number" &&
        Number.isFinite(params.generation) &&
        params.generation >= 0
      ) {
        gen = Math.floor(params.generation);
      } else if (params.reinit === true) {
        gen = (track.activeGen || 0) + 1;
      }
      track.activeGen = gen;

      let genEntry = track.generations.get(gen);
      if (!genEntry) {
        genEntry = createGenerationEntry(gen);
        track.generations.set(gen, genEntry);

        // Cap generations per track to last MAX_MSE_GENERATIONS (3), deleting evicted OPFS temp files
        if (track.generations.size > MAX_MSE_GENERATIONS) {
          const sortedGens = Array.from(track.generations.keys()).sort((a, b) => a - b);
          const toRemoveOpfs = [];
          while (track.generations.size > MAX_MSE_GENERATIONS && sortedGens.length > 0) {
            const oldestGen = sortedGens.shift();
            if (oldestGen === gen) continue;
            const evicted = track.generations.get(oldestGen);
            track.generations.delete(oldestGen);
            if (evicted) {
              session.totalBytes = Math.max(0, session.totalBytes - (evicted.totalBytes || 0));
              evicted.chunks.length = 0;
              if (evicted.opfsTrackFile) {
                toRemoveOpfs.push(evicted.opfsTrackFile);
              }
            }
          }
          if (toRemoveOpfs.length > 0) {
            await removeOpfsFiles(toRemoveOpfs);
          }
        }
      }

      genEntry.chunks.push(bytes);
      genEntry.pendingBytes += bytes.byteLength;
      genEntry.totalBytes += bytes.byteLength;
      if (params.isInit !== true) {
        genEntry.mediaChunks += 1;
        genEntry.mediaBytes += bytes.byteLength;
      }
      session.totalBytes += bytes.byteLength;

      const flushThreshold =
        Number(params.flushThresholdBytes) > 0
          ? Number(params.flushThresholdBytes)
          : DEFAULT_MSE_OPFS_FLUSH_BYTES;

      if (hasOpfsSupport() && genEntry.pendingBytes >= flushThreshold) {
        const opfsTrackFile =
          genEntry.opfsTrackFile ||
          "ms_mse_trk_" +
            sanitizeOpfsToken(captureId) +
            "_" +
            sanitizeOpfsToken(trackId) +
            "_g" +
            gen +
            ".part";
        try {
          const written = await appendChunksToOpfsFile(
            opfsTrackFile,
            genEntry.chunks,
            genEntry.opfsWrittenBytes
          );
          genEntry.opfsTrackFile = opfsTrackFile;
          genEntry.opfsWrittenBytes += written;
          genEntry.chunks = [];
          genEntry.pendingBytes = 0;
        } catch (_) {
          // Keep chunks in RAM if OPFS flush fails in constrained environment
        }
      }

      return {
        ok: true,
        captureId,
        trackId,
        generation: gen,
        totalBytes: session.totalBytes,
        flushedToOpfs: Boolean(genEntry.opfsTrackFile)
      };
    });
  }

  function pickBestTrackGeneration(track) {
    if (!track || !track.generations || track.generations.size === 0) return null;
    const candidates = Array.from(track.generations.values()).filter((g) => g && g.totalBytes > 0);
    if (candidates.length === 0) return null;

    const withMedia = candidates.filter((g) => g.mediaChunks > 0);
    const pool = withMedia.length > 0 ? withMedia : candidates;
    pool.sort((a, b) => {
      if (withMedia.length > 0) {
        if (b.mediaBytes !== a.mediaBytes) return b.mediaBytes - a.mediaBytes;
      } else {
        if (b.totalBytes !== a.totalBytes) return b.totalBytes - a.totalBytes;
      }
      return b.gen - a.gen;
    });
    return pool[0];
  }

  function concatUint8ArraysLocal(arrays) {
    if (typeof MediaSieveMuxer !== "undefined" && MediaSieveMuxer.concatUint8Arrays) {
      return MediaSieveMuxer.concatUint8Arrays(arrays);
    }
    let total = 0;
    for (let i = 0; i < arrays.length; i += 1) {
      if (arrays[i]) total += arrays[i].byteLength;
    }
    const out = new Uint8Array(total);
    let offset = 0;
    for (let i = 0; i < arrays.length; i += 1) {
      if (!arrays[i] || arrays[i].byteLength === 0) continue;
      out.set(arrays[i], offset);
      offset += arrays[i].byteLength;
    }
    return out;
  }

  function isWebmBytesLocal(bytes) {
    if (typeof MediaSieveMuxer !== "undefined" && MediaSieveMuxer.isWebm) {
      return MediaSieveMuxer.isWebm(bytes);
    }
    return (
      bytes &&
      bytes.byteLength >= 4 &&
      bytes[0] === 0x1a &&
      bytes[1] === 0x45 &&
      bytes[2] === 0xdf &&
      bytes[3] === 0xa3
    );
  }

  function isIsoBmffBytesLocal(bytes) {
    if (typeof MediaSieveMuxer !== "undefined" && MediaSieveMuxer.isIsoBmff) {
      return MediaSieveMuxer.isIsoBmff(bytes);
    }
    return false;
  }

  function inferLocalContainerFormat(bytes, mimeType) {
    if (isIsoBmffBytesLocal(bytes)) return "fmp4";
    if (isWebmBytesLocal(bytes)) return "webm";
    const lower = String(mimeType || "").toLowerCase();
    if (lower.includes("webm")) return "webm";
    if (lower.includes("mp4") || lower.includes("m4a") || lower.includes("m4v")) return "fmp4";
    return "unknown";
  }

  async function loadLocalMseTrackBytes(track) {
    const parts = [];
    if (track && track.opfsTrackFile && hasOpfsSupport()) {
      const opfsBytes = await readOpfsFileBytes(track.opfsTrackFile);
      if (opfsBytes && opfsBytes.byteLength > 0) {
        parts.push(opfsBytes);
      }
    }
    if (track && Array.isArray(track.chunks)) {
      for (let i = 0; i < track.chunks.length; i += 1) {
        if (track.chunks[i] && track.chunks[i].byteLength > 0) {
          parts.push(track.chunks[i]);
        }
      }
    }
    if (parts.length === 0) return new Uint8Array(0);
    if (parts.length === 1) return parts[0];
    return concatUint8ArraysLocal(parts);
  }

  function tryPlanStandardMp4Local(options) {
    if (
      typeof MediaSieveMuxer === "undefined" ||
      typeof MediaSieveMuxer.planStandardMp4FromFmp4Tracks !== "function"
    ) {
      return null;
    }
    try {
      return MediaSieveMuxer.planStandardMp4FromFmp4Tracks(options);
    } catch (_) {
      return null;
    }
  }

  function planToSpansLocal(plan) {
    return [plan.ftypBytes, plan.moovBytes, plan.mdatHeaderBytes, ...plan.payloadSpans];
  }

  async function muxMseTracksLocally(tracks) {
    const loadedTracks = [];
    for (let i = 0; i < tracks.length; i += 1) {
      const t = tracks[i];
      const bytes = await loadLocalMseTrackBytes(t);
      if (bytes.byteLength > 0) {
        loadedTracks.push({
          trackId: t.trackId,
          kind: t.kind,
          mimeType: t.mimeType,
          bytes
        });
      }
    }
    if (loadedTracks.length === 0) {
      return null;
    }

    const videoTrack = loadedTracks.find((t) => t.kind === "video") || null;
    const audioTrack = loadedTracks.find((t) => t.kind === "audio") || null;

    if (videoTrack && audioTrack) {
      const vBytes = videoTrack.bytes;
      const aBytes = audioTrack.bytes;
      const vIsIso = isIsoBmffBytesLocal(vBytes);
      const aIsIso = isIsoBmffBytesLocal(aBytes);
      const vIsWebm = isWebmBytesLocal(vBytes);
      const aIsWebm = isWebmBytesLocal(aBytes);

      // Scenario A: fMP4 + fMP4 -> Standard MP4 (+faststart), fallback to Fmp4TrackMerger
      if (typeof MediaSieveMuxer !== "undefined" && vIsIso && aIsIso) {
        const vParsed = MediaSieveMuxer.extractIsoInitAndFragments(vBytes);
        const aParsed = MediaSieveMuxer.extractIsoInitAndFragments(aBytes);
        if (vParsed.initBytes && aParsed.initBytes) {
          const plan = tryPlanStandardMp4Local({
            videoInit: vParsed.initBytes,
            videoFragments: vParsed.fragments,
            audioInit: aParsed.initBytes,
            audioFragments: aParsed.fragments
          });
          if (plan) {
            return {
              chunks: planToSpansLocal(plan),
              ext: "mp4",
              mime: "video/mp4",
              splitTracks: false,
              companionAudio: null
            };
          }
          const merger = new MediaSieveMuxer.Fmp4TrackMerger();
          const outParts = [merger.mergeInit(vParsed.initBytes, aParsed.initBytes)];
          const maxLen = Math.max(vParsed.fragments.length, aParsed.fragments.length);
          for (let i = 0; i < maxLen; i += 1) {
            if (i < vParsed.fragments.length) {
              outParts.push(merger.processVideoFragment(vParsed.fragments[i]));
            }
            if (i < aParsed.fragments.length) {
              outParts.push(merger.processAudioFragment(aParsed.fragments[i]));
            }
          }
          return {
            chunks: outParts,
            ext: "mp4",
            mime: "video/mp4",
            splitTracks: false,
            companionAudio: null
          };
        }
      }

      // Scenario B: WebM + WebM
      if (
        typeof MediaSieveMuxer !== "undefined" &&
        MediaSieveMuxer.WebmTrackMerger &&
        vIsWebm &&
        aIsWebm
      ) {
        let mergedWebm = null;
        try {
          mergedWebm = MediaSieveMuxer.WebmTrackMerger.mergeToChunks(vBytes, aBytes);
        } catch (_) {
          mergedWebm = null;
        }
        if (mergedWebm && mergedWebm.initSegment && mergedWebm.initSegment.byteLength > 0) {
          return {
            chunks: [mergedWebm.initSegment, ...mergedWebm.clusters],
            ext: "webm",
            mime: "video/webm",
            splitTracks: false,
            companionAudio: null
          };
        }
      }

      // Scenario C: Mixed Containers — preserve BOTH video and audio (flatten any fMP4 track)!
      const vFmt = inferLocalContainerFormat(vBytes, videoTrack.mimeType);
      const aFmt = inferLocalContainerFormat(aBytes, audioTrack.mimeType);
      const vExt = vFmt === "webm" ? "webm" : "mp4";
      const vMime = vFmt === "webm" ? "video/webm" : "video/mp4";
      const aExt = aFmt === "webm" ? "webm" : "m4a";
      const aMime = aFmt === "webm" ? "audio/webm" : "audio/mp4";

      let vChunks = [vBytes];
      if (typeof MediaSieveMuxer !== "undefined" && vIsIso) {
        const vp = MediaSieveMuxer.extractIsoInitAndFragments(vBytes);
        if (vp.initBytes && vp.fragments.length > 0) {
          const vPlan = tryPlanStandardMp4Local({
            videoInit: vp.initBytes,
            videoFragments: vp.fragments
          });
          if (vPlan) vChunks = planToSpansLocal(vPlan);
        }
      }

      let aChunks = [aBytes];
      if (typeof MediaSieveMuxer !== "undefined" && aIsIso) {
        const ap = MediaSieveMuxer.extractIsoInitAndFragments(aBytes);
        if (ap.initBytes && ap.fragments.length > 0) {
          const aPlan = tryPlanStandardMp4Local({
            audioInit: ap.initBytes,
            audioFragments: ap.fragments
          });
          if (aPlan) aChunks = planToSpansLocal(aPlan);
        }
      }

      return {
        chunks: vChunks,
        ext: vExt,
        mime: vMime,
        splitTracks: true,
        companionAudio: {
          chunks: aChunks,
          ext: aExt,
          mime: aMime
        }
      };
    }

    // Single-track MSE
    const chosen = videoTrack || audioTrack || loadedTracks[0];
    const fmt = inferLocalContainerFormat(chosen.bytes, chosen.mimeType);
    const isWebmTrack = fmt === "webm";
    const isAudioOnly = chosen.kind === "audio";
    const ext = isWebmTrack ? "webm" : isAudioOnly ? "m4a" : "mp4";
    const mime = isWebmTrack
      ? isAudioOnly
        ? "audio/webm"
        : "video/webm"
      : isAudioOnly
        ? "audio/mp4"
        : "video/mp4";

    let singleChunks = [chosen.bytes];
    if (typeof MediaSieveMuxer !== "undefined" && !isWebmTrack && isIsoBmffBytesLocal(chosen.bytes)) {
      const parsed = MediaSieveMuxer.extractIsoInitAndFragments(chosen.bytes);
      if (parsed.initBytes && parsed.fragments.length > 0) {
        const singlePlan = tryPlanStandardMp4Local(
          isAudioOnly
            ? { audioInit: parsed.initBytes, audioFragments: parsed.fragments }
            : { videoInit: parsed.initBytes, videoFragments: parsed.fragments }
        );
        if (singlePlan) singleChunks = planToSpansLocal(singlePlan);
      }
    }

    return {
      chunks: singleChunks,
      ext,
      mime,
      splitTracks: false,
      companionAudio: null
    };
  }

  async function finalizeCompanionAudioResult(companion) {
    if (!companion) return null;
    const aExt = normalizeExt(companion.ext) || "m4a";
    const aMime = normalizeMime(companion.mime) || "audio/mp4";
    if (companion.opfsFileName && hasOpfsSupport()) {
      const aFile = await readOpfsFile(companion.opfsFileName);
      const aStored = storeBlobEntry(aFile, null, aMime, aExt, companion.opfsFileName);
      return {
        tokenId: aStored.tokenId,
        objectUrl: aStored.objectUrl,
        opfsFileName: companion.opfsFileName,
        ext: aStored.ext,
        mime: aStored.mime,
        byteLength: aStored.byteLength
      };
    }
    const aChunks = Array.isArray(companion.fallbackChunks)
      ? companion.fallbackChunks
      : Array.isArray(companion.chunks)
        ? companion.chunks
        : [];
    const aBlob = new Blob(aChunks, { type: aMime });
    const aStored = storeBlobEntry(aBlob, null, aMime, aExt, null);
    return {
      tokenId: aStored.tokenId,
      objectUrl: aStored.objectUrl,
      opfsFileName: null,
      ext: aStored.ext,
      mime: aStored.mime,
      byteLength: aStored.byteLength
    };
  }

  async function handleMseFinalize(params) {
    const captureId =
      typeof params.captureId === "string" && params.captureId.trim()
        ? params.captureId.trim()
        : "";
    if (!captureId) {
      return { ok: false, error: "MISSING_CAPTURE_ID" };
    }

    const session = mseSessions.get(captureId);
    if (!session) {
      return { ok: false, error: "MSE_SESSION_NOT_FOUND" };
    }

    // Drain any in-flight OFFSCREEN_MSE_APPEND OPFS flushes for this capture before finalizing
    await session.appendQueue;

    if (session.timerId != null) {
      clearTimeout(session.timerId);
      session.timerId = null;
    }
    mseSessions.delete(captureId);

    const allTrackOpfsFiles = collectSessionOpfsFiles(session);
    const tracks = [];
    for (const track of session.tracks.values()) {
      const bestGen = pickBestTrackGeneration(track);
      if (bestGen && bestGen.totalBytes > 0) {
        tracks.push({
          trackId: track.trackId,
          kind: track.kind,
          mimeType: track.mimeType,
          opfsTrackFile: bestGen.opfsTrackFile,
          chunks: bestGen.chunks
        });
      }
    }
    session.tracks.clear();

    try {
      if (tracks.length === 0) {
        return { ok: false, error: "EMPTY_MSE_CAPTURE" };
      }

      // Prefer streamWorker whenever Worker is available (offloads heavy muxing & OPFS SyncAccessHandle)
      if (typeof Worker === "function") {
        try {
          const workerRes = await callStreamWorker({
            type: "WORKER_MUX_MSE",
            captureId,
            tracks
          });
          if (workerRes && workerRes.ok) {
            const ext = normalizeExt(workerRes.ext) || "mp4";
            const mime = normalizeMime(workerRes.mime) || "video/mp4";
            const isSplit = Boolean(workerRes.splitTracks && workerRes.companionAudio);
            const companionAudio = isSplit
              ? await finalizeCompanionAudioResult(workerRes.companionAudio)
              : null;

            if (workerRes.opfsFileName && hasOpfsSupport()) {
              const file = await readOpfsFile(workerRes.opfsFileName);
              const stored = storeBlobEntry(file, params.tokenId, mime, ext, workerRes.opfsFileName);
              return {
                ok: true,
                tokenId: stored.tokenId,
                objectUrl: stored.objectUrl,
                opfsFileName: workerRes.opfsFileName,
                ext: stored.ext,
                mime: stored.mime,
                byteLength: stored.byteLength,
                splitTracks: isSplit,
                companionAudio
              };
            }

            const chunks = Array.isArray(workerRes.fallbackChunks) ? workerRes.fallbackChunks : [];
            const blob = new Blob(chunks, { type: mime });
            const stored = storeBlobEntry(blob, params.tokenId, mime, ext, null);
            return {
              ok: true,
              tokenId: stored.tokenId,
              objectUrl: stored.objectUrl,
              opfsFileName: null,
              ext: stored.ext,
              mime: stored.mime,
              byteLength: stored.byteLength,
              splitTracks: isSplit,
              companionAudio
            };
          }
          if (workerRes && workerRes.error && workerRes.error !== "UNKNOWN_WORKER_ACTION") {
            return { ok: false, error: workerRes.error };
          }
        } catch (_) {
          // Fall back cleanly to local muxing if Worker is unavailable or mock doesn't support WORKER_MUX_MSE
        }
      }

      const assembled = await muxMseTracksLocally(tracks);
      if (!assembled) {
        return { ok: false, error: "EMPTY_MSE_CAPTURE" };
      }

      let opfsFileName = null;
      let blobOrFile = null;

      if (hasOpfsSupport()) {
        const targetName = "ms_mse_" + captureId + "." + assembled.ext;
        const opfsFile = await writeOpfsFileViaWritable(targetName, assembled.chunks);
        if (opfsFile) {
          opfsFileName = targetName;
          blobOrFile = opfsFile;
        }
      }

      if (!blobOrFile) {
        blobOrFile = new Blob(assembled.chunks, { type: assembled.mime });
      }
      assembled.chunks = null;

      let companionAudio = null;
      if (assembled.splitTracks && assembled.companionAudio) {
        let aOpfsFileName = null;
        let aBlobOrFile = null;
        if (hasOpfsSupport()) {
          const aTargetName = "ms_mse_" + captureId + "_audio." + assembled.companionAudio.ext;
          const aOpfsFile = await writeOpfsFileViaWritable(
            aTargetName,
            assembled.companionAudio.chunks
          );
          if (aOpfsFile) {
            aOpfsFileName = aTargetName;
            aBlobOrFile = aOpfsFile;
          }
        }
        if (!aBlobOrFile) {
          aBlobOrFile = new Blob(assembled.companionAudio.chunks, {
            type: assembled.companionAudio.mime
          });
        }
        assembled.companionAudio.chunks = null;
        const aStored = storeBlobEntry(
          aBlobOrFile,
          null,
          assembled.companionAudio.mime,
          assembled.companionAudio.ext,
          aOpfsFileName
        );
        companionAudio = {
          tokenId: aStored.tokenId,
          objectUrl: aStored.objectUrl,
          opfsFileName: aOpfsFileName,
          ext: aStored.ext,
          mime: aStored.mime,
          byteLength: aStored.byteLength
        };
      }

      const stored = storeBlobEntry(
        blobOrFile,
        params.tokenId,
        assembled.mime,
        assembled.ext,
        opfsFileName
      );
      return {
        ok: true,
        tokenId: stored.tokenId,
        objectUrl: stored.objectUrl,
        opfsFileName,
        ext: stored.ext,
        mime: stored.mime,
        byteLength: stored.byteLength,
        splitTracks: Boolean(assembled.splitTracks && companionAudio),
        companionAudio
      };
    } finally {
      if (allTrackOpfsFiles.length > 0) {
        await removeOpfsFiles(allTrackOpfsFiles);
      }
    }
  }

  // --- Phase 3: ZIP Job Host ---
  async function handleZipStart(params) {
    const jobId =
      typeof params.jobId === "string" && params.jobId.trim() ? params.jobId.trim() : "";
    if (!jobId) {
      return { ok: false, error: "MISSING_JOB_ID" };
    }
    const padWidth =
      typeof params.padWidth === "number" && Number.isFinite(params.padWidth)
        ? params.padWidth
        : 2;
    const expectedTotal =
      typeof params.expectedTotal === "number" && Number.isFinite(params.expectedTotal)
        ? params.expectedTotal
        : 0;

    completedZipResults.delete(jobId);
    activeZipJobs.set(jobId, {
      jobId,
      padWidth,
      expectedTotal,
      aborted: false,
      captureIds: new Set()
    });

    const res = await callStreamWorker({
      type: "WORKER_START_ZIP",
      jobId,
      padWidth,
      expectedTotal
    });
    if (!res || !res.ok) {
      activeZipJobs.delete(jobId);
      return { ok: false, error: (res && res.error) || "ZIP_START_FAILED" };
    }
    return { ok: true, jobId };
  }

  async function handleZipAppendItems(params) {
    const jobId =
      typeof params.jobId === "string" && params.jobId.trim() ? params.jobId.trim() : "";
    if (!jobId) {
      return { ok: false, error: "MISSING_JOB_ID" };
    }
    const items = Array.isArray(params.items) ? params.items : [];
    const zipJob = activeZipJobs.get(jobId);
    if (zipJob) {
      if (!zipJob.captureIds) {
        zipJob.captureIds = new Set();
      }
      for (let i = 0; i < items.length; i += 1) {
        const item = items[i];
        if (item && item.captureId) {
          zipJob.captureIds.add(item.captureId);
        }
      }
    }
    const padWidth =
      typeof params.padWidth === "number" && Number.isFinite(params.padWidth)
        ? params.padWidth
        : undefined;
    const isFinalChunk = Boolean(params.isFinalChunk);

    const res = await callStreamWorker({
      type: "WORKER_APPEND_ZIP_ITEMS",
      jobId,
      padWidth,
      items,
      isFinalChunk
    });
    if (!res || !res.ok) {
      return { ok: false, error: (res && res.error) || "ZIP_APPEND_FAILED" };
    }
    return {
      ok: true,
      jobId,
      queued: typeof res.queued === "number" ? res.queued : items.length
    };
  }

  async function handleZipSeal(params) {
    const jobId =
      typeof params.jobId === "string" && params.jobId.trim() ? params.jobId.trim() : "";
    if (!jobId) {
      return { ok: false, error: "MISSING_JOB_ID" };
    }
    const res = await callStreamWorker({
      type: "WORKER_SEAL_ZIP",
      jobId
    });
    if (!res || !res.ok) {
      return { ok: false, error: (res && res.error) || "ZIP_SEAL_FAILED" };
    }
    return { ok: true, jobId };
  }

  async function handleZipAbort(params) {
    const jobId =
      typeof params.jobId === "string" && params.jobId.trim() ? params.jobId.trim() : "";
    if (!jobId) {
      return { ok: false, error: "MISSING_JOB_ID" };
    }

    const active = activeZipJobs.get(jobId);
    if (active) {
      active.aborted = true;
    }

    if (streamWorker) {
      try {
        await Promise.race([
          callStreamWorker({ type: "WORKER_ABORT_ZIP", jobId }),
          new Promise((resolve) => unrefTimer(setTimeout(resolve, 400)))
        ]);
      } catch (_) {
        // Ignore worker abort race errors
      }
    }

    activeZipJobs.delete(jobId);
    completedZipResults.delete(jobId);
    if (blobStore.has("zip_" + jobId)) {
      revokeBlobEntry("zip_" + jobId);
    }
    await removeOpfsFiles(["ms_zip_" + jobId + ".part", "ms_zip_" + jobId + ".zip"]);
    return { ok: true, aborted: true, jobId };
  }

  function handleZipStatus(params) {
    const jobId =
      typeof params.jobId === "string" && params.jobId.trim() ? params.jobId.trim() : "";
    const resolvedTokenId =
      typeof params.tokenId === "string" && params.tokenId.trim()
        ? params.tokenId.trim()
        : jobId
          ? "zip_" + jobId
          : "";

    const activeEntry = jobId ? activeZipJobs.get(jobId) : null;
    const isActive = Boolean(activeEntry && !activeEntry.aborted);
    const completedResult = jobId ? completedZipResults.get(jobId) || null : null;
    const hasBlob = Boolean(resolvedTokenId && blobStore.has(resolvedTokenId));

    let phase = "none";
    if (isActive) {
      phase = "packing";
    } else if (completedResult || hasBlob) {
      phase = "ready";
    }

    return {
      ok: true,
      active: isActive,
      phase,
      hasBlob,
      completedResult
    };
  }

  // --- Message Listener ---
  function safeRespond(sendResponse, payload) {
    if (typeof sendResponse === "function") {
      try {
        sendResponse(payload);
      } catch (_) {
        // Ignore closed channel errors
      }
    }
  }

  if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.onMessage) {
    chrome.runtime.onMessage.addListener((message, _sender, sendResponse) => {
      if (!message || message.target !== "offscreen") {
        return false;
      }

      const action =
        typeof message.type === "string"
          ? message.type
          : typeof message.action === "string"
            ? message.action
            : "";

      if (!action) {
        safeRespond(sendResponse, { ok: false, error: "MISSING_OFFSCREEN_ACTION" });
        return false;
      }

      const params = extractParams(message);

      if (action === "OFFSCREEN_FETCH_TO_BLOB_URL") {
        handleFetchToBlobUrl(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_INSPECT_MANIFEST") {
        handleInspectManifest(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_DOWNLOAD_STREAM") {
        handleDownloadStream(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_ABORT_STREAM") {
        handleAbortStream(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_SWEEP_ORPHANS") {
        handleSweepOrphans(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_MSE_APPEND") {
        handleMseAppend(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_MSE_FINALIZE") {
        handleMseFinalize(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_ZIP_START") {
        handleZipStart(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_ZIP_APPEND_ITEMS") {
        handleZipAppendItems(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_ZIP_SEAL") {
        handleZipSeal(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      if (action === "OFFSCREEN_ZIP_ABORT") {
        handleZipAbort(params)
          .then((res) => safeRespond(sendResponse, res))
          .catch((err) => safeRespond(sendResponse, { ok: false, error: errMsg(err) }));
        return true;
      }

      try {
        switch (action) {
          case "OFFSCREEN_PING": {
            safeRespond(sendResponse, { ok: true, count: blobStore.size });
            return false;
          }
          case "OFFSCREEN_CREATE_BLOB_URL": {
            safeRespond(sendResponse, handleCreateBlobUrl(params));
            return false;
          }
          case "OFFSCREEN_CHUNK_APPEND": {
            safeRespond(sendResponse, handleChunkAppend(params));
            return false;
          }
          case "OFFSCREEN_CHUNK_FINALIZE": {
            safeRespond(sendResponse, handleChunkFinalize(params));
            return false;
          }
          case "OFFSCREEN_REVOKE_OBJECT_URL": {
            const work = collectRevokeWork(params);
            if (work.opfsToRemove.length > 0 && hasOpfsSupport()) {
              removeOpfsFiles(work.opfsToRemove)
                .then(() => safeRespond(sendResponse, work.response))
                .catch(() => safeRespond(sendResponse, work.response));
              return true;
            }
            safeRespond(sendResponse, work.response);
            return false;
          }
          case "OFFSCREEN_MSE_INIT": {
            safeRespond(sendResponse, handleMseInit(params));
            return false;
          }
          case "OFFSCREEN_ZIP_STATUS": {
            safeRespond(sendResponse, handleZipStatus(params));
            return false;
          }
          default: {
            safeRespond(sendResponse, { ok: false, error: "UNKNOWN_OFFSCREEN_ACTION" });
            return false;
          }
        }
      } catch (err) {
        safeRespond(sendResponse, { ok: false, error: errMsg(err) });
        return false;
      }
    });
  }
})();
