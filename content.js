// Media Sieve v2.0.0 — Content Media Scanner
(async () => {
  "use strict";

  const MIN_DIM = 32;
  const MAX_SVG_BYTES = 512 * 1024;
  const MAX_SVG_PREVIEW_BYTES = 32768;
  const MAX_BLOB_BYTES = 15 * 1024 * 1024;
  const BLOB_TIMEOUT_MS = 1500;
  const CANVAS_TIMEOUT_MS = 1000;
  const MAX_CANVAS_CACHE_BYTES = 2 * 1024 * 1024;
  const MSE_APPEND_CHUNK_BYTES = 2 * 1024 * 1024;
  const FALLBACK_FETCH_TIMEOUT_MS = 7000;
  const MAX_FALLBACK_BLOB_BYTES = 24 * 1024 * 1024;
  const MAX_DISPLAY_NAME_LEN = 120;

  const EXT_TO_MIME = {
    jpg: "image/jpeg",
    jpeg: "image/jpeg",
    png: "image/png",
    gif: "image/gif",
    webp: "image/webp",
    avif: "image/avif",
    svg: "image/svg+xml",
    ico: "image/x-icon",
    bmp: "image/bmp",
    mp4: "video/mp4",
    webm: "video/webm",
    m3u8: "application/vnd.apple.mpegurl",
    mpd: "application/dash+xml",
    mov: "video/quicktime",
    m4v: "video/x-m4v",
    mp3: "audio/mpeg",
    wav: "audio/wav",
    ogg: "audio/ogg",
    m4a: "audio/mp4",
    flac: "audio/flac",
    aac: "audio/aac",
    opus: "audio/opus"
  };

  const MIME_TO_EXT = {
    "image/jpeg": "jpg",
    "image/jpg": "jpg",
    "image/png": "png",
    "image/gif": "gif",
    "image/webp": "webp",
    "image/avif": "avif",
    "image/svg+xml": "svg",
    "image/x-icon": "ico",
    "image/vnd.microsoft.icon": "ico",
    "image/bmp": "bmp",
    "video/mp4": "mp4",
    "video/webm": "webm",
    "video/quicktime": "mov",
    "video/x-m4v": "m4v",
    "video/ogg": "ogg",
    "application/vnd.apple.mpegurl": "m3u8",
    "application/x-mpegurl": "m3u8",
    "audio/mpegurl": "m3u8",
    "audio/x-mpegurl": "m3u8",
    "application/dash+xml": "mpd",
    "audio/mpeg": "mp3",
    "audio/mp3": "mp3",
    "audio/wav": "wav",
    "audio/wave": "wav",
    "audio/x-wav": "wav",
    "audio/ogg": "ogg",
    "application/ogg": "ogg",
    "audio/mp4": "m4a",
    "audio/x-m4a": "m4a",
    "audio/flac": "flac",
    "audio/x-flac": "flac",
    "audio/aac": "aac",
    "audio/x-aac": "aac",
    "audio/opus": "opus",
    "audio/webm": "webm"
  };

  const VIDEO_LINK_EXTS = new Set(["mp4", "webm", "m3u8", "mpd"]);
  const AUDIO_LINK_EXTS = new Set(["mp3", "wav", "ogg", "m4a", "flac", "aac"]);
  const SKIP_TAGS = new Set(["SCRIPT", "STYLE", "NOSCRIPT", "TEMPLATE", "TEXTAREA", "TITLE", "HEAD", "META", "LINK", "BASE"]);

  const doc = typeof document !== "undefined" ? document : null;
  const win = typeof window !== "undefined" ? window : globalThis;
  const loc = typeof location !== "undefined" ? location : (win.location || {});
  const pageUrl = String(loc.href || (doc && doc.URL) || "");
  const pageTitle = ((doc && typeof doc.title === "string" ? doc.title.trim() : "") ||
    (loc && typeof loc.hostname === "string" ? loc.hostname : "") ||
    "media_sieve");
  const baseURI = (doc && typeof doc.baseURI === "string" && doc.baseURI) || pageUrl || "http://localhost/";

  // Replace registry on every scan so re-injection always serves fresh payloads.
  const registry = new Map();
  if (typeof window !== "undefined") {
    window.__mediaSieveRegistry = registry;
  } else {
    win.__mediaSieveRegistry = registry;
  }

  function normalizeMime(rawMime) {
    if (!rawMime || typeof rawMime !== "string") return null;
    const base = rawMime.split(";")[0].trim().toLowerCase();
    return base || null;
  }

  function mimeToExt(rawMime) {
    const norm = normalizeMime(rawMime);
    if (!norm) return null;
    return MIME_TO_EXT[norm] || null;
  }

  function extToMime(ext) {
    if (!ext || typeof ext !== "string") return null;
    const norm = ext.replace(/^\./, "").trim().toLowerCase();
    return EXT_TO_MIME[norm] || null;
  }

  function getUtf8ByteLength(str) {
    const EncoderCtor = typeof TextEncoder === "function" ? TextEncoder : win.TextEncoder;
    if (typeof EncoderCtor === "function") {
      return new EncoderCtor().encode(str).byteLength;
    }
    let bytes = 0;
    for (let i = 0; i < str.length; i++) {
      const code = str.charCodeAt(i);
      if (code < 0x80) {
        bytes += 1;
      } else if (code < 0x800) {
        bytes += 2;
      } else if (code >= 0xd800 && code <= 0xdbff && i + 1 < str.length) {
        const next = str.charCodeAt(i + 1);
        if (next >= 0xdc00 && next <= 0xdfff) {
          bytes += 4;
          i++;
        } else {
          bytes += 3;
        }
      } else {
        bytes += 3;
      }
    }
    return bytes;
  }

  function hashString(str) {
    let h1 = 0x811c9dc5;
    let h2 = 0x9e3779b9;
    for (let i = 0; i < str.length; i++) {
      const ch = str.charCodeAt(i);
      h1 ^= ch;
      h1 = Math.imul(h1, 0x01000193);
      h2 ^= ch + (i & 0xff);
      h2 = Math.imul(h2, 0x85ebca6b);
    }
    return str.length.toString(36) + ":" + (h1 >>> 0).toString(16) + ":" + (h2 >>> 0).toString(16);
  }

  function resolveUrl(raw) {
    if (!raw || typeof raw !== "string") return null;
    const trimmed = raw.trim();
    if (!trimmed || trimmed.startsWith("#")) return null;
    try {
      const resolved = new URL(trimmed, baseURI);
      const proto = resolved.protocol.toLowerCase();
      if (proto === "http:" || proto === "https:" || proto === "data:" || proto === "blob:" || proto === "file:") {
        return resolved.href;
      }
      return null;
    } catch (_) {
      return null;
    }
  }

  function canonicalizeUrl(urlStr) {
    if (!urlStr) return "";
    if (urlStr.startsWith("data:") || urlStr.startsWith("blob:") || urlStr.startsWith("svg-inline://")) {
      return urlStr;
    }
    try {
      const u = new URL(urlStr);
      u.hash = "";
      return u.href;
    } catch (_) {
      return urlStr;
    }
  }

  function extractUrlExt(urlStr) {
    if (!urlStr) return null;
    if (urlStr.startsWith("data:")) {
      const match = /^data:([^;,]+)/i.exec(urlStr);
      return match ? mimeToExt(match[1]) : null;
    }
    if (urlStr.startsWith("blob:")) return null;
    try {
      const u = new URL(urlStr);
      const pathname = u.pathname || "";
      const m = /\.([a-z0-9]{2,5})$/i.exec(pathname);
      if (!m) return null;
      const candidate = m[1].toLowerCase();
      return EXT_TO_MIME[candidate] ? candidate : null;
    } catch (_) {
      return null;
    }
  }

  function truncateText(text, maxLen) {
    if (!text || text.length <= maxLen) return text || "";
    let end = maxLen;
    const code = text.charCodeAt(end - 1);
    if (code >= 0xd800 && code <= 0xdbff) {
      end -= 1;
    }
    return text.slice(0, end).trim();
  }

  function stripKnownExt(name) {
    if (!name) return "";
    const m = /^(.+?)\.([a-z0-9]{2,5})$/i.exec(name);
    if (m && EXT_TO_MIME[m[2].toLowerCase()]) {
      return m[1];
    }
    return name;
  }

  function extractFilenameStem(urlStr) {
    if (!urlStr || urlStr.startsWith("data:") || urlStr.startsWith("blob:")) return "";
    try {
      const u = new URL(urlStr);
      const segments = u.pathname.split("/").filter(Boolean);
      if (segments.length === 0) return "";
      let last = segments[segments.length - 1];
      try {
        last = decodeURIComponent(last);
      } catch (_) {}
      return stripKnownExt(last.trim());
    } catch (_) {
      return "";
    }
  }

  function cleanDisplayName(candidates, fallback) {
    for (let i = 0; i < candidates.length; i++) {
      const raw = candidates[i];
      if (typeof raw === "string") {
        const collapsed = raw.replace(/\s+/g, " ").trim();
        if (collapsed) {
          return truncateText(collapsed, MAX_DISPLAY_NAME_LEN);
        }
      }
    }
    return fallback;
  }

  function getAttr(el, name) {
    if (!el) return null;
    if (typeof el.getAttribute === "function") {
      const val = el.getAttribute(name);
      if (val !== null && val !== undefined) return String(val);
    }
    const prop = el[name];
    if (typeof prop === "string") return prop;
    return null;
  }

  function getElementUrlAttr(el, attrName) {
    const rawAttr = typeof el.getAttribute === "function" ? el.getAttribute(attrName) : null;
    if (rawAttr !== null && rawAttr !== undefined) {
      return String(rawAttr).trim() || null;
    }
    // Only use property fallback when no explicit empty attribute was present,
    // avoiding browser resolution of src="" / href="" to location.href.
    const propVal = el[attrName];
    if (typeof propVal === "string") {
      const trimmed = propVal.trim();
      if (trimmed && trimmed !== pageUrl) {
        return trimmed;
      }
    }
    return null;
  }

  function parseNumericDim(raw) {
    if (raw === null || raw === undefined) return null;
    const str = String(raw).trim();
    if (!str || str.endsWith("%")) return null;
    const m = /^(\d+(?:\.\d+)?)(?:px)?$/i.exec(str);
    if (!m) return null;
    const num = Number(m[1]);
    return Number.isFinite(num) ? num : null;
  }

  function getExplicitImgAttrDim(img, attrName) {
    if (typeof img.getAttribute === "function") {
      return parseNumericDim(img.getAttribute(attrName));
    }
    const prop = img[attrName];
    if (typeof prop === "number" && Number.isFinite(prop) && prop > 0) {
      return prop;
    }
    if (typeof prop === "string") {
      return parseNumericDim(prop);
    }
    return null;
  }

  function safeRect(el) {
    if (!el || typeof el.getBoundingClientRect !== "function") return null;
    try {
      return el.getBoundingClientRect();
    } catch (_) {
      return null;
    }
  }

  function decodeBase64Prefix(b64, maxChars) {
    const slice = b64.slice(0, maxChars).replace(/\s+/g, "");
    const padLen = (4 - (slice.length % 4)) % 4;
    const padded = slice + "=".repeat(padLen);
    const atobFn = typeof atob === "function" ? atob : win.atob;
    if (typeof atobFn === "function") {
      try {
        return atobFn(padded);
      } catch (_) {
        return null;
      }
    }
    if (typeof Buffer === "function") {
      try {
        return Buffer.from(padded, "base64").toString("latin1");
      } catch (_) {
        return null;
      }
    }
    return null;
  }

  function isTinySpacerDataUrl(urlStr) {
    if (!urlStr || !urlStr.startsWith("data:image/")) return false;
    const commaIdx = urlStr.indexOf(",");
    if (commaIdx === -1) return true;
    const header = urlStr.slice(5, commaIdx).toLowerCase();
    const payload = urlStr.slice(commaIdx + 1);
    if (!payload || payload.length < 16) return true;

    const isBase64 = header.includes(";base64");
    const mime = header.split(";")[0].trim();

    if (mime === "image/svg+xml") {
      let decoded = payload;
      if (isBase64) {
        decoded = decodeBase64Prefix(payload, 512) || "";
      } else {
        try {
          decoded = decodeURIComponent(payload);
        } catch (_) {}
      }
      const wMatch = /\bwidth\s*=\s*["']?\s*(\d+(?:\.\d+)?)(?:px)?\s*["']?/i.exec(decoded);
      const hMatch = /\bheight\s*=\s*["']?\s*(\d+(?:\.\d+)?)(?:px)?\s*["']?/i.exec(decoded);
      if (wMatch && hMatch && Number(wMatch[1]) < MIN_DIM && Number(hMatch[1]) < MIN_DIM) {
        return true;
      }
      const vbMatch = /\bviewBox\s*=\s*["']\s*[\d.-]+\s+[\d.-]+\s+(\d+(?:\.\d+)?)\s+(\d+(?:\.\d+)?)\s*["']/i.exec(decoded);
      if (!wMatch && !hMatch && vbMatch && Number(vbMatch[1]) < MIN_DIM && Number(vbMatch[2]) < MIN_DIM) {
        return true;
      }
      return false;
    }

    if (isBase64) {
      const bin = decodeBase64Prefix(payload, 48);
      if (bin) {
        if (mime === "image/gif" && bin.length >= 10 && bin.startsWith("GIF8")) {
          const w = bin.charCodeAt(6) | (bin.charCodeAt(7) << 8);
          const h = bin.charCodeAt(8) | (bin.charCodeAt(9) << 8);
          if (w > 0 && h > 0 && (w < MIN_DIM || h < MIN_DIM)) return true;
          if (w >= MIN_DIM && h >= MIN_DIM) return false;
        }
        if (mime === "image/png" && bin.length >= 24 && bin.charCodeAt(0) === 0x89 && bin.slice(1, 4) === "PNG") {
          const w = ((bin.charCodeAt(16) << 24) | (bin.charCodeAt(17) << 16) | (bin.charCodeAt(18) << 8) | bin.charCodeAt(19)) >>> 0;
          const h = ((bin.charCodeAt(20) << 24) | (bin.charCodeAt(21) << 16) | (bin.charCodeAt(22) << 8) | bin.charCodeAt(23)) >>> 0;
          if (w > 0 && h > 0 && (w < MIN_DIM || h < MIN_DIM)) return true;
          if (w >= MIN_DIM && h >= MIN_DIM) return false;
        }
      }
    }

    return payload.length < 110;
  }

  function arrayBufferToBase64(buffer) {
    const bytes = buffer instanceof Uint8Array ? buffer : new Uint8Array(buffer);
    let binary = "";
    const chunkSize = 0x8000;
    for (let i = 0; i < bytes.length; i += chunkSize) {
      binary += String.fromCharCode.apply(null, bytes.subarray(i, i + chunkSize));
    }
    const btoaFn = typeof btoa === "function" ? btoa : win.btoa;
    if (typeof btoaFn === "function") {
      return btoaFn(binary);
    }
    if (typeof Buffer === "function") {
      return Buffer.from(bytes).toString("base64");
    }
    throw new Error("Base64 encoder unavailable");
  }

  async function blobToDataUrl(blob) {
    const ReaderCtor = typeof FileReader === "function" ? FileReader : win.FileReader;
    if (typeof ReaderCtor === "function") {
      return await new Promise((resolve, reject) => {
        const reader = new ReaderCtor();
        reader.onload = () => resolve(String(reader.result || ""));
        reader.onerror = () => reject(reader.error || new Error("FileReader error"));
        reader.readAsDataURL(blob);
      });
    }
    if (typeof blob.arrayBuffer === "function") {
      const buf = await blob.arrayBuffer();
      const mime = normalizeMime(blob.type) || "application/octet-stream";
      return "data:" + mime + ";base64," + arrayBufferToBase64(buf);
    }
    throw new Error("FileReader unavailable");
  }

  function extractBase64FromDataUrl(dataUrl) {
    if (typeof dataUrl !== "string") return null;
    const marker = ";base64,";
    const idx = dataUrl.indexOf(marker);
    if (idx === -1) return null;
    return dataUrl.slice(idx + marker.length);
  }

  async function blobToPayloadPair(blob) {
    const dataUrl = await blobToDataUrl(blob);
    let base64 = extractBase64FromDataUrl(dataUrl);
    if (!base64 && typeof blob.arrayBuffer === "function") {
      base64 = arrayBufferToBase64(await blob.arrayBuffer());
    }
    return { dataUrl, base64: base64 || null };
  }

  function probeCanvasBlob(canvasEl) {
    return new Promise((resolve) => {
      if (!canvasEl || typeof canvasEl.toBlob !== "function") {
        resolve({ tainted: false, blob: null, unsupported: true });
        return;
      }
      let settled = false;
      const timerId = setTimeout(() => {
        if (!settled) {
          settled = true;
          resolve({ tainted: false, blob: null, timedOut: true });
        }
      }, CANVAS_TIMEOUT_MS);
      try {
        canvasEl.toBlob((blob) => {
          if (settled) return;
          settled = true;
          clearTimeout(timerId);
          if (!blob) {
            resolve({ tainted: true, blob: null });
            return;
          }
          if (typeof blob.size !== "number" || blob.size <= 0) {
            resolve({ tainted: false, blob: null, empty: true });
            return;
          }
          resolve({ tainted: false, blob });
        }, "image/png");
      } catch (err) {
        if (settled) return;
        settled = true;
        clearTimeout(timerId);
        resolve({ tainted: true, blob: null, error: err });
      }
    });
  }

  async function fetchBlobWithTimeout(blobUrl) {
    const fetchFn = typeof fetch === "function" ? fetch : win.fetch;
    if (typeof fetchFn !== "function") {
      throw new Error("fetch unavailable");
    }
    const AbortCtor = typeof AbortController === "function" ? AbortController : win.AbortController;
    const controller = typeof AbortCtor === "function" ? new AbortCtor() : null;
    const timerId = controller ? setTimeout(() => controller.abort(), BLOB_TIMEOUT_MS) : null;
    try {
      const res = await fetchFn(blobUrl, controller ? { signal: controller.signal } : undefined);
      if (!res || !res.ok) {
        throw new Error("Blob fetch failed");
      }
      return await res.blob();
    } finally {
      if (timerId !== null) clearTimeout(timerId);
    }
  }

  async function extractFramePayload(localId) {
    const reg = typeof window !== "undefined" ? window.__mediaSieveRegistry : win.__mediaSieveRegistry;
    const entry = reg && typeof localId === "string" ? reg.get(localId) : null;
    if (!entry) {
      return { ok: false, error: "Payload not found in frame registry" };
    }
    if (entry.kind === "svg") {
      const byteLength = getUtf8ByteLength(entry.markup);
      if (byteLength > MAX_SVG_BYTES) {
        return { ok: false, error: "svg-too-large" };
      }
      const dataUrl = "data:image/svg+xml;charset=utf-8," + encodeURIComponent(entry.markup);
      return {
        ok: true,
        textUtf8: entry.markup,
        dataUrl,
        mime: "image/svg+xml",
        ext: "svg",
        byteLength
      };
    }
    if (entry.kind === "blob") {
      try {
        const blob = await fetchBlobWithTimeout(entry.blobUrl);
        if (blob.size > MAX_BLOB_BYTES) {
          return { ok: false, error: "blob-too-large" };
        }
        const mime = normalizeMime(blob.type) || entry.mime || null;
        const ext = entry.ext || mimeToExt(blob.type) || null;
        const pair = await blobToPayloadPair(blob);
        return {
          ok: true,
          base64: pair.base64,
          dataUrl: pair.dataUrl,
          mime,
          ext,
          byteLength: blob.size
        };
      } catch (err) {
        return {
          ok: false,
          error: err && err.message ? err.message : "Blob extraction failed"
        };
      }
    }
    if (entry.kind === "canvas") {
      try {
        let blob = entry.cachedBlob && typeof entry.cachedBlob.size === "number" && entry.cachedBlob.size > 0
          ? entry.cachedBlob
          : null;
        if (!blob) {
          const probe = await probeCanvasBlob(entry.canvasEl);
          if (probe.tainted || !probe.blob) {
            return { ok: false, error: "canvas-tainted" };
          }
          blob = probe.blob;
        }
        if (blob.size > MAX_BLOB_BYTES) {
          return { ok: false, error: "canvas-too-large" };
        }
        const mime = normalizeMime(blob.type) || entry.mime || "image/png";
        const ext = mimeToExt(blob.type) || entry.ext || "png";
        const pair = await blobToPayloadPair(blob);
        return {
          ok: true,
          base64: pair.base64,
          dataUrl: pair.dataUrl,
          mime,
          ext,
          byteLength: blob.size
        };
      } catch (err) {
        return {
          ok: false,
          error: err && err.message ? err.message : "canvas-tainted"
        };
      }
    }
    return { ok: false, error: "Unsupported payload kind" };
  }

  function isHttpOrHttpsUrl(rawUrl) {
    if (!rawUrl || typeof rawUrl !== "string") return false;
    const trimmed = rawUrl.trim();
    if (!trimmed || trimmed.startsWith("#")) return false;
    try {
      const parsed = new URL(trimmed, baseURI);
      const proto = parsed.protocol.toLowerCase();
      return proto === "http:" || proto === "https:";
    } catch (_) {
      return false;
    }
  }

  async function fetchMediaFallbackInFrame(message) {
    const rawUrl = message && typeof message.url === "string" ? message.url.trim() : "";
    if (!isHttpOrHttpsUrl(rawUrl)) {
      return { ok: false, error: "INVALID_FALLBACK_URL", corsBlocked: false };
    }

    let targetUrl;
    try {
      targetUrl = new URL(rawUrl, baseURI);
    } catch (_) {
      return { ok: false, error: "INVALID_FALLBACK_URL", corsBlocked: false };
    }

    const fetchFn = typeof fetch === "function" ? fetch : win.fetch;
    if (typeof fetchFn !== "function") {
      return { ok: false, error: "FETCH_UNAVAILABLE", corsBlocked: false };
    }

    let locOrigin = loc && typeof loc.origin === "string" ? loc.origin : "";
    if (!locOrigin && pageUrl) {
      try {
        locOrigin = new URL(pageUrl).origin;
      } catch (_) {}
    }
    const sameOrigin = Boolean(locOrigin && targetUrl.origin === locOrigin);

    const AbortCtor = typeof AbortController === "function" ? AbortController : win.AbortController;
    const controller = typeof AbortCtor === "function" ? new AbortCtor() : null;
    const signal = controller ? controller.signal : undefined;
    const timerId = controller ? setTimeout(() => controller.abort(), FALLBACK_FETCH_TIMEOUT_MS) : null;

    try {
      let response;
      if (sameOrigin) {
        response = await fetchFn(targetUrl.href, {
          method: "GET",
          credentials: "include",
          signal
        });
      } else {
        response = await fetchFn(targetUrl.href, {
          method: "GET",
          credentials: "same-origin",
          mode: "cors",
          signal
        });
        if (response && (response.status === 401 || response.status === 403) && !(signal && signal.aborted)) {
          response = await fetchFn(targetUrl.href, {
            method: "GET",
            credentials: "include",
            mode: "cors",
            signal
          });
        }
      }

      if (!response || !response.ok) {
        return {
          ok: false,
          error: response && response.status === 403 ? "SERVER_FORBIDDEN" : "HTTP_" + ((response && response.status) || "ERROR"),
          corsBlocked: false
        };
      }

      const blob = await response.blob();
      if (!blob || typeof blob.size !== "number" || blob.size <= 0) {
        return { ok: false, error: "EMPTY_BLOB", corsBlocked: false };
      }
      if (blob.size > MAX_FALLBACK_BLOB_BYTES) {
        return { ok: false, error: "FALLBACK_TOO_LARGE", corsBlocked: false };
      }

      const mime = normalizeMime(blob.type) || normalizeMime(message && message.mime) || extToMime(message && message.ext) || null;
      const msgExt = message && typeof message.ext === "string" && message.ext.trim() && message.ext.trim().toLowerCase() !== "bin"
        ? message.ext.trim().toLowerCase()
        : null;
      const ext = mimeToExt(blob.type) || msgExt || mimeToExt(mime) || extractUrlExt(targetUrl.href) || null;

      const dataUrl = await blobToDataUrl(blob);
      if (typeof dataUrl !== "string" || !dataUrl.startsWith("data:")) {
        return { ok: false, error: "INVALID_DATA_URL", corsBlocked: false };
      }

      return {
        ok: true,
        dataUrl,
        mime,
        ext,
        byteLength: blob.size
      };
    } catch (err) {
      const msgText = err && err.message ? String(err.message) : String(err || "");
      const isAbort = Boolean(
        (signal && signal.aborted) ||
        (err && err.name === "AbortError") ||
        /aborted/i.test(msgText)
      );
      return {
        ok: false,
        error: isAbort ? "FALLBACK_TIMEOUT" : "SERVER_FORBIDDEN_CORS",
        corsBlocked: !isAbort,
        detail: msgText
      };
    } finally {
      if (timerId !== null) clearTimeout(timerId);
    }
  }

  if (typeof window !== "undefined") {
    window.__mediaSieveExtractHandler = extractFramePayload;
    window.__mediaSieveFallbackHandler = fetchMediaFallbackInFrame;
  } else {
    win.__mediaSieveExtractHandler = extractFramePayload;
    win.__mediaSieveFallbackHandler = fetchMediaFallbackInFrame;
  }

  function handleRuntimeMessage(message, _sender, sendResponse) {
    if (!message) {
      return false;
    }
    if (message.type === "SET_MSE_CODEC_MODE") {
      const mode = message.codecMode === "mp4" ? "mp4" : "all";
      const stateObj = (typeof window !== "undefined" && window.__mediaSieveMseState) || win.__mediaSieveMseState;
      if (stateObj) stateObj.codecMode = mode;
      postMseControlToMainWorld("SET_CODEC_MODE", mode);
      sendResponse({ ok: true, codecMode: mode });
      return false;
    }
    if (message.type !== "EXTRACT_FRAME_PAYLOAD" && message.type !== "FETCH_MEDIA_FALLBACK") {
      return false;
    }
    (async () => {
      try {
        if (message.type === "FETCH_MEDIA_FALLBACK") {
          const fbHandler = typeof window !== "undefined"
            ? window.__mediaSieveFallbackHandler
            : win.__mediaSieveFallbackHandler;
          if (typeof fbHandler !== "function") {
            sendResponse({ ok: false, error: "Fallback handler unavailable", corsBlocked: false });
            return;
          }
          const fbResult = await fbHandler(message);
          sendResponse(fbResult);
          return;
        }
        const handler = typeof window !== "undefined"
          ? window.__mediaSieveExtractHandler
          : win.__mediaSieveExtractHandler;
        if (typeof handler !== "function") {
          sendResponse({ ok: false, error: "Extraction handler unavailable" });
          return;
        }
        const result = await handler(message.localId);
        sendResponse(result);
      } catch (err) {
        sendResponse({
          ok: false,
          error: err && err.message ? err.message : String(err),
          corsBlocked: false
        });
      }
    })();
    return true;
  }

  const mseState = (typeof window !== "undefined" && window.__mediaSieveMseState) ||
    win.__mediaSieveMseState || {
      captures: new Map(),
      blobToCapture: new Map(),
      drmDetected: false,
      seenEventSeqs: new Set(),
      codecMode: "all"
    };
  if (!(mseState.seenEventSeqs instanceof Set)) {
    mseState.seenEventSeqs = new Set();
  }
  if (mseState.codecMode !== "mp4" && mseState.codecMode !== "all") {
    mseState.codecMode = "all";
  }
  if (typeof window !== "undefined") {
    window.__mediaSieveMseState = mseState;
  } else {
    win.__mediaSieveMseState = mseState;
  }

  function postMseControlToMainWorld(action, codecMode) {
    const targetWin = typeof window !== "undefined" ? window : win;
    if (!targetWin || typeof targetWin.postMessage !== "function") return;
    try {
      targetWin.postMessage({
        __msMseControl: true,
        action,
        codecMode: codecMode === "mp4" ? "mp4" : "all"
      }, "*");
    } catch (_) {}
  }

  function syncMseConfigToMainWorld() {
    const stateObj = (typeof window !== "undefined" && window.__mediaSieveMseState) || win.__mediaSieveMseState;
    const fallbackMode = stateObj && stateObj.codecMode === "mp4" ? "mp4" : "all";
    let settled = false;
    const applyAndPost = (resp) => {
      if (settled) return;
      settled = true;
      let mode = fallbackMode;
      if (resp && (resp.codecMode === "mp4" || resp.codecMode === "all")) {
        mode = resp.codecMode;
        if (stateObj) stateObj.codecMode = mode;
      }
      postMseControlToMainWorld("SYNC_CONFIG", mode);
    };

    try {
      if (typeof chrome !== "undefined" && chrome.runtime && typeof chrome.runtime.sendMessage === "function") {
        let cbInvoked = false;
        const maybePromise = chrome.runtime.sendMessage(
          { type: "GET_MSE_CAPTURE_STATUS", pageUrl },
          (resp) => {
            cbInvoked = true;
            if (chrome.runtime && chrome.runtime.lastError) {
              applyAndPost(null);
              return;
            }
            applyAndPost(resp);
          }
        );
        if (maybePromise && typeof maybePromise.then === "function") {
          maybePromise.then(
            (resp) => { if (!cbInvoked) applyAndPost(resp); },
            () => { if (!cbInvoked) applyAndPost(null); }
          );
        }
        return;
      }
    } catch (_) {}
    applyAndPost(null);
  }

  function toUint8Array(data) {
    if (!data || typeof data !== "object") return null;
    if (ArrayBuffer.isView(data)) {
      return new Uint8Array(data.buffer, data.byteOffset, data.byteLength);
    }
    const tag = Object.prototype.toString.call(data);
    if (data instanceof ArrayBuffer || tag === "[object ArrayBuffer]") {
      return new Uint8Array(data);
    }
    if (Array.isArray(data)) {
      return new Uint8Array(data);
    }
    return null;
  }

  function sendMseCaptureEvent(payload) {
    try {
      if (typeof chrome !== "undefined" && chrome.runtime && typeof chrome.runtime.sendMessage === "function") {
        const res = chrome.runtime.sendMessage(payload, () => {
          if (chrome.runtime && chrome.runtime.lastError) {
            return;
          }
        });
        if (res && typeof res.catch === "function") {
          res.catch(() => {});
        }
      }
    } catch (_) {}
  }

  function getOrCreateMseCapture(stateObj, captureId) {
    let cap = stateObj.captures.get(captureId);
    if (!cap) {
      cap = {
        captureId,
        blobUrl: null,
        totalBytes: 0,
        tracks: new Map(),
        ended: false
      };
      stateObj.captures.set(captureId, cap);
    }
    return cap;
  }

  function handleWindowMseMessage(event) {
    const targetWin = typeof window !== "undefined" ? window : win;
    if (!event || (event.source !== undefined && event.source !== targetWin)) return;
    const data = event.data;
    if (!data || data.__msMseBridge !== true) return;

    const stateObj = (typeof window !== "undefined" && window.__mediaSieveMseState) || win.__mediaSieveMseState;
    if (!stateObj) return;

    const evtType = data.event;
    if (evtType === "HOOK_READY") {
      syncMseConfigToMainWorld();
      return;
    }

    if (typeof data.seq === "number") {
      if (!(stateObj.seenEventSeqs instanceof Set)) {
        stateObj.seenEventSeqs = new Set();
      }
      const seqKey = (typeof data.captureId === "string" ? data.captureId : "") + ":" + data.seq;
      if (stateObj.seenEventSeqs.has(seqKey)) {
        return;
      }
      stateObj.seenEventSeqs.add(seqKey);
      if (stateObj.seenEventSeqs.size > 4096) {
        const excess = stateObj.seenEventSeqs.size - 4096;
        let removed = 0;
        for (const oldKey of stateObj.seenEventSeqs) {
          stateObj.seenEventSeqs.delete(oldKey);
          removed += 1;
          if (removed >= excess) break;
        }
      }
    }

    if (evtType === "DRM_DETECTED") {
      stateObj.drmDetected = true;
      sendMseCaptureEvent({
        type: "MSE_CAPTURE_EVENT",
        event: "DRM_DETECTED",
        keySystem: typeof data.keySystem === "string" ? data.keySystem : "",
        pageUrl
      });
      return;
    }

    if (evtType === "BLOB_URL" && typeof data.captureId === "string" && typeof data.blobUrl === "string") {
      const cap = getOrCreateMseCapture(stateObj, data.captureId);
      cap.blobUrl = data.blobUrl;
      stateObj.blobToCapture.set(data.blobUrl, data.captureId);
      sendMseCaptureEvent({
        type: "MSE_CAPTURE_EVENT",
        event: "BLOB_URL",
        captureId: data.captureId,
        blobUrl: data.blobUrl,
        pageUrl
      });
      return;
    }

    if (evtType === "APPEND" && typeof data.captureId === "string" && data.data) {
      const bytes = toUint8Array(data.data);
      if (!bytes || bytes.byteLength <= 0) return;

      const cap = getOrCreateMseCapture(stateObj, data.captureId);
      if (typeof data.mediaUrl === "string" && data.mediaUrl) {
        cap.blobUrl = data.mediaUrl;
        stateObj.blobToCapture.set(data.mediaUrl, data.captureId);
      }
      cap.totalBytes += bytes.byteLength;

      const trackId = typeof data.trackId === "string" ? data.trackId : "t_1";
      const mimeType = typeof data.mimeType === "string" ? data.mimeType : "";
      const isInit = Boolean(data.isInit);
      const reinit = Boolean(data.reinit);
      const generation = typeof data.generation === "number" ? data.generation : 0;
      const prevTrack = cap.tracks.get(trackId);
      cap.tracks.set(trackId, {
        trackId,
        mimeType: mimeType || (prevTrack ? prevTrack.mimeType : ""),
        bytes: (prevTrack ? prevTrack.bytes : 0) + bytes.byteLength
      });

      for (let offset = 0; offset < bytes.byteLength; offset += MSE_APPEND_CHUNK_BYTES) {
        const end = Math.min(offset + MSE_APPEND_CHUNK_BYTES, bytes.byteLength);
        const slice = bytes.subarray(offset, end);
        const base64 = arrayBufferToBase64(slice);
        sendMseCaptureEvent({
          type: "MSE_CAPTURE_EVENT",
          event: "APPEND",
          captureId: data.captureId,
          trackId,
          mimeType,
          mediaUrl: cap.blobUrl || data.mediaUrl || null,
          blobUrl: cap.blobUrl || data.mediaUrl || null,
          isInit: offset === 0 ? isInit : false,
          reinit: offset === 0 ? reinit : false,
          generation,
          base64,
          byteLength: slice.byteLength
        });
      }
      return;
    }

    if (evtType === "END_OF_STREAM" && typeof data.captureId === "string") {
      const cap = getOrCreateMseCapture(stateObj, data.captureId);
      cap.ended = true;
      if (typeof data.blobUrl === "string" && data.blobUrl) {
        cap.blobUrl = data.blobUrl;
        stateObj.blobToCapture.set(data.blobUrl, data.captureId);
      }
      sendMseCaptureEvent({
        type: "MSE_CAPTURE_EVENT",
        event: "END_OF_STREAM",
        captureId: data.captureId,
        blobUrl: cap.blobUrl || data.blobUrl || null,
        pageUrl
      });
    }
  }

  if (typeof window !== "undefined") {
    window.__mediaSieveMseBridgeHandler = handleWindowMseMessage;
  } else {
    win.__mediaSieveMseBridgeHandler = handleWindowMseMessage;
  }

  if (typeof window !== "undefined" ? !window.__mediaSieveMseBridgeInstalled : !win.__mediaSieveMseBridgeInstalled) {
    if (typeof win.addEventListener === "function") {
      if (typeof window !== "undefined") {
        window.__mediaSieveMseBridgeInstalled = true;
      } else {
        win.__mediaSieveMseBridgeInstalled = true;
      }
      win.addEventListener("message", (event) => {
        const bridgeHandler = typeof window !== "undefined"
          ? window.__mediaSieveMseBridgeHandler
          : win.__mediaSieveMseBridgeHandler;
        if (typeof bridgeHandler === "function") {
          bridgeHandler(event);
        }
      });
      syncMseConfigToMainWorld();
    }
  }

  if (typeof window !== "undefined" ? !window.__mediaSieveListenerInstalled : !win.__mediaSieveListenerInstalled) {
    if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.onMessage && typeof chrome.runtime.onMessage.addListener === "function") {
      if (typeof window !== "undefined") {
        window.__mediaSieveListenerInstalled = true;
      } else {
        win.__mediaSieveListenerInstalled = true;
      }
      chrome.runtime.onMessage.addListener(handleRuntimeMessage);
    }
  }

  function pushDescriptorlessSegment(segment, candidates) {
    const trimmed = segment.trim();
    if (!trimmed) return;
    const parts = /,\s+/.test(trimmed) ? trimmed.split(/,\s+/) : [trimmed];
    for (let i = 0; i < parts.length; i++) {
      const u = parts[i].trim();
      if (u) {
        candidates.push({ rawUrl: u, value: 1, unit: "x", hasDescriptor: false });
      }
    }
  }

  function parseSrcset(srcsetStr) {
    if (!srcsetStr || typeof srcsetStr !== "string") return [];
    const text = srcsetStr.trim();
    if (!text) return [];

    const candidates = [];
    const descRegex = /(?:\s+)(\d+(?:\.\d+)?)([wx])(?:\s*,\s*|$)/gi;
    let lastIndex = 0;
    let match;

    while ((match = descRegex.exec(text)) !== null) {
      const slice = text.slice(lastIndex, match.index).trim();
      lastIndex = descRegex.lastIndex;
      if (!slice) continue;

      let rawUrl = slice;
      if (/\s/.test(slice)) {
        const parts = slice.split(/,\s+/);
        for (let i = 0; i < parts.length - 1; i++) {
          const prev = parts[i].trim();
          if (prev) {
            candidates.push({ rawUrl: prev, value: 1, unit: "x", hasDescriptor: false });
          }
        }
        rawUrl = parts[parts.length - 1].trim();
      }
      if (rawUrl) {
        candidates.push({
          rawUrl,
          value: Number(match[1]),
          unit: match[2].toLowerCase(),
          hasDescriptor: true
        });
      }
    }

    if (lastIndex < text.length) {
      pushDescriptorlessSegment(text.slice(lastIndex), candidates);
    }
    return candidates;
  }

  function isBetterSrcsetCandidate(cand, best) {
    const candEff = cand.unit === "w" ? cand.value : cand.value * 800;
    const bestEff = best.unit === "w" ? best.value : best.value * 800;
    if (candEff !== bestEff) {
      return candEff > bestEff;
    }
    const candIsW = cand.unit === "w";
    const bestIsW = best.unit === "w";
    if (candIsW !== bestIsW) {
      return candIsW;
    }
    const candHasDesc = Boolean(cand.hasDescriptor);
    const bestHasDesc = Boolean(best.hasDescriptor);
    if (candHasDesc !== bestHasDesc) {
      return candHasDesc;
    }
    const candMatches = cand.matchesMedia !== false;
    const bestMatches = best.matchesMedia !== false;
    if (candMatches !== bestMatches) {
      return candMatches;
    }
    return false;
  }

  function pickBestSrcsetCandidate(candidates) {
    let best = null;
    for (let i = 0; i < candidates.length; i++) {
      const cand = candidates[i];
      const resolved = resolveUrl(cand.rawUrl);
      if (!resolved || isTinySpacerDataUrl(resolved)) continue;
      const normalized = {
        url: resolved,
        value: cand.value,
        unit: cand.unit,
        hasDescriptor: Boolean(cand.hasDescriptor),
        matchesMedia: cand.matchesMedia !== false,
        isLazy: Boolean(cand.isLazy)
      };
      if (!best || isBetterSrcsetCandidate(normalized, best)) {
        best = normalized;
      }
    }
    return best;
  }

  function isSupportedPictureSourceType(typeStr) {
    if (!typeStr) return true;
    const norm = normalizeMime(typeStr);
    if (!norm) return true;
    return norm.startsWith("image/");
  }

  function collectPictureCandidates(pictureEl) {
    const children = pictureEl.children || pictureEl.childNodes || [];
    const hasMatchMedia = typeof win.matchMedia === "function";
    const allCandidates = [];

    for (let i = 0; i < children.length; i++) {
      const child = children[i];
      if (!child || typeof child.tagName !== "string") continue;
      if (child.tagName.toUpperCase() !== "SOURCE") continue;

      const typeAttr = getAttr(child, "type");
      if (!isSupportedPictureSourceType(typeAttr)) continue;

      const srcsetAttr = getAttr(child, "srcset");
      const lazySrcsetAttr = srcsetAttr ? null : getAttr(child, "data-srcset");
      const rawSrcset = srcsetAttr || lazySrcsetAttr;
      if (!rawSrcset) continue;

      const parsed = parseSrcset(rawSrcset);
      if (parsed.length === 0) continue;

      const mediaAttr = getAttr(child, "media");
      let matchesMedia = true;
      if (mediaAttr && hasMatchMedia) {
        try {
          matchesMedia = Boolean(win.matchMedia(mediaAttr).matches);
        } catch (_) {
          matchesMedia = true;
        }
      }

      const isLazy = Boolean(lazySrcsetAttr);
      for (let j = 0; j < parsed.length; j++) {
        allCandidates.push({
          rawUrl: parsed[j].rawUrl,
          value: parsed[j].value,
          unit: parsed[j].unit,
          hasDescriptor: parsed[j].hasDescriptor,
          matchesMedia,
          isLazy
        });
      }
    }

    return allCandidates;
  }

  function isHighResSelection(candidates, best) {
    if (!best || !best.hasDescriptor) return false;
    if (best.unit === "x" && best.value > 1) return true;
    if (best.unit === "w" && best.value > 0) return true;
    return candidates.length > 1;
  }

  function getChildElements(el) {
    return el.children || el.childNodes || [];
  }

  const processedImgs = new WeakSet();
  const blobProbeCache = new Map();
  const pendingPromises = [];
  const rawEntries = [];
  const seenCaptureIds = new Set();
  let canvasSeq = 0;

  function inferCaptureTrackFormat(cap, fallbackKind) {
    let hasVideoTrack = false;
    let hasAudioTrack = false;
    let vWebm = false;
    let vMp4 = false;
    let aWebm = false;
    let aMp4 = false;
    let videoCodec = null;
    let audioCodec = null;

    if (cap && cap.tracks) {
      for (const tr of cap.tracks.values()) {
        const m = tr && typeof tr.mimeType === "string" ? tr.mimeType.toLowerCase() : "";
        const isVid = m.includes("video/");
        const isAud = m.includes("audio/");
        if (isVid) {
          hasVideoTrack = true;
          if (m.includes("webm")) vWebm = true;
          if (m.includes("mp4")) vMp4 = true;
          if (/vp0?9/i.test(m)) videoCodec = "VP9";
          else if (/av01/i.test(m)) videoCodec = "AV1";
          else if (/vp8/i.test(m)) videoCodec = "VP8";
          else if (/avc1|avc3|h264/i.test(m)) videoCodec = "H.264";
          else if (/hev1|hvc1|hevc|h265/i.test(m)) videoCodec = "HEVC";
        } else if (isAud) {
          hasAudioTrack = true;
          if (m.includes("webm")) aWebm = true;
          if (m.includes("mp4")) aMp4 = true;
          if (/opus/i.test(m)) audioCodec = "OPUS";
          else if (/mp4a|aac/i.test(m)) audioCodec = "AAC";
          else if (/vorbis/i.test(m)) audioCodec = "VORBIS";
        } else if (m) {
          if (/vp0?9/i.test(m)) { hasVideoTrack = true; videoCodec = "VP9"; if (m.includes("webm")) vWebm = true; }
          else if (/av01/i.test(m)) { hasVideoTrack = true; videoCodec = "AV1"; if (m.includes("webm")) vWebm = true; else if (m.includes("mp4")) vMp4 = true; }
          else if (/vp8/i.test(m)) { hasVideoTrack = true; videoCodec = "VP8"; if (m.includes("webm")) vWebm = true; }
          else if (/avc1|avc3|h264/i.test(m)) { hasVideoTrack = true; videoCodec = "H.264"; if (m.includes("mp4")) vMp4 = true; }
          else if (/hev1|hvc1|hevc|h265/i.test(m)) { hasVideoTrack = true; videoCodec = "HEVC"; if (m.includes("mp4")) vMp4 = true; }
          if (/opus/i.test(m)) { hasAudioTrack = true; audioCodec = "OPUS"; if (m.includes("webm")) aWebm = true; }
          else if (/mp4a|aac/i.test(m)) { hasAudioTrack = true; audioCodec = "AAC"; if (m.includes("mp4")) aMp4 = true; }
          else if (/vorbis/i.test(m)) { hasAudioTrack = true; audioCodec = "VORBIS"; if (m.includes("webm")) aWebm = true; }
        }
      }
    }

    const kind = hasVideoTrack ? "video" : (hasAudioTrack ? "audio" : (fallbackKind || "video"));
    const containerMismatch = Boolean((vWebm && aMp4) || (vMp4 && aWebm));
    const ext = (vWebm || (!hasVideoTrack && aWebm)) ? "webm" : "mp4";
    const mime = ext === "webm"
      ? (kind === "audio" ? "audio/webm" : "video/webm")
      : (kind === "audio" ? "audio/mp4" : "video/mp4");
    const capturedBytes = cap && typeof cap.totalBytes === "number" ? cap.totalBytes : 0;
    const mseEnded = Boolean(cap && cap.ended);

    return {
      kind,
      ext,
      mime,
      hasVideoTrack,
      hasAudioTrack,
      videoCodec,
      audioCodec,
      containerMismatch,
      capturedBytes,
      mseEnded
    };
  }

  function matchesSimpleSelector(el, selector) {
    if (!el || typeof el !== "object") return false;
    const tag = typeof el.tagName === "string" ? el.tagName.toLowerCase() : "";
    if (selector === "[is-active]") {
      return typeof el.hasAttribute === "function"
        ? el.hasAttribute("is-active")
        : getAttr(el, "is-active") !== null;
    }
    if (selector.startsWith(".")) {
      const cls = selector.slice(1);
      const classAttr = (typeof el.className === "string" ? el.className : getAttr(el, "class")) || "";
      return classAttr.split(/\s+/).includes(cls);
    }
    if (selector.startsWith("#")) {
      return (getAttr(el, "id") || el.id || "") === selector.slice(1);
    }
    const hashIdx = selector.indexOf("#");
    if (hashIdx > 0) {
      const wantTag = selector.slice(0, hashIdx).toLowerCase();
      const wantId = selector.slice(hashIdx + 1);
      return tag === wantTag && (getAttr(el, "id") || el.id || "") === wantId;
    }
    return tag === selector.toLowerCase();
  }

  function safeClosest(el, selector) {
    if (!el || typeof el !== "object") return null;
    if (typeof el.closest === "function") {
      try {
        return el.closest(selector);
      } catch (_) {
        return null;
      }
    }
    let cur = el;
    let guard = 0;
    while (cur && guard < 32) {
      if (matchesSimpleSelector(cur, selector)) return cur;
      cur = cur.parentElement || null;
      guard += 1;
    }
    return null;
  }

  function safeQueryText(root, selector) {
    if (!root || typeof root !== "object") return "";
    if (typeof root.querySelector === "function") {
      try {
        const found = root.querySelector(selector);
        if (found && typeof found.textContent === "string") {
          const cleaned = found.textContent.replace(/\s+/g, " ").trim();
          if (cleaned) return cleaned;
        }
      } catch (_) {}
      return "";
    }
    // Lightweight fallback traversal for DOM mocks lacking querySelector
    const parts = selector.trim().split(/\s+/);
    const leafSel = parts[parts.length - 1];
    const stack = [root];
    let visited = 0;
    while (stack.length > 0 && visited < 200) {
      const node = stack.shift();
      visited += 1;
      if (!node || typeof node !== "object") continue;
      if (node !== root && matchesSimpleSelector(node, leafSel)) {
        if (typeof node.textContent === "string") {
          const cleaned = node.textContent.replace(/\s+/g, " ").trim();
          if (cleaned) return cleaned;
        }
      }
      const kids = getChildElements(node);
      for (let i = 0; i < kids.length; i++) {
        stack.push(kids[i]);
      }
    }
    return "";
  }

  function stripSiteTitleSuffix(rawTitle) {
    if (!rawTitle || typeof rawTitle !== "string") return "";
    return rawTitle
      .replace(/^\(\d+\)\s+/, "")
      .replace(/\s+[-|]\s+YouTube\s*$/i, "")
      .replace(/\s+/g, " ")
      .trim();
  }

  function deriveMseVideoTitle(mediaEl, baseLabel) {
    if (mediaEl) {
      const shortsContainer =
        safeClosest(mediaEl, "ytd-reel-video-renderer") ||
        safeClosest(mediaEl, "ytm-shorts-lockup-view-model") ||
        safeClosest(mediaEl, "[is-active]");
      if (shortsContainer) {
        const shortsTitle =
          safeQueryText(shortsContainer, ".ytShortsVideoTitleViewModelShortsVideoTitle") ||
          safeQueryText(shortsContainer, "yt-formatted-string#title") ||
          safeQueryText(shortsContainer, "h2") ||
          safeQueryText(shortsContainer, "h1");
        if (shortsTitle) {
          return truncateText(shortsTitle, MAX_DISPLAY_NAME_LEN);
        }
      }

      const watchContainer =
        safeClosest(mediaEl, "ytd-watch-flexy") ||
        (doc && typeof doc.querySelector === "function"
          ? (() => { try { return doc.querySelector("ytd-watch-flexy, #above-the-fold"); } catch (_) { return null; } })()
          : null);
      if (watchContainer) {
        const watchTitle =
          safeQueryText(watchContainer, "#above-the-fold h1 yt-formatted-string") ||
          safeQueryText(watchContainer, "h1 yt-formatted-string") ||
          safeQueryText(watchContainer, "#above-the-fold h1") ||
          safeQueryText(watchContainer, "h1");
        if (watchTitle) {
          return truncateText(watchTitle, MAX_DISPLAY_NAME_LEN);
        }
      }
    }

    if (typeof baseLabel === "string") {
      const cleanedLabel = baseLabel.replace(/\s+/g, " ").trim();
      if (cleanedLabel) {
        return truncateText(cleanedLabel, MAX_DISPLAY_NAME_LEN);
      }
    }

    const strippedPage = stripSiteTitleSuffix(pageTitle);
    if (strippedPage && strippedPage !== "media_sieve") {
      return truncateText(strippedPage, MAX_DISPLAY_NAME_LEN);
    }

    return "captured_mse_video";
  }

  function extractDomVideoPlaybackMeta(mediaEl) {
    if (!mediaEl) {
      return {
        isPlaying: false,
        isActiveDomVideo: false,
        bufferedSeconds: null,
        mediaDuration: null
      };
    }

    const isPlaying = Boolean(
      mediaEl.paused === false &&
      !mediaEl.ended &&
      (typeof mediaEl.readyState !== "number" || mediaEl.readyState >= 2)
    );

    let isActiveDomVideo = true;
    const reel = safeClosest(mediaEl, "ytd-reel-video-renderer");
    if (reel) {
      const hasIsActive = typeof reel.hasAttribute === "function"
        ? reel.hasAttribute("is-active")
        : getAttr(reel, "is-active") !== null;
      isActiveDomVideo = Boolean(isPlaying || hasIsActive);
    } else if (mediaEl.hidden === true) {
      isActiveDomVideo = isPlaying;
    } else {
      const getStyleFn = typeof getComputedStyle === "function"
        ? getComputedStyle
        : (typeof win.getComputedStyle === "function" ? win.getComputedStyle.bind(win) : null);
      if (getStyleFn) {
        try {
          const st = getStyleFn(mediaEl);
          if (st && (st.display === "none" || st.visibility === "hidden")) {
            isActiveDomVideo = isPlaying;
          }
        } catch (_) {}
      }
    }

    let bufferedSeconds = null;
    try {
      const buf = mediaEl.buffered;
      if (buf && typeof buf.length === "number" && buf.length > 0 &&
          typeof buf.start === "function" && typeof buf.end === "function") {
        let total = 0;
        for (let i = 0; i < buf.length; i++) {
          const s = buf.start(i);
          const e = buf.end(i);
          if (Number.isFinite(s) && Number.isFinite(e) && e > s) {
            total += (e - s);
          }
        }
        bufferedSeconds = Math.round(total * 100) / 100;
      }
    } catch (_) {}

    const mediaDuration = typeof mediaEl.duration === "number" &&
      Number.isFinite(mediaEl.duration) && mediaEl.duration > 0
      ? Math.round(mediaEl.duration * 100) / 100
      : null;

    return {
      isPlaying,
      isActiveDomVideo,
      bufferedSeconds,
      mediaDuration
    };
  }

  function registerBlobProbe(blobUrl, fallbackKind, hintMime, hintExt) {
    const key = blobUrl + "|" + fallbackKind;
    if (blobProbeCache.has(key)) {
      return blobProbeCache.get(key);
    }
    const promise = (async () => {
      if (mseState.drmDetected) {
        return {
          kind: fallbackKind,
          sourceTypeOverride: null,
          ext: hintExt || null,
          mime: hintMime || null,
          tags: ["BLOB", "DRM"],
          downloadable: false,
          reason: "drm-protected",
          captureId: mseState.blobToCapture.get(blobUrl) || null,
          needsFrameExtract: false,
          previewUrl: null,
          mseMeta: null
        };
      }
      const capId = mseState.blobToCapture.get(blobUrl);
      const cap = capId ? mseState.captures.get(capId) : null;
      if (cap && cap.totalBytes > 0) {
        seenCaptureIds.add(capId);
        const capInfo = inferCaptureTrackFormat(cap, fallbackKind);
        return {
          kind: capInfo.kind,
          sourceTypeOverride: "mse-capture",
          ext: capInfo.ext,
          mime: capInfo.mime,
          tags: ["BLOB", "MSE-CAPTURED"],
          downloadable: true,
          reason: "mse-captured",
          captureId: capId,
          needsFrameExtract: false,
          previewUrl: null,
          mseMeta: {
            hasVideoTrack: capInfo.hasVideoTrack,
            hasAudioTrack: capInfo.hasAudioTrack,
            videoCodec: capInfo.videoCodec,
            audioCodec: capInfo.audioCodec,
            containerMismatch: capInfo.containerMismatch,
            capturedBytes: capInfo.capturedBytes,
            mseEnded: capInfo.mseEnded,
            isPlaying: false,
            isActiveDomVideo: false,
            bufferedSeconds: null,
            mediaDuration: null
          }
        };
      }
      try {
        const blob = await fetchBlobWithTimeout(blobUrl);
        const blobMime = normalizeMime(blob.type) || hintMime || null;
        let kind = fallbackKind;
        if (blobMime) {
          if (blobMime.startsWith("audio/")) kind = "audio";
          else if (blobMime.startsWith("video/")) kind = "video";
          else if (blobMime.startsWith("image/")) kind = "image";
        }
        const ext = mimeToExt(blob.type) || hintExt || mimeToExt(blobMime) || null;
        if (blob.size > MAX_BLOB_BYTES) {
          return {
            kind,
            sourceTypeOverride: null,
            ext,
            mime: blobMime,
            tags: ["BLOB"],
            downloadable: false,
            reason: "blob-too-large",
            captureId: null,
            needsFrameExtract: false,
            previewUrl: null,
            mseMeta: null
          };
        }
        let previewUrl = null;
        if (kind === "image" && typeof blob.size === "number" && blob.size <= MAX_SVG_PREVIEW_BYTES) {
          try {
            previewUrl = await blobToDataUrl(blob);
          } catch (_) {
            previewUrl = null;
          }
        }
        return {
          kind,
          sourceTypeOverride: null,
          ext,
          mime: blobMime,
          tags: ["BLOB"],
          downloadable: true,
          reason: null,
          captureId: null,
          needsFrameExtract: true,
          previewUrl,
          mseMeta: null
        };
      } catch (_) {
        return {
          kind: fallbackKind,
          sourceTypeOverride: null,
          ext: hintExt || null,
          mime: hintMime || null,
          tags: ["BLOB", "MSE"],
          downloadable: false,
          reason: "mse-blob",
          captureId: null,
          needsFrameExtract: false,
          previewUrl: null,
          mseMeta: null
        };
      }
    })();
    blobProbeCache.set(key, promise);
    pendingPromises.push(promise);
    return promise;
  }

  function createBlobRawEntry(blobUrl, fallbackKind, sourceType, displayName, width, height, hintMime, hintExt) {
    const entry = {
      kind: fallbackKind,
      sourceType,
      url: blobUrl,
      previewUrl: null,
      displayName,
      ext: hintExt || null,
      mime: hintMime || null,
      width,
      height,
      tags: ["BLOB"],
      downloadable: false,
      reason: null,
      captureId: null,
      needsFrameExtract: false,
      blobPayload: null,
      svgPayload: null,
      canvasPayload: null,
      dedupKey: canonicalizeUrl(blobUrl)
    };
    const probePromise = registerBlobProbe(blobUrl, fallbackKind, hintMime, hintExt).then((info) => {
      entry.kind = info.kind;
      if (info.sourceTypeOverride) entry.sourceType = info.sourceTypeOverride;
      entry.ext = info.ext;
      entry.mime = info.mime;
      entry.tags = info.tags.slice();
      entry.downloadable = info.downloadable;
      entry.reason = info.reason;
      entry.captureId = info.captureId || null;
      entry.needsFrameExtract = info.needsFrameExtract;
      entry.previewUrl = info.previewUrl || null;
      if (info.mseMeta) {
        Object.assign(entry, info.mseMeta);
      }
      if (info.needsFrameExtract) {
        entry.blobPayload = {
          kind: "blob",
          blobUrl,
          mime: info.mime,
          ext: info.ext
        };
      }
    });
    pendingPromises.push(probePromise);
    rawEntries.push(entry);
  }

  function processImageElement(img, pictureEl) {
    if (processedImgs.has(img)) return;
    processedImgs.add(img);

    let chosenUrl = null;
    let fromLazyAttr = false;
    const tags = [];

    // 1. Pool <picture> <source> candidates together with img.srcset / data-srcset.
    const pooledCandidates = [];
    const pic = pictureEl || (img.parentElement && typeof img.parentElement.tagName === "string" &&
      img.parentElement.tagName.toUpperCase() === "PICTURE" ? img.parentElement : null);
    if (pic) {
      const picCandidates = collectPictureCandidates(pic);
      for (let i = 0; i < picCandidates.length; i++) {
        pooledCandidates.push(picCandidates[i]);
      }
    }

    const rawImgSrcset = getAttr(img, "srcset");
    if (rawImgSrcset) {
      const imgCandidates = parseSrcset(rawImgSrcset);
      for (let i = 0; i < imgCandidates.length; i++) {
        pooledCandidates.push({
          rawUrl: imgCandidates[i].rawUrl,
          value: imgCandidates[i].value,
          unit: imgCandidates[i].unit,
          hasDescriptor: imgCandidates[i].hasDescriptor,
          matchesMedia: true,
          isLazy: false
        });
      }
    }

    const lazySrcset = getAttr(img, "data-srcset");
    if (lazySrcset) {
      const lazyCandidates = parseSrcset(lazySrcset);
      for (let i = 0; i < lazyCandidates.length; i++) {
        pooledCandidates.push({
          rawUrl: lazyCandidates[i].rawUrl,
          value: lazyCandidates[i].value,
          unit: lazyCandidates[i].unit,
          hasDescriptor: lazyCandidates[i].hasDescriptor,
          matchesMedia: true,
          isLazy: true
        });
      }
    }

    if (pooledCandidates.length > 0) {
      const bestPooled = pickBestSrcsetCandidate(pooledCandidates);
      if (bestPooled) {
        chosenUrl = bestPooled.url;
        fromLazyAttr = bestPooled.isLazy;
        if (isHighResSelection(pooledCandidates, bestPooled)) {
          tags.push("HIGH-RES");
        }
      }
    }

    // 2. Fallback: img.currentSrc -> img.src -> lazy attributes.
    const currentSrcResolved = typeof img.currentSrc === "string" && img.currentSrc.trim() && img.currentSrc.trim() !== pageUrl
      ? resolveUrl(img.currentSrc)
      : null;
    const srcRaw = getElementUrlAttr(img, "src");
    const srcResolved = srcRaw ? resolveUrl(srcRaw) : null;

    if (!chosenUrl) {
      if (currentSrcResolved && !isTinySpacerDataUrl(currentSrcResolved)) {
        chosenUrl = currentSrcResolved;
      } else if (srcResolved && !isTinySpacerDataUrl(srcResolved)) {
        chosenUrl = srcResolved;
      } else {
        const lazyAttrs = ["data-src", "data-original", "data-lazy-src"];
        for (let i = 0; i < lazyAttrs.length; i++) {
          const rawLazy = getAttr(img, lazyAttrs[i]);
          const resolvedLazy = rawLazy ? resolveUrl(rawLazy) : null;
          if (resolvedLazy && !isTinySpacerDataUrl(resolvedLazy)) {
            chosenUrl = resolvedLazy;
            fromLazyAttr = true;
            break;
          }
        }
      }
    }

    if (!chosenUrl || isTinySpacerDataUrl(chosenUrl)) return;

    // 4. < 32x32 and 1x1 filtering.
    const hasLoadedNatural = Boolean(
      !fromLazyAttr &&
      img.complete &&
      typeof img.naturalWidth === "number" && img.naturalWidth > 0 &&
      typeof img.naturalHeight === "number" && img.naturalHeight > 0
    );

    const rect = safeRect(img);
    const attrW = getExplicitImgAttrDim(img, "width");
    const attrH = getExplicitImgAttrDim(img, "height");

    if (hasLoadedNatural) {
      if (img.naturalWidth < MIN_DIM || img.naturalHeight < MIN_DIM) {
        return;
      }
    } else {
      if ((attrW !== null && attrW < MIN_DIM) || (attrH !== null && attrH < MIN_DIM)) {
        return;
      }
      if (rect && ((rect.width > 0 && rect.width < MIN_DIM) || (rect.height > 0 && rect.height < MIN_DIM))) {
        return;
      }
    }

    let width = null;
    let height = null;
    if (hasLoadedNatural) {
      width = img.naturalWidth;
      height = img.naturalHeight;
    } else if (attrW !== null && attrW >= MIN_DIM && attrH !== null && attrH >= MIN_DIM) {
      width = Math.round(attrW);
      height = Math.round(attrH);
    } else if (rect && rect.width >= MIN_DIM && rect.height >= MIN_DIM) {
      width = Math.round(rect.width);
      height = Math.round(rect.height);
    }

    const displayName = cleanDisplayName(
      [getAttr(img, "alt"), getAttr(img, "title"), extractFilenameStem(chosenUrl)],
      "image"
    );

    const ext = extractUrlExt(chosenUrl);
    const mime = chosenUrl.startsWith("data:")
      ? normalizeMime(chosenUrl.slice(5).split(/[;,]/)[0])
      : extToMime(ext);

    if (chosenUrl.startsWith("blob:")) {
      createBlobRawEntry(chosenUrl, "image", "img", displayName, width, height, mime, ext);
      return;
    }

    const canonical = canonicalizeUrl(chosenUrl);
    rawEntries.push({
      kind: "image",
      sourceType: "img",
      url: canonical,
      previewUrl: canonical,
      displayName,
      ext,
      mime,
      width,
      height,
      tags,
      downloadable: true,
      reason: null,
      needsFrameExtract: false,
      blobPayload: null,
      svgPayload: null,
      dedupKey: canonical
    });
  }

  function collectCssImageUrls(cssValue, sourceType, tag, fallbackName, el, width, height) {
    if (!cssValue || cssValue === "none") return;
    const urlRegex = /url\(\s*(?:"([^"]*)"|'([^']*)'|([^)]*?))\s*\)/gi;
    let match;
    while ((match = urlRegex.exec(cssValue)) !== null) {
      const rawUrl = (match[1] !== undefined ? match[1] : (match[2] !== undefined ? match[2] : match[3] || "")).trim();
      const resolved = resolveUrl(rawUrl);
      if (!resolved || isTinySpacerDataUrl(resolved)) continue;

      const ext = extractUrlExt(resolved);
      const mime = resolved.startsWith("data:")
        ? normalizeMime(resolved.slice(5).split(/[;,]/)[0])
        : extToMime(ext);

      const displayName = cleanDisplayName(
        [extractFilenameStem(resolved), getAttr(el, "aria-label"), getAttr(el, "title"), getAttr(el, "id")],
        fallbackName
      );

      if (resolved.startsWith("blob:")) {
        createBlobRawEntry(resolved, "image", sourceType, displayName, width, height, mime, ext);
        continue;
      }

      const canonical = canonicalizeUrl(resolved);
      rawEntries.push({
        kind: "image",
        sourceType,
        url: canonical,
        previewUrl: canonical,
        displayName,
        ext,
        mime,
        width,
        height,
        tags: [tag],
        downloadable: true,
        reason: null,
        needsFrameExtract: false,
        blobPayload: null,
        svgPayload: null,
        canvasPayload: null,
        dedupKey: canonical
      });
    }
  }

  function processCssBackgrounds(el) {
    const getStyleFn = typeof getComputedStyle === "function"
      ? getComputedStyle
      : (typeof win.getComputedStyle === "function" ? win.getComputedStyle.bind(win) : null);
    if (!getStyleFn) return;

    let bgImage = "";
    let maskImage = "";
    try {
      const style = getStyleFn(el);
      bgImage = style && typeof style.backgroundImage === "string" ? style.backgroundImage.trim() : "";
      const stdMask = style && typeof style.maskImage === "string" ? style.maskImage.trim() : "";
      const webkitMask = style && typeof style.webkitMaskImage === "string" ? style.webkitMaskImage.trim() : "";
      maskImage = stdMask && stdMask.toLowerCase() !== "none" ? stdMask : webkitMask;
    } catch (_) {
      return;
    }
    const hasBg = Boolean(bgImage && bgImage.toLowerCase() !== "none");
    const hasMask = Boolean(maskImage && maskImage.toLowerCase() !== "none");
    if (!hasBg && !hasMask) return;

    const rect = safeRect(el);
    if (rect && ((rect.width > 0 && rect.width < MIN_DIM) || (rect.height > 0 && rect.height < MIN_DIM))) {
      return;
    }

    const width = rect && rect.width >= MIN_DIM ? Math.round(rect.width) : null;
    const height = rect && rect.height >= MIN_DIM ? Math.round(rect.height) : null;

    if (hasBg) {
      collectCssImageUrls(bgImage, "css-bg", "CSS-BG", "background_image", el, width, height);
    }
    if (hasMask) {
      collectCssImageUrls(maskImage, "css-mask", "CSS-MASK", "mask_image", el, width, height);
    }
  }

  function processCanvasElement(canvasEl) {
    const cw = typeof canvasEl.width === "number" ? canvasEl.width : getExplicitImgAttrDim(canvasEl, "width");
    const ch = typeof canvasEl.height === "number" ? canvasEl.height : getExplicitImgAttrDim(canvasEl, "height");
    if (cw === null || ch === null || cw < MIN_DIM || ch < MIN_DIM) return;

    const rect = safeRect(canvasEl);
    if (rect && ((rect.width > 0 && rect.width < MIN_DIM) || (rect.height > 0 && rect.height < MIN_DIM))) {
      return;
    }

    const seqId = ++canvasSeq;
    const displayName = cleanDisplayName(
      [getAttr(canvasEl, "aria-label"), getAttr(canvasEl, "title"), getAttr(canvasEl, "id")],
      "canvas_graphic"
    );

    const entry = {
      kind: "image",
      sourceType: "canvas",
      url: "",
      previewUrl: null,
      displayName,
      ext: "png",
      mime: "image/png",
      width: Math.round(cw),
      height: Math.round(ch),
      tags: ["CANVAS"],
      downloadable: false,
      reason: null,
      needsFrameExtract: false,
      blobPayload: null,
      svgPayload: null,
      canvasPayload: null,
      dedupKey: "canvas:" + seqId,
      _drop: false
    };

    const probePromise = (async () => {
      const probe = await probeCanvasBlob(canvasEl);
      if (probe.tainted) {
        entry.tags = ["CANVAS", "TAINTED"];
        entry.downloadable = false;
        entry.reason = "canvas-tainted";
        entry.needsFrameExtract = false;
        entry.previewUrl = null;
        return;
      }
      if (!probe.blob) {
        entry._drop = true;
        return;
      }

      const blob = probe.blob;
      let previewUrl = null;
      if (blob.size <= MAX_SVG_PREVIEW_BYTES) {
        try {
          previewUrl = await blobToDataUrl(blob);
        } catch (_) {
          previewUrl = null;
        }
      }
      entry.previewUrl = previewUrl;
      entry.downloadable = true;
      entry.reason = null;
      entry.needsFrameExtract = true;
      entry.canvasPayload = {
        kind: "canvas",
        canvasEl,
        cachedBlob: blob.size <= MAX_CANVAS_CACHE_BYTES ? blob : null,
        mime: "image/png",
        ext: "png"
      };
      if (previewUrl) {
        entry.dedupKey = "canvas:" + hashString(previewUrl);
      }
    })();

    pendingPromises.push(probePromise);
    rawEntries.push(entry);
  }

  function findSvgTitle(svgEl) {
    const children = getChildElements(svgEl);
    for (let i = 0; i < children.length; i++) {
      const ch = children[i];
      if (ch && typeof ch.tagName === "string" && ch.tagName.toUpperCase() === "TITLE") {
        if (typeof ch.textContent === "string" && ch.textContent.trim()) {
          return ch.textContent.trim();
        }
      }
    }
    return null;
  }

  function processInlineSvg(svgEl) {
    const rect = safeRect(svgEl);
    if (rect) {
      if (rect.width < MIN_DIM || rect.height < MIN_DIM) return;
    } else {
      const attrW = getExplicitImgAttrDim(svgEl, "width");
      const attrH = getExplicitImgAttrDim(svgEl, "height");
      if ((attrW !== null && attrW < MIN_DIM) || (attrH !== null && attrH < MIN_DIM)) return;
    }

    const SerializerCtor = typeof XMLSerializer === "function" ? XMLSerializer : win.XMLSerializer;
    if (typeof SerializerCtor !== "function") return;

    let target = svgEl;
    if (typeof svgEl.cloneNode === "function") {
      try {
        target = svgEl.cloneNode(true);
      } catch (_) {
        target = svgEl;
      }
    }
    if (typeof target.getAttribute === "function" && typeof target.setAttribute === "function") {
      if (!target.getAttribute("xmlns")) {
        target.setAttribute("xmlns", "http://www.w3.org/2000/svg");
      }
    }

    let markup = "";
    try {
      markup = new SerializerCtor().serializeToString(target);
    } catch (_) {
      return;
    }
    if (!markup) return;
    if (!/\bxmlns\s*=/i.test(markup.slice(0, 240))) {
      markup = markup.replace(/<svg\b/i, '<svg xmlns="http://www.w3.org/2000/svg"');
    }

    const byteLen = getUtf8ByteLength(markup);
    const tooLarge = byteLen > MAX_SVG_BYTES;
    const previewUrl = !tooLarge && byteLen <= MAX_SVG_PREVIEW_BYTES
      ? "data:image/svg+xml;charset=utf-8," + encodeURIComponent(markup)
      : null;

    const width = rect && rect.width > 0 ? Math.round(rect.width) : null;
    const height = rect && rect.height > 0 ? Math.round(rect.height) : null;
    const displayName = cleanDisplayName(
      [findSvgTitle(svgEl), getAttr(svgEl, "aria-label"), getAttr(svgEl, "title"), getAttr(svgEl, "id")],
      "inline_svg"
    );

    rawEntries.push({
      kind: "image",
      sourceType: "svg",
      url: "",
      previewUrl,
      displayName,
      ext: "svg",
      mime: "image/svg+xml",
      width,
      height,
      tags: ["SVG"],
      downloadable: !tooLarge,
      reason: tooLarge ? "svg-too-large" : null,
      needsFrameExtract: !tooLarge,
      blobPayload: null,
      svgPayload: tooLarge ? null : { kind: "svg", markup },
      dedupKey: "svg-hash:" + hashString(markup)
    });
  }

  function classifyStreamUrl(resolvedUrl, hintMime, kind) {
    const ext = extractUrlExt(resolvedUrl) || mimeToExt(hintMime);
    const normHintMime = normalizeMime(hintMime);
    if (ext === "m3u8" || normHintMime === "application/vnd.apple.mpegurl" || normHintMime === "application/x-mpegurl") {
      return {
        kind: "video",
        ext: "m3u8",
        mime: normHintMime || "application/vnd.apple.mpegurl",
        tags: ["STREAM", "HLS"],
        downloadable: true,
        reason: "manifest-stream"
      };
    }
    if (ext === "mpd" || normHintMime === "application/dash+xml") {
      return {
        kind: "video",
        ext: "mpd",
        mime: normHintMime || "application/dash+xml",
        tags: ["STREAM", "DASH"],
        downloadable: true,
        reason: "manifest-stream"
      };
    }
    return {
      kind,
      ext,
      mime: normHintMime || extToMime(ext),
      tags: [],
      downloadable: true,
      reason: null
    };
  }

  function pushMediaUrlEntry(resolvedUrl, kind, sourceType, displayName, width, height, hintMime, isDrm, mediaEl, baseLabel) {
    if (!resolvedUrl) return;
    if (resolvedUrl.startsWith("blob:")) {
      const normMime = normalizeMime(hintMime);
      const hintExt = mimeToExt(hintMime);
      if (isDrm || mseState.drmDetected) {
        rawEntries.push({
          kind,
          sourceType,
          url: resolvedUrl,
          previewUrl: null,
          displayName,
          ext: hintExt || null,
          mime: normMime || null,
          width,
          height,
          tags: ["BLOB", "DRM"],
          downloadable: false,
          reason: "drm-protected",
          captureId: mseState.blobToCapture.get(resolvedUrl) || null,
          needsFrameExtract: false,
          blobPayload: null,
          svgPayload: null,
          canvasPayload: null,
          dedupKey: canonicalizeUrl(resolvedUrl)
        });
        return;
      }
      const capId = mseState.blobToCapture.get(resolvedUrl);
      const cap = capId ? mseState.captures.get(capId) : null;
      if (cap && cap.totalBytes > 0) {
        seenCaptureIds.add(capId);
        const capInfo = inferCaptureTrackFormat(cap, kind);
        const playback = extractDomVideoPlaybackMeta(mediaEl);
        const mseTitle = deriveMseVideoTitle(mediaEl, baseLabel);
        rawEntries.push({
          kind: capInfo.kind,
          sourceType: "mse-capture",
          url: resolvedUrl,
          previewUrl: null,
          displayName: mseTitle,
          ext: capInfo.ext,
          mime: capInfo.mime,
          width,
          height,
          tags: ["BLOB", "MSE-CAPTURED"],
          downloadable: true,
          reason: "mse-captured",
          captureId: capId,
          hasVideoTrack: capInfo.hasVideoTrack,
          hasAudioTrack: capInfo.hasAudioTrack,
          videoCodec: capInfo.videoCodec,
          audioCodec: capInfo.audioCodec,
          containerMismatch: capInfo.containerMismatch,
          capturedBytes: capInfo.capturedBytes,
          mseEnded: capInfo.mseEnded,
          isPlaying: playback.isPlaying,
          isActiveDomVideo: playback.isActiveDomVideo,
          bufferedSeconds: playback.bufferedSeconds,
          mediaDuration: playback.mediaDuration,
          needsFrameExtract: false,
          blobPayload: null,
          svgPayload: null,
          canvasPayload: null,
          dedupKey: canonicalizeUrl(resolvedUrl)
        });
        return;
      }
      createBlobRawEntry(resolvedUrl, kind, sourceType, displayName, width, height, normMime, hintExt);
      return;
    }

    const canonical = canonicalizeUrl(resolvedUrl);
    const classified = classifyStreamUrl(canonical, hintMime, kind);
    rawEntries.push({
      kind: classified.kind,
      sourceType,
      url: canonical,
      previewUrl: null,
      displayName,
      ext: classified.ext,
      mime: classified.mime,
      width,
      height,
      tags: classified.tags,
      downloadable: classified.downloadable,
      reason: classified.reason,
      needsFrameExtract: false,
      blobPayload: null,
      svgPayload: null,
      canvasPayload: null,
      dedupKey: canonical
    });
  }

  function processMediaElement(mediaEl, kind) {
    const width = kind === "video" && typeof mediaEl.videoWidth === "number" && mediaEl.videoWidth > 0
      ? mediaEl.videoWidth
      : null;
    const height = kind === "video" && typeof mediaEl.videoHeight === "number" && mediaEl.videoHeight > 0
      ? mediaEl.videoHeight
      : null;

    const baseLabel = getAttr(mediaEl, "aria-label") || getAttr(mediaEl, "title");
    const fallbackName = kind === "video" ? "video" : "audio";
    const isDrm = Boolean(mediaEl.mediaKeys);

    if (kind === "video") {
      const rawPoster = getElementUrlAttr(mediaEl, "poster");
      if (rawPoster) {
        const resolvedPoster = resolveUrl(rawPoster);
        if (resolvedPoster && !isTinySpacerDataUrl(resolvedPoster)) {
          const posterName = cleanDisplayName(
            [baseLabel, extractFilenameStem(resolvedPoster)],
            "video_poster"
          );
          if (resolvedPoster.startsWith("blob:")) {
            createBlobRawEntry(resolvedPoster, "image", "poster", posterName, width, height, null, null);
          } else {
            const canonicalPoster = canonicalizeUrl(resolvedPoster);
            const posterExt = extractUrlExt(canonicalPoster);
            const posterMime = canonicalPoster.startsWith("data:")
              ? normalizeMime(canonicalPoster.slice(5).split(/[;,]/)[0])
              : extToMime(posterExt);
            rawEntries.push({
              kind: "image",
              sourceType: "poster",
              url: canonicalPoster,
              previewUrl: canonicalPoster,
              displayName: posterName,
              ext: posterExt,
              mime: posterMime,
              width,
              height,
              tags: ["POSTER"],
              downloadable: true,
              reason: null,
              needsFrameExtract: false,
              blobPayload: null,
              svgPayload: null,
              canvasPayload: null,
              dedupKey: canonicalPoster
            });
          }
        }
      }
    }

    const rawCandidates = [];
    if (typeof mediaEl.currentSrc === "string" && mediaEl.currentSrc.trim() && mediaEl.currentSrc.trim() !== pageUrl) {
      rawCandidates.push({ raw: mediaEl.currentSrc.trim(), type: null });
    }
    const directSrc = getElementUrlAttr(mediaEl, "src");
    if (directSrc) {
      rawCandidates.push({ raw: directSrc, type: getAttr(mediaEl, "type") });
    }

    const children = getChildElements(mediaEl);
    for (let i = 0; i < children.length; i++) {
      const child = children[i];
      if (!child || typeof child.tagName !== "string") continue;
      if (child.tagName.toUpperCase() !== "SOURCE") continue;
      const sourceSrc = getElementUrlAttr(child, "src");
      if (sourceSrc) {
        rawCandidates.push({ raw: sourceSrc, type: getAttr(child, "type") });
      }
    }

    for (let i = 0; i < rawCandidates.length; i++) {
      const resolved = resolveUrl(rawCandidates[i].raw);
      if (!resolved) continue;
      const name = cleanDisplayName(
        [baseLabel, extractFilenameStem(resolved)],
        fallbackName
      );
      pushMediaUrlEntry(resolved, kind, kind, name, width, height, rawCandidates[i].type, isDrm, mediaEl, baseLabel);
    }
  }

  function processAnchorElement(anchorEl) {
    const rawHref = getElementUrlAttr(anchorEl, "href");
    if (!rawHref) return;
    const resolved = resolveUrl(rawHref);
    if (!resolved) return;

    const downloadAttr = getAttr(anchorEl, "download");
    const downloadStem = downloadAttr ? stripKnownExt(downloadAttr.trim()) : "";
    const textLabel = typeof anchorEl.textContent === "string" ? anchorEl.textContent.trim() : "";

    if (resolved.startsWith("blob:")) {
      const typeAttr = normalizeMime(getAttr(anchorEl, "type"));
      const downloadExt = downloadAttr ? extractUrlExt("https://local/" + downloadAttr.trim()) : null;
      const hintExt = downloadExt || mimeToExt(typeAttr);
      let kind = "video";
      if ((typeAttr && typeAttr.startsWith("audio/")) || (hintExt && AUDIO_LINK_EXTS.has(hintExt))) {
        kind = "audio";
      } else if (typeAttr && typeAttr.startsWith("image/")) {
        kind = "image";
      }
      const name = cleanDisplayName(
        [downloadStem, getAttr(anchorEl, "aria-label"), getAttr(anchorEl, "title"), textLabel],
        kind === "audio" ? "audio_blob" : "video_blob"
      );
      createBlobRawEntry(resolved, kind, "link", name, null, null, typeAttr, hintExt);
      return;
    }

    const ext = extractUrlExt(resolved);
    if (!ext) return;

    if (VIDEO_LINK_EXTS.has(ext)) {
      const name = cleanDisplayName(
        [downloadStem, extractFilenameStem(resolved), getAttr(anchorEl, "aria-label"), textLabel],
        "video"
      );
      pushMediaUrlEntry(resolved, "video", "link", name, null, null, getAttr(anchorEl, "type"));
    } else if (AUDIO_LINK_EXTS.has(ext)) {
      const name = cleanDisplayName(
        [downloadStem, extractFilenameStem(resolved), getAttr(anchorEl, "aria-label"), textLabel],
        "audio"
      );
      pushMediaUrlEntry(resolved, "audio", "link", name, null, null, getAttr(anchorEl, "type"));
    }
  }

  const visitedNodes = new WeakSet();

  function traverseNode(node, activePicture) {
    if (!node || typeof node !== "object" || visitedNodes.has(node)) return;
    visitedNodes.add(node);

    const hasTag = typeof node.tagName === "string";
    if (!hasTag) return;
    if (node.nodeType !== undefined && node.nodeType !== 1) return;

    const tag = node.tagName.toUpperCase();
    if (SKIP_TAGS.has(tag)) return;

    let nextPicture = activePicture;
    try {
      if (tag === "PICTURE") {
        nextPicture = node;
      } else if (tag === "IMG") {
        processImageElement(node, activePicture);
      } else if (tag === "CANVAS") {
        processCanvasElement(node);
      } else if (tag === "SVG") {
        processInlineSvg(node);
        // Check shadowRoot if any, but do not traverse SVG vector children.
        if (node.shadowRoot) {
          traverseShadowRoot(node.shadowRoot);
        }
        return;
      } else if (tag === "VIDEO") {
        processMediaElement(node, "video");
      } else if (tag === "AUDIO") {
        processMediaElement(node, "audio");
      } else if (tag === "A") {
        processAnchorElement(node);
      }

      processCssBackgrounds(node);
    } catch (_) {}

    if (node.shadowRoot) {
      traverseShadowRoot(node.shadowRoot);
    }

    const children = getChildElements(node);
    for (let i = 0; i < children.length; i++) {
      traverseNode(children[i], nextPicture);
    }
  }

  function traverseShadowRoot(shadowRoot) {
    if (!shadowRoot || typeof shadowRoot !== "object" || visitedNodes.has(shadowRoot)) return;
    visitedNodes.add(shadowRoot);
    const children = getChildElements(shadowRoot);
    for (let i = 0; i < children.length; i++) {
      traverseNode(children[i], null);
    }
  }

  const rootEl = doc ? (doc.documentElement || doc.body) : null;
  if (rootEl) {
    traverseNode(rootEl, null);
  }

  if (pendingPromises.length > 0) {
    await Promise.all(pendingPromises);
  }

  // Emit any captured active MSE streams not bound to a DOM element yet.
  if (mseState.captures.size > 0) {
    for (const [capId, cap] of mseState.captures.entries()) {
      if (!cap || cap.totalBytes <= 0 || seenCaptureIds.has(capId)) continue;
      const capInfo = inferCaptureTrackFormat(cap, "video");
      const capUrl = cap.blobUrl || ("mse-capture://" + capId);
      if (mseState.drmDetected) {
        rawEntries.push({
          kind: capInfo.kind,
          sourceType: "mse-capture",
          url: capUrl,
          previewUrl: null,
          displayName: "drm_mse_stream",
          ext: capInfo.ext,
          mime: capInfo.mime,
          width: null,
          height: null,
          tags: ["BLOB", "DRM"],
          downloadable: false,
          reason: "drm-protected",
          captureId: capId,
          hasVideoTrack: capInfo.hasVideoTrack,
          hasAudioTrack: capInfo.hasAudioTrack,
          videoCodec: capInfo.videoCodec,
          audioCodec: capInfo.audioCodec,
          containerMismatch: capInfo.containerMismatch,
          capturedBytes: capInfo.capturedBytes,
          mseEnded: capInfo.mseEnded,
          isPlaying: false,
          isActiveDomVideo: false,
          bufferedSeconds: null,
          mediaDuration: null,
          needsFrameExtract: false,
          blobPayload: null,
          svgPayload: null,
          canvasPayload: null,
          dedupKey: canonicalizeUrl(capUrl)
        });
      } else {
        rawEntries.push({
          kind: capInfo.kind,
          sourceType: "mse-capture",
          url: capUrl,
          previewUrl: null,
          displayName: "captured_mse_" + (capInfo.kind === "audio" ? "audio" : "video"),
          ext: capInfo.ext,
          mime: capInfo.mime,
          width: null,
          height: null,
          tags: ["BLOB", "MSE-CAPTURED"],
          downloadable: true,
          reason: "mse-captured",
          captureId: capId,
          hasVideoTrack: capInfo.hasVideoTrack,
          hasAudioTrack: capInfo.hasAudioTrack,
          videoCodec: capInfo.videoCodec,
          audioCodec: capInfo.audioCodec,
          containerMismatch: capInfo.containerMismatch,
          capturedBytes: capInfo.capturedBytes,
          mseEnded: capInfo.mseEnded,
          isPlaying: false,
          isActiveDomVideo: false,
          bufferedSeconds: null,
          mediaDuration: null,
          needsFrameExtract: false,
          blobPayload: null,
          svgPayload: null,
          canvasPayload: null,
          dedupKey: canonicalizeUrl(capUrl)
        });
      }
    }
  }

  const SOURCE_PRIORITY = {
    "mse-capture": 6,
    video: 5,
    audio: 5,
    img: 4,
    canvas: 4,
    svg: 4,
    poster: 3,
    "css-bg": 3,
    "css-mask": 3,
    link: 2
  };
  const GENERIC_NAMES = new Set([
    "image",
    "background_image",
    "mask_image",
    "inline_svg",
    "canvas_graphic",
    "video_poster",
    "captured_mse_video",
    "captured_mse_audio",
    "drm_mse_stream",
    "video",
    "audio",
    "video_blob",
    "audio_blob"
  ]);

  function mergeTags(a, b) {
    const set = new Set(a || []);
    if (Array.isArray(b)) {
      for (let i = 0; i < b.length; i++) set.add(b[i]);
    }
    return Array.from(set);
  }

  function mergeEntries(existing, incoming) {
    if (!existing.downloadable && incoming.downloadable) {
      existing.tags = (existing.tags || []).filter((t) => t !== "MSE");
    }
    const incomingTags = existing.downloadable && !incoming.downloadable && Array.isArray(incoming.tags)
      ? incoming.tags.filter((t) => t !== "MSE")
      : incoming.tags;
    existing.tags = mergeTags(existing.tags, incomingTags);

    if ((!existing.width || !existing.height) && incoming.width && incoming.height) {
      existing.width = incoming.width;
      existing.height = incoming.height;
    } else if (
      existing.width && existing.height && incoming.width && incoming.height &&
      (incoming.width * incoming.height > existing.width * existing.height)
    ) {
      existing.width = incoming.width;
      existing.height = incoming.height;
    }

    if (!existing.mime && incoming.mime) existing.mime = incoming.mime;
    if (!existing.ext && incoming.ext) existing.ext = incoming.ext;
    if (!existing.previewUrl && incoming.previewUrl) existing.previewUrl = incoming.previewUrl;

    if (GENERIC_NAMES.has(existing.displayName) && incoming.displayName && !GENERIC_NAMES.has(incoming.displayName)) {
      existing.displayName = incoming.displayName;
    }

    const existingRank = SOURCE_PRIORITY[existing.sourceType] || 0;
    const incomingRank = SOURCE_PRIORITY[incoming.sourceType] || 0;
    if (incomingRank > existingRank) {
      existing.sourceType = incoming.sourceType;
      existing.kind = incoming.kind;
    }

    if (!existing.captureId && incoming.captureId) {
      existing.captureId = incoming.captureId;
    }

    if (incoming.hasVideoTrack) existing.hasVideoTrack = true;
    if (incoming.hasAudioTrack) existing.hasAudioTrack = true;
    if (!existing.videoCodec && incoming.videoCodec) existing.videoCodec = incoming.videoCodec;
    if (!existing.audioCodec && incoming.audioCodec) existing.audioCodec = incoming.audioCodec;
    if (incoming.containerMismatch) existing.containerMismatch = true;
    if (typeof incoming.capturedBytes === "number" && (typeof existing.capturedBytes !== "number" || incoming.capturedBytes > existing.capturedBytes)) {
      existing.capturedBytes = incoming.capturedBytes;
    }
    if (incoming.mseEnded) existing.mseEnded = true;
    if (incoming.isPlaying) existing.isPlaying = true;
    if (incoming.isActiveDomVideo) existing.isActiveDomVideo = true;
    if (typeof incoming.bufferedSeconds === "number" && (typeof existing.bufferedSeconds !== "number" || incoming.bufferedSeconds > existing.bufferedSeconds)) {
      existing.bufferedSeconds = incoming.bufferedSeconds;
    }
    if (typeof incoming.mediaDuration === "number" && (typeof existing.mediaDuration !== "number" || incoming.mediaDuration > existing.mediaDuration)) {
      existing.mediaDuration = incoming.mediaDuration;
    }

    if (!existing.downloadable && incoming.downloadable) {
      existing.downloadable = incoming.downloadable;
      existing.reason = incoming.reason;
      existing.needsFrameExtract = incoming.needsFrameExtract;
      existing.blobPayload = incoming.blobPayload;
      existing.svgPayload = incoming.svgPayload;
      existing.canvasPayload = incoming.canvasPayload;
      existing.captureId = incoming.captureId || existing.captureId || null;
    } else if (!existing.downloadable && !incoming.downloadable && incoming.reason === "drm-protected") {
      existing.reason = "drm-protected";
    }
  }

  const deduped = [];
  const byKey = new Map();

  for (let i = 0; i < rawEntries.length; i++) {
    const entry = rawEntries[i];
    if (entry._drop) continue;
    const existing = byKey.get(entry.dedupKey);
    if (existing) {
      mergeEntries(existing, entry);
    } else {
      byKey.set(entry.dedupKey, entry);
      deduped.push(entry);
    }
  }

  const items = [];
  for (let i = 0; i < deduped.length; i++) {
    const entry = deduped[i];
    const localId = "ms_" + (i + 1);
    let url = entry.url;
    if (entry.sourceType === "svg") {
      url = "svg-inline://" + localId;
    } else if (entry.sourceType === "canvas") {
      url = "canvas-inline://" + localId;
    }
    if (entry.needsFrameExtract) {
      if (entry.svgPayload) {
        registry.set(localId, entry.svgPayload);
      } else if (entry.blobPayload) {
        registry.set(localId, entry.blobPayload);
      } else if (entry.canvasPayload) {
        registry.set(localId, entry.canvasPayload);
      }
    }

    const itemObj = {
      localId,
      dedupeKey: entry.dedupKey,
      kind: entry.kind,
      sourceType: entry.sourceType,
      url,
      previewUrl: entry.previewUrl,
      displayName: entry.displayName,
      ext: entry.ext,
      mime: entry.mime,
      width: entry.width,
      height: entry.height,
      tags: entry.tags,
      downloadable: entry.downloadable,
      reason: entry.reason,
      captureId: entry.captureId || null,
      needsFrameExtract: entry.needsFrameExtract
    };
    if (entry.sourceType === "mse-capture") {
      itemObj.hasVideoTrack = Boolean(entry.hasVideoTrack);
      itemObj.hasAudioTrack = Boolean(entry.hasAudioTrack);
      itemObj.videoCodec = entry.videoCodec || null;
      itemObj.audioCodec = entry.audioCodec || null;
      itemObj.containerMismatch = Boolean(entry.containerMismatch);
      itemObj.capturedBytes = typeof entry.capturedBytes === "number" ? entry.capturedBytes : 0;
      itemObj.mseEnded = Boolean(entry.mseEnded);
      itemObj.isPlaying = Boolean(entry.isPlaying);
      itemObj.isActiveDomVideo = Boolean(entry.isActiveDomVideo);
      itemObj.bufferedSeconds = typeof entry.bufferedSeconds === "number" ? entry.bufferedSeconds : null;
      itemObj.mediaDuration = typeof entry.mediaDuration === "number" ? entry.mediaDuration : null;
    }
    items.push(itemObj);
  }

  rawEntries.length = 0;
  pendingPromises.length = 0;
  blobProbeCache.clear();
  seenCaptureIds.clear();

  return {
    pageTitle,
    pageUrl,
    items
  };
})();
