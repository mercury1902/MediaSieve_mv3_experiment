// Media Sieve v2.0.0 — Offscreen Stream & OPFS Worker
if (typeof MediaSieveMuxer === "undefined" && typeof importScripts === "function") {
  importScripts("mux_mp4.js");
}

(() => {
  "use strict";

  const DEFAULT_CONCURRENCY = 4;
  const MAX_RETRIES = 3;
  const FETCH_TIMEOUT_MS = 20000;
  const PROGRESS_THROTTLE_MS = 180;

  const DRM_URI_RE =
    /com\.apple\.streamingkeydelivery|urn:uuid:|widevine|playready|fairplay|clearkey|\bdrm\b|edef8ba9-79d6-4ace-a3c8-27dcd51d21ed|9a04f079-9840-4286-ab92-e65be0885f95|94ce86fb-07ff-4f43-adb8-93d2fa968ca2|mp4protection/i;

  const activeJobs = new Map();
  const activeZipJobs = new Map();
  const pendingRpcRequests = new Map();
  let rpcSeq = 0;

  const ZIP_TWO_MB = 2 * 1024 * 1024;
  const ZIP_PREFETCH_LIMIT = 3;
  const ZIP_PREFETCH_BUFFER_CAP = 8 * 1024 * 1024;
  const RPC_TIMEOUT_MS = 180000;

  const CRC32_TABLE = (() => {
    const tbl = new Uint32Array(256);
    for (let i = 0; i < 256; i += 1) {
      let c = i;
      for (let k = 0; k < 8; k += 1) {
        c = (c & 1) !== 0 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      }
      tbl[i] = c >>> 0;
    }
    return tbl;
  })();

  function crc32Update(crcState, bytes) {
    let c = crcState >>> 0;
    for (let i = 0; i < bytes.byteLength; i += 1) {
      c = CRC32_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
    }
    return c >>> 0;
  }

  function getDosDateTime(dateObj) {
    const d = dateObj || new Date();
    const year = Math.max(1980, d.getFullYear());
    const dosTime =
      ((d.getHours() & 0x1f) << 11) |
      ((d.getMinutes() & 0x3f) << 5) |
      ((d.getSeconds() >> 1) & 0x1f);
    const dosDate =
      (((year - 1980) & 0x7f) << 9) |
      (((d.getMonth() + 1) & 0x0f) << 5) |
      (d.getDate() & 0x1f);
    return { dosTime: dosTime & 0xffff, dosDate: dosDate & 0xffff };
  }

  function errMsg(err) {
    if (!err) return "Unknown worker error";
    return typeof err.message === "string" && err.message ? err.message : String(err);
  }

  function postOut(payload) {
    if (typeof self !== "undefined" && typeof self.postMessage === "function") {
      self.postMessage(payload);
    } else if (typeof postMessage === "function") {
      postMessage(payload);
    }
  }

  function getSubtleCrypto() {
    if (typeof crypto !== "undefined" && crypto && crypto.subtle) {
      return crypto.subtle;
    }
    if (typeof crypto !== "undefined" && crypto && crypto.webcrypto && crypto.webcrypto.subtle) {
      return crypto.webcrypto.subtle;
    }
    if (typeof self !== "undefined" && self.crypto && self.crypto.subtle) {
      return self.crypto.subtle;
    }
    return null;
  }

  function decodeUtf8(bytes) {
    if (typeof TextDecoder === "function") {
      return new TextDecoder("utf-8").decode(bytes);
    }
    let out = "";
    for (let i = 0; i < bytes.byteLength; i += 1) {
      out += String.fromCharCode(bytes[i]);
    }
    return out;
  }

  function resolveUrl(rel, base) {
    if (!rel || typeof rel !== "string") return "";
    const trimmed = rel.trim();
    if (!trimmed) return "";
    try {
      return new URL(trimmed, base).href;
    } catch (_) {
      return trimmed;
    }
  }

  function stripHashRep(url) {
    if (!url || typeof url !== "string") return "";
    const idx = url.indexOf("#ms_rep=");
    return idx === -1 ? url : url.slice(0, idx);
  }

  function extractHashRepId(url) {
    if (!url || typeof url !== "string") return "";
    const match = /#ms_rep=([^#&]+)/.exec(url);
    if (!match) return "";
    try {
      return decodeURIComponent(match[1]);
    } catch (_) {
      return match[1];
    }
  }

  function formatBandwidthLabel(bandwidth, width, height, codecs) {
    const parts = [];
    if (height && Number.isFinite(height)) {
      parts.push(height + "p");
    } else if (width && Number.isFinite(width)) {
      parts.push(width + "w");
    }
    if (bandwidth && Number.isFinite(bandwidth) && bandwidth > 0) {
      if (bandwidth >= 1_000_000) {
        parts.push((bandwidth / 1_000_000).toFixed(1) + " Mbps");
      } else {
        parts.push(Math.round(bandwidth / 1000) + " kbps");
      }
    }
    if (parts.length === 0 && codecs) {
      parts.push(codecs);
    }
    return parts.join(" • ") || "Stream variant";
  }

  function throwIfAborted(job) {
    if (job && job.aborted) {
      const err = new Error("STREAM_ABORTED");
      err.name = "AbortError";
      throw err;
    }
  }

  async function readResponseBytes(res) {
    if (typeof res.arrayBuffer === "function") {
      return new Uint8Array(await res.arrayBuffer());
    }
    if (typeof res.blob === "function") {
      const b = await res.blob();
      if (b && typeof b.arrayBuffer === "function") {
        return new Uint8Array(await b.arrayBuffer());
      }
    }
    if (typeof res.text === "function") {
      const txt = await res.text();
      return new TextEncoder().encode(txt);
    }
    return new Uint8Array(0);
  }

  async function readResponseText(res) {
    if (typeof res.text === "function") {
      return await res.text();
    }
    const bytes = await readResponseBytes(res);
    return decodeUtf8(bytes);
  }

  async function fetchWithRetry(url, job, options = {}) {
    if (typeof fetch !== "function") {
      throw new Error("Fetch unavailable in worker");
    }
    const cleanUrl = stripHashRep(url);
    const parsed = new URL(cleanUrl);
    if (parsed.protocol !== "http:" && parsed.protocol !== "https:") {
      throw new Error("Unsupported protocol: " + parsed.protocol);
    }

    const retries = options.retries != null ? options.retries : MAX_RETRIES;
    const timeoutMs = options.timeoutMs || FETCH_TIMEOUT_MS;
    const expectText = Boolean(options.asText);
    const byteRange = options.byteRange || null;

    let lastErr = null;
    for (let attempt = 1; attempt <= retries; attempt += 1) {
      throwIfAborted(job);

      const controller = typeof AbortController === "function" ? new AbortController() : null;
      let timerId = null;
      let timedOut = false;

      if (controller && job && job.controllers) {
        job.controllers.add(controller);
      }
      if (controller) {
        timerId = setTimeout(() => {
          timedOut = true;
          try {
            controller.abort();
          } catch (_) {
            // Ignore
          }
        }, timeoutMs);
        if (timerId && typeof timerId.unref === "function") {
          timerId.unref();
        }
      }

      try {
        const init = {
          method: "GET",
          credentials: "include"
        };
        if (byteRange && byteRange.length > 0) {
          const end = byteRange.offset + byteRange.length - 1;
          init.headers = { Range: "bytes=" + byteRange.offset + "-" + end };
        }
        if (controller && controller.signal) {
          init.signal = controller.signal;
        }

        const res = await fetch(cleanUrl, init);
        if (!res || !res.ok) {
          const status = res && typeof res.status === "number" ? res.status : 0;
          const httpErr = new Error(status === 403 ? "SERVER_FORBIDDEN" : "HTTP_" + status);
          httpErr.status = status;
          if (status === 403 || status === 404 || status === 410 || status === 401) {
            throw httpErr;
          }
          throw httpErr;
        }

        return expectText ? await readResponseText(res) : await readResponseBytes(res);
      } catch (err) {
        lastErr = err;
        if (job && job.aborted) {
          throw err;
        }
        if (err && (err.status === 403 || err.status === 404 || err.status === 410 || err.status === 401)) {
          throw err;
        }
        if (timedOut && attempt >= retries) {
          throw new Error("FETCH_TIMEOUT");
        }
        if (attempt < retries) {
          await new Promise((r) => setTimeout(r, 80 * attempt));
        }
      } finally {
        if (timerId != null) {
          clearTimeout(timerId);
          timerId = null;
        }
        if (controller && job && job.controllers) {
          job.controllers.delete(controller);
        }
      }
    }

    throw lastErr || new Error("Fetch failed");
  }

  // --- HLS Parsing ---
  function parseHlsAttributes(attrText) {
    const attrs = {};
    if (!attrText) return attrs;
    const re = /([A-Z0-9-]+)=("([^"]*)"|[^,\s]*)/gi;
    let m;
    while ((m = re.exec(attrText)) !== null) {
      const key = m[1].toUpperCase();
      const val = m[3] !== undefined ? m[3] : m[2];
      attrs[key] = val;
    }
    return attrs;
  }

  function isHlsDrmAttributes(attrs) {
    const method = (attrs.METHOD || "").trim().toUpperCase();
    if (
      method === "SAMPLE-AES" ||
      method === "SAMPLE-AES-CTR" ||
      method === "SAMPLE-AES-CENC" ||
      method === "SAMPLE-AES-ECBC"
    ) {
      return true;
    }
    const checkStr = (attrs.KEYFORMAT || "") + " " + (attrs.URI || "");
    if (method && method !== "NONE" && method !== "AES-128") {
      return true;
    }
    if (checkStr.trim() && DRM_URI_RE.test(checkStr)) {
      return true;
    }
    return false;
  }

  function detectStreamType(url, text, explicitType) {
    if (explicitType === "hls" || explicitType === "dash") {
      return explicitType;
    }
    const head = (text || "").trim().slice(0, 4096);
    if (/^#EXTM3U/i.test(head) || /#EXT-X-/i.test(head)) {
      return "hls";
    }
    if (/<MPD[\s>]/i.test(head)) {
      return "dash";
    }
    const clean = stripHashRep(url).toLowerCase();
    if (/\.mpd(?:[?#]|$)/.test(clean)) return "dash";
    return "hls";
  }

  function parseHlsMaster(text, manifestUrl) {
    const lines = text.split(/\r?\n/);
    const audioGroups = new Map();
    const variants = [];
    let drmProtected = false;
    let isMaster = false;

    for (let i = 0; i < lines.length; i += 1) {
      const line = lines[i].trim();
      if (!line) continue;

      if (line.startsWith("#EXT-X-KEY:") || line.startsWith("#EXT-X-SESSION-KEY:")) {
        const attrs = parseHlsAttributes(line.slice(line.indexOf(":") + 1));
        if (isHlsDrmAttributes(attrs)) {
          drmProtected = true;
        }
      } else if (line.startsWith("#EXT-X-MEDIA:")) {
        const attrs = parseHlsAttributes(line.slice("#EXT-X-MEDIA:".length));
        if ((attrs.TYPE || "").toUpperCase() === "AUDIO" && attrs["GROUP-ID"] && attrs.URI) {
          const groupId = attrs["GROUP-ID"];
          if (!audioGroups.has(groupId)) audioGroups.set(groupId, []);
          audioGroups.get(groupId).push({
            url: resolveUrl(attrs.URI, manifestUrl),
            name: attrs.NAME || attrs.LANGUAGE || "Audio",
            language: attrs.LANGUAGE || "",
            isDefault: (attrs.DEFAULT || "").toUpperCase() === "YES",
            autoSelect: (attrs.AUTOSELECT || "").toUpperCase() === "YES"
          });
        }
      } else if (line.startsWith("#EXT-X-STREAM-INF:")) {
        isMaster = true;
        const attrs = parseHlsAttributes(line.slice("#EXT-X-STREAM-INF:".length));
        let nextUri = "";
        for (let j = i + 1; j < lines.length; j += 1) {
          const candidate = lines[j].trim();
          if (!candidate || candidate.startsWith("#")) continue;
          nextUri = candidate;
          i = j;
          break;
        }
        if (nextUri) {
          const bandwidth = Number(attrs.BANDWIDTH || attrs["AVERAGE-BANDWIDTH"]) || 0;
          let width = null;
          let height = null;
          if (attrs.RESOLUTION) {
            const resMatch = /^(\d+)x(\d+)$/i.exec(attrs.RESOLUTION.trim());
            if (resMatch) {
              width = Number(resMatch[1]);
              height = Number(resMatch[2]);
            }
          }
          const codecs = attrs.CODECS || "";
          const audioGroup = attrs.AUDIO ? audioGroups.get(attrs.AUDIO) : null;
          let audioUrl = null;
          if (audioGroup && audioGroup.length > 0) {
            const chosen =
              audioGroup.find((a) => a.isDefault) ||
              audioGroup.find((a) => a.autoSelect) ||
              audioGroup[0];
            audioUrl = chosen.url;
          }

          variants.push({
            variantUrl: resolveUrl(nextUri, manifestUrl),
            audioUrl,
            bandwidth,
            width,
            height,
            codecs,
            label: formatBandwidthLabel(bandwidth, width, height, codecs)
          });
        }
      }
    }

    variants.sort((a, b) => {
      if ((b.height || 0) !== (a.height || 0)) return (b.height || 0) - (a.height || 0);
      return (b.bandwidth || 0) - (a.bandwidth || 0);
    });

    return { drmProtected, isMaster, variants };
  }

  function parseByteRangeStr(rawRange, prevOffset) {
    if (!rawRange) return null;
    const parts = rawRange.trim().split("@");
    const length = Number(parts[0]);
    if (!Number.isFinite(length) || length <= 0) return null;
    const offset = parts.length > 1 && parts[1] !== "" ? Number(parts[1]) : prevOffset;
    if (!Number.isFinite(offset) || offset < 0) return null;
    return { length, offset };
  }

  function parseHlsMediaPlaylist(text, playlistUrl) {
    const lines = text.split(/\r?\n/);
    let mediaSequence = 0;
    let initMap = null;
    let currentKey = null;
    let nextByteRange = null;
    let lastByteRangeEnd = 0;
    let drmProtected = false;
    const segments = [];

    for (let i = 0; i < lines.length; i += 1) {
      const line = lines[i].trim();
      if (!line) continue;

      if (line.startsWith("#EXT-X-MEDIA-SEQUENCE:")) {
        const seqVal = Number(line.slice("#EXT-X-MEDIA-SEQUENCE:".length).trim());
        if (Number.isFinite(seqVal) && seqVal >= 0) {
          mediaSequence = seqVal;
        }
      } else if (line.startsWith("#EXT-X-MAP:")) {
        const attrs = parseHlsAttributes(line.slice("#EXT-X-MAP:".length));
        if (attrs.URI) {
          const mapRange = attrs.BYTERANGE ? parseByteRangeStr(attrs.BYTERANGE, 0) : null;
          initMap = {
            url: resolveUrl(attrs.URI, playlistUrl),
            byteRange: mapRange
          };
        }
      } else if (line.startsWith("#EXT-X-KEY:") || line.startsWith("#EXT-X-SESSION-KEY:")) {
        const attrs = parseHlsAttributes(line.slice(line.indexOf(":") + 1));
        if (isHlsDrmAttributes(attrs)) {
          drmProtected = true;
        }
        const method = (attrs.METHOD || "").trim().toUpperCase();
        if (method === "NONE" || !method) {
          currentKey = null;
        } else if (method === "AES-128") {
          currentKey = {
            method,
            uri: attrs.URI ? resolveUrl(attrs.URI, playlistUrl) : "",
            ivHex: attrs.IV ? attrs.IV.trim() : null
          };
        }
      } else if (line.startsWith("#EXT-X-BYTERANGE:")) {
        const br = parseByteRangeStr(line.slice("#EXT-X-BYTERANGE:".length), lastByteRangeEnd);
        if (br) {
          nextByteRange = br;
          lastByteRangeEnd = br.offset + br.length;
        }
      } else if (!line.startsWith("#")) {
        const seqNum = mediaSequence + segments.length;
        segments.push({
          url: resolveUrl(line, playlistUrl),
          seqNum,
          key: currentKey ? Object.assign({}, currentKey) : null,
          byteRange: nextByteRange
        });
        nextByteRange = null;
      }
    }

    return { drmProtected, mediaSequence, initMap, segments };
  }

  // --- AES-128-CBC Decryption ---
  function parseHexIv(ivHex) {
    let clean = String(ivHex || "").trim().replace(/^0x/i, "");
    if (!/^[0-9a-f]+$/i.test(clean)) {
      throw new Error("Invalid AES-128 IV hex");
    }
    clean = clean.padStart(32, "0").slice(-32);
    const iv = new Uint8Array(16);
    for (let i = 0; i < 16; i += 1) {
      iv[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    }
    return iv;
  }

  function seqToIv16(seqNum) {
    const iv = new Uint8Array(16);
    let n = Math.max(0, Math.floor(Number(seqNum) || 0));
    for (let i = 15; i >= 8 && n > 0; i -= 1) {
      iv[i] = n % 256;
      n = Math.floor(n / 256);
    }
    return iv;
  }

  async function getImportedAesKey(keyUri, keyCache, job) {
    if (!keyUri) {
      throw new Error("Missing AES-128 key URI");
    }
    if (keyCache.has(keyUri)) {
      return keyCache.get(keyUri);
    }
    const promise = (async () => {
      const subtle = getSubtleCrypto();
      if (!subtle) {
        throw new Error("WebCrypto subtle API unavailable for AES-128 decryption");
      }
      const keyBytes = await fetchWithRetry(keyUri, job, { asText: false });
      if (keyBytes.byteLength !== 16) {
        throw new Error("Invalid AES-128 key length: " + keyBytes.byteLength);
      }
      return await subtle.importKey("raw", keyBytes, { name: "AES-CBC" }, false, ["decrypt"]);
    })();
    keyCache.set(keyUri, promise);
    try {
      return await promise;
    } catch (err) {
      keyCache.delete(keyUri);
      throw err;
    }
  }

  async function decryptAes128Segment(encryptedBytes, keyInfo, seqNum, keyCache, job) {
    const subtle = getSubtleCrypto();
    if (!subtle) {
      throw new Error("WebCrypto subtle API unavailable for AES-128 decryption");
    }
    const cryptoKey = await getImportedAesKey(keyInfo.uri, keyCache, job);
    const iv = keyInfo.ivHex ? parseHexIv(keyInfo.ivHex) : seqToIv16(seqNum);
    const decrypted = await subtle.decrypt({ name: "AES-CBC", iv }, cryptoKey, encryptedBytes);
    return new Uint8Array(decrypted);
  }

  // --- Worker-Safe XML Parser for DASH <MPD> ---
  function decodeXmlEntities(str) {
    if (!str || !str.includes("&")) return str;
    return str
      .replace(/&amp;/g, "&")
      .replace(/&lt;/g, "<")
      .replace(/&gt;/g, ">")
      .replace(/&quot;/g, '"')
      .replace(/&apos;/g, "'")
      .replace(/&#(\d+);/g, (_m, n) => String.fromCodePoint(Number(n)))
      .replace(/&#x([0-9a-f]+);/gi, (_m, h) => String.fromCodePoint(parseInt(h, 16)));
  }

  function parseXmlAttributes(rawAttrs) {
    const attrs = {};
    if (!rawAttrs) return attrs;
    const re = /([\w:.-]+)\s*=\s*(?:"([^"]*)"|'([^']*)')/g;
    let m;
    while ((m = re.exec(rawAttrs)) !== null) {
      const name = m[1].includes(":") ? m[1].split(":").pop() : m[1];
      const val = m[2] !== undefined ? m[2] : m[3];
      attrs[name] = decodeXmlEntities(val);
    }
    return attrs;
  }

  function parseXmlNodeTree(xmlText) {
    const cleaned = String(xmlText || "")
      .replace(/<\?[\s\S]*?\?>/g, "")
      .replace(/<!--[\s\S]*?-->/g, "")
      .replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g, (_m, c) => c.replace(/</g, "&lt;").replace(/>/g, "&gt;"));

    const root = { tag: "#root", localName: "#root", attrs: {}, text: "", children: [] };
    const stack = [root];
    const tagRe = /<(\/?)([\w:.-]+)([^>]*?)(\/?)>/g;
    let lastIndex = 0;
    let match;

    while ((match = tagRe.exec(cleaned)) !== null) {
      const top = stack[stack.length - 1];
      if (match.index > lastIndex) {
        const textChunk = cleaned.slice(lastIndex, match.index);
        if (textChunk.trim()) {
          top.text += decodeXmlEntities(textChunk.trim());
        }
      }
      lastIndex = tagRe.lastIndex;

      const isClosing = match[1] === "/";
      const fullTag = match[2];
      const localName = fullTag.includes(":") ? fullTag.split(":").pop() : fullTag;
      const rawAttrs = match[3];
      const isSelfClosing = match[4] === "/";

      if (isClosing) {
        for (let s = stack.length - 1; s >= 1; s -= 1) {
          if (stack[s].localName === localName || stack[s].tag === fullTag) {
            stack.length = s;
            break;
          }
        }
      } else {
        const node = {
          tag: fullTag,
          localName,
          attrs: parseXmlAttributes(rawAttrs),
          text: "",
          children: []
        };
        top.children.push(node);
        if (!isSelfClosing) {
          stack.push(node);
        }
      }
    }

    return root;
  }

  function findXmlChildren(node, localName) {
    if (!node || !Array.isArray(node.children)) return [];
    const target = localName.toLowerCase();
    return node.children.filter((c) => c.localName.toLowerCase() === target);
  }

  function findXmlChild(node, localName) {
    const list = findXmlChildren(node, localName);
    return list.length > 0 ? list[0] : null;
  }

  function hasDashContentProtection(node) {
    if (!node) return false;
    if (node.localName.toLowerCase() === "contentprotection") {
      const scheme = (node.attrs.schemeIdUri || "") + " " + (node.attrs.value || "");
      if (!scheme.trim() || DRM_URI_RE.test(scheme)) {
        return true;
      }
      // Any ContentProtection with explicit DRM value/keyId
      if (node.attrs.default_KID || node.children.some((c) => c.localName.toLowerCase() === "pssh")) {
        return true;
      }
    }
    for (let i = 0; i < node.children.length; i += 1) {
      if (hasDashContentProtection(node.children[i])) return true;
    }
    return false;
  }

  function resolveNodeBaseUrl(node, parentBaseUrl) {
    const baseChild = findXmlChild(node, "BaseURL");
    if (baseChild && baseChild.text) {
      return resolveUrl(baseChild.text, parentBaseUrl);
    }
    return parentBaseUrl;
  }

  function parseIsoDurationSec(raw) {
    if (!raw || typeof raw !== "string") return 0;
    const m = /^P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+(?:\.\d+)?)S)?)?$/i.exec(raw.trim());
    if (!m) return 0;
    const days = Number(m[1] || 0);
    const hours = Number(m[2] || 0);
    const mins = Number(m[3] || 0);
    const secs = Number(m[4] || 0);
    return days * 86400 + hours * 3600 + mins * 60 + secs;
  }

  function formatDashTemplate(tmpl, vars) {
    if (!tmpl) return "";
    return tmpl.replace(/\$([A-Za-z0-9_]*?)(?:%0(\d+)d)?\$/g, (match, name, padWidth) => {
      if (name === "") return "$";
      const raw = vars[name];
      if (raw == null) return match;
      let str = String(raw);
      if (padWidth) {
        str = str.padStart(Number(padWidth), "0");
      }
      return str;
    });
  }

  function parseDashByteRange(rangeStr) {
    if (!rangeStr) return null;
    const m = /^(\d+)-(\d+)$/.exec(rangeStr.trim());
    if (!m) return null;
    const start = Number(m[1]);
    const end = Number(m[2]);
    if (!Number.isFinite(start) || !Number.isFinite(end) || end < start) return null;
    return { offset: start, length: end - start + 1 };
  }

  function inferAdaptationKind(adaptNode, reps) {
    const ct = (adaptNode.attrs.contentType || "").toLowerCase();
    const mt = (adaptNode.attrs.mimeType || "").toLowerCase();
    if (ct === "video" || mt.startsWith("video/")) return "video";
    if (ct === "audio" || mt.startsWith("audio/")) return "audio";
    for (let i = 0; i < reps.length; i += 1) {
      const rmt = (reps[i].attrs.mimeType || "").toLowerCase();
      if (rmt.startsWith("video/") || reps[i].attrs.width || reps[i].attrs.height) return "video";
      if (rmt.startsWith("audio/") || reps[i].attrs.audioSamplingRate) return "audio";
    }
    return "unknown";
  }

  function buildDashRepContext(repNode, adaptNode, adaptBaseUrl, periodDurationSec, mpdDurationSec) {
    const repBaseUrl = resolveNodeBaseUrl(repNode, adaptBaseUrl);
    const adaptTmpl = findXmlChild(adaptNode, "SegmentTemplate");
    const repTmpl = findXmlChild(repNode, "SegmentTemplate");
    const adaptList = findXmlChild(adaptNode, "SegmentList");
    const repList = findXmlChild(repNode, "SegmentList");

    const bandwidth = Number(repNode.attrs.bandwidth) || 0;
    const width = Number(repNode.attrs.width || adaptNode.attrs.width) || null;
    const height = Number(repNode.attrs.height || adaptNode.attrs.height) || null;
    const mimeType = repNode.attrs.mimeType || adaptNode.attrs.mimeType || "video/mp4";
    const codecs = repNode.attrs.codecs || adaptNode.attrs.codecs || "";
    const repId = repNode.attrs.id || String(bandwidth || "0");

    let initSeg = null;
    const segments = [];

    if (adaptTmpl || repTmpl) {
      const tmplAttrs = Object.assign(
        {},
        adaptTmpl ? adaptTmpl.attrs : {},
        repTmpl ? repTmpl.attrs : {}
      );
      const timelineNode =
        (repTmpl && findXmlChild(repTmpl, "SegmentTimeline")) ||
        (adaptTmpl && findXmlChild(adaptTmpl, "SegmentTimeline"));

      const varsBase = {
        RepresentationID: repId,
        Bandwidth: bandwidth
      };

      if (tmplAttrs.initialization) {
        initSeg = {
          url: resolveUrl(formatDashTemplate(tmplAttrs.initialization, varsBase), repBaseUrl),
          byteRange: null
        };
      }

      const startNumber = tmplAttrs.startNumber != null ? Number(tmplAttrs.startNumber) : 1;
      const mediaTmpl = tmplAttrs.media || "";

      if (timelineNode) {
        const sNodes = findXmlChildren(timelineNode, "S");
        let currentTime = 0;
        let segNum = startNumber;
        for (let i = 0; i < sNodes.length; i += 1) {
          const s = sNodes[i].attrs;
          if (s.t != null) {
            currentTime = Number(s.t);
          }
          const d = Number(s.d) || 0;
          const repeat = s.r != null ? Math.max(0, Number(s.r)) : 0;
          for (let r = 0; r <= repeat; r += 1) {
            segments.push({
              url: resolveUrl(
                formatDashTemplate(
                  mediaTmpl,
                  Object.assign({}, varsBase, { Number: segNum, Time: currentTime })
                ),
                repBaseUrl
              ),
              byteRange: null
            });
            segNum += 1;
            currentTime += d;
          }
        }
      } else if (mediaTmpl) {
        const timescale = Number(tmplAttrs.timescale) || 1;
        const duration = Number(tmplAttrs.duration) || 0;
        const totalSec = periodDurationSec || mpdDurationSec || 0;
        const count =
          duration > 0 && totalSec > 0 ? Math.max(1, Math.ceil((totalSec * timescale) / duration)) : 1;
        for (let idx = 0; idx < count; idx += 1) {
          segments.push({
            url: resolveUrl(
              formatDashTemplate(
                mediaTmpl,
                Object.assign({}, varsBase, {
                  Number: startNumber + idx,
                  Time: idx * duration
                })
              ),
              repBaseUrl
            ),
            byteRange: null
          });
        }
      }
    } else if (adaptList || repList) {
      const listNode = repList || adaptList;
      const initNode = findXmlChild(listNode, "Initialization");
      if (initNode && initNode.attrs.sourceURL) {
        initSeg = {
          url: resolveUrl(initNode.attrs.sourceURL, repBaseUrl),
          byteRange: parseDashByteRange(initNode.attrs.range)
        };
      }
      const segUrlNodes = findXmlChildren(listNode, "SegmentURL");
      for (let i = 0; i < segUrlNodes.length; i += 1) {
        const sn = segUrlNodes[i];
        const mediaAttr = sn.attrs.media || "";
        segments.push({
          url: mediaAttr ? resolveUrl(mediaAttr, repBaseUrl) : repBaseUrl,
          byteRange: parseDashByteRange(sn.attrs.mediaRange)
        });
      }
    } else {
      segments.push({
        url: repBaseUrl,
        byteRange: null
      });
    }

    return {
      id: repId,
      bandwidth,
      width,
      height,
      mimeType,
      codecs,
      baseUrl: repBaseUrl,
      initSeg,
      segments
    };
  }

  function parseDashManifest(xmlText, manifestUrl) {
    const tree = parseXmlNodeTree(xmlText);
    const mpd = findXmlChild(tree, "MPD");
    if (!mpd) {
      throw new Error("Invalid DASH manifest: missing MPD");
    }

    const drmProtected = hasDashContentProtection(mpd);
    const mpdBaseUrl = resolveNodeBaseUrl(mpd, stripHashRep(manifestUrl));
    const mpdDurationSec = parseIsoDurationSec(mpd.attrs.mediaPresentationDuration);
    const periods = findXmlChildren(mpd, "Period");
    const period = periods[0] || mpd;
    const periodBaseUrl = resolveNodeBaseUrl(period, mpdBaseUrl);
    const periodDurationSec = parseIsoDurationSec(period.attrs.duration) || mpdDurationSec;

    const adaptationSets = findXmlChildren(period, "AdaptationSet");
    const videoReps = [];
    const audioReps = [];

    for (let i = 0; i < adaptationSets.length; i += 1) {
      const adapt = adaptationSets[i];
      const adaptBaseUrl = resolveNodeBaseUrl(adapt, periodBaseUrl);
      const reps = findXmlChildren(adapt, "Representation");
      const kind = inferAdaptationKind(adapt, reps);
      for (let j = 0; j < reps.length; j += 1) {
        const ctx = buildDashRepContext(reps[j], adapt, adaptBaseUrl, periodDurationSec, mpdDurationSec);
        if (kind === "video") {
          videoReps.push(ctx);
        } else if (kind === "audio") {
          audioReps.push(ctx);
        }
      }
    }

    videoReps.sort((a, b) => {
      if ((b.height || 0) !== (a.height || 0)) return (b.height || 0) - (a.height || 0);
      return (b.bandwidth || 0) - (a.bandwidth || 0);
    });
    audioReps.sort((a, b) => (b.bandwidth || 0) - (a.bandwidth || 0));

    const cleanManifestUrl = stripHashRep(manifestUrl);
    const bestAudio = audioReps[0] || null;
    const variants = (videoReps.length > 0 ? videoReps : audioReps).map((rep) => ({
      variantUrl: cleanManifestUrl + "#ms_rep=" + encodeURIComponent(rep.id),
      audioUrl: bestAudio && videoReps.length > 0 ? cleanManifestUrl + "#ms_rep=" + encodeURIComponent(bestAudio.id) : null,
      repId: rep.id,
      bandwidth: rep.bandwidth,
      width: rep.width,
      height: rep.height,
      codecs: rep.codecs,
      label: formatBandwidthLabel(rep.bandwidth, rep.width, rep.height, rep.codecs)
    }));

    return {
      drmProtected,
      isMaster: variants.length > 1,
      variants,
      videoReps,
      audioReps
    };
  }

  // --- OPFS Streaming Writer ---
  async function createOpfsStreamWriter(partFileName) {
    if (
      typeof navigator === "undefined" ||
      !navigator.storage ||
      typeof navigator.storage.getDirectory !== "function"
    ) {
      const fallbackChunks = [];
      let bytesWritten = 0;
      return {
        isOpfs: false,
        async write(chunk) {
          if (!chunk || chunk.byteLength === 0) return;
          const copy = new Uint8Array(chunk);
          fallbackChunks.push(copy);
          bytesWritten += copy.byteLength;
        },
        async finalize() {
          return { opfsFileName: null, bytesWritten, fallbackChunks };
        },
        async abortCleanup() {
          fallbackChunks.length = 0;
        }
      };
    }

    const root = await navigator.storage.getDirectory();
    const fileHandle = await root.getFileHandle(partFileName, { create: true });
    let syncHandle = null;
    let writable = null;
    let bytesWritten = 0;
    let closed = false;

    if (typeof fileHandle.createSyncAccessHandle === "function") {
      syncHandle = await fileHandle.createSyncAccessHandle();
    } else if (typeof fileHandle.createWritable === "function") {
      writable = await fileHandle.createWritable();
    } else {
      throw new Error("OPFS handle lacks createSyncAccessHandle and createWritable");
    }

    async function closeHandles() {
      if (closed) return;
      closed = true;
      if (syncHandle) {
        try {
          if (typeof syncHandle.flush === "function") {
            await Promise.resolve(syncHandle.flush());
          }
        } finally {
          if (typeof syncHandle.close === "function") {
            await Promise.resolve(syncHandle.close());
          }
        }
      } else if (writable) {
        if (typeof writable.close === "function") {
          await Promise.resolve(writable.close());
        }
      }
    }

    return {
      isOpfs: true,
      async write(chunk) {
        if (!chunk || chunk.byteLength === 0) return;
        if (syncHandle) {
          const written = await Promise.resolve(syncHandle.write(chunk, { at: bytesWritten }));
          bytesWritten += typeof written === "number" ? written : chunk.byteLength;
        } else if (writable) {
          await Promise.resolve(writable.write(chunk));
          bytesWritten += chunk.byteLength;
        }
      },
      async finalize(finalFileName) {
        await closeHandles();
        let resolvedName = partFileName;
        if (
          finalFileName &&
          finalFileName !== partFileName &&
          typeof fileHandle.move === "function"
        ) {
          try {
            await fileHandle.move(finalFileName);
            resolvedName = finalFileName;
          } catch (_) {
            resolvedName = partFileName;
          }
        }
        return { opfsFileName: resolvedName, bytesWritten, fallbackChunks: null };
      },
      async abortCleanup() {
        try {
          if (writable && !closed && typeof writable.abort === "function") {
            closed = true;
            await Promise.resolve(writable.abort());
          } else {
            await closeHandles();
          }
        } catch (_) {
          // Ignore close/abort errors during cleanup
        } finally {
          try {
            await root.removeEntry(partFileName);
          } catch (_) {
            // Ignore remove errors
          }
        }
      }
    };
  }

  const COALESCE_BUF_SIZE = 256 * 1024;

  async function writeStandardMp4PlanToWriter(writer, plan) {
    let written = 0;
    const staging = new Uint8Array(COALESCE_BUF_SIZE);
    let stagingUsed = 0;

    async function flushStaging() {
      if (stagingUsed === 0) return;
      await writer.write(staging.subarray(0, stagingUsed));
      written += stagingUsed;
      stagingUsed = 0;
    }

    async function pushSpan(span) {
      if (!span || span.byteLength === 0) return;
      if (span.byteLength >= COALESCE_BUF_SIZE) {
        await flushStaging();
        await writer.write(span);
        written += span.byteLength;
        return;
      }
      if (stagingUsed + span.byteLength > COALESCE_BUF_SIZE) {
        await flushStaging();
      }
      staging.set(span, stagingUsed);
      stagingUsed += span.byteLength;
    }

    await pushSpan(plan.ftypBytes);
    await pushSpan(plan.moovBytes);
    await pushSpan(plan.mdatHeaderBytes);
    for (let i = 0; i < plan.payloadSpans.length; i += 1) {
      await pushSpan(plan.payloadSpans[i]);
    }
    await flushStaging();
    return written;
  }

  function tryPlanStandardMp4(options) {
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

  // --- Concurrency & Progress Helpers ---
  function createProgressEmitter(streamJobId) {
    let lastEmitAt = 0;
    let lastPhase = "";
    return function emit(phase, fetchedSegments, totalSegments, bytesWritten, force) {
      const now = Date.now();
      const percent =
        totalSegments > 0
          ? Math.min(100, Math.round((fetchedSegments / totalSegments) * 100))
          : 0;
      if (!force && phase === lastPhase && now - lastEmitAt < PROGRESS_THROTTLE_MS) {
        return;
      }
      lastEmitAt = now;
      lastPhase = phase;
      postOut({
        type: "WORKER_PROGRESS",
        streamJobId,
        percent,
        fetchedSegments,
        totalSegments,
        bytesWritten,
        phase
      });
    };
  }

  async function runOrderedConcurrent(tasks, concurrency, job, onInOrderItem) {
    const total = tasks.length;
    if (total === 0) return;

    const maxWorkers = Math.max(1, Math.min(concurrency || DEFAULT_CONCURRENCY, total));
    let nextDispatch = 0;
    let nextCommit = 0;
    const completed = new Map();

    async function drainCommitted() {
      while (completed.has(nextCommit)) {
        throwIfAborted(job);
        const itemResult = completed.get(nextCommit);
        completed.delete(nextCommit);
        await onInOrderItem(nextCommit, itemResult);
        nextCommit += 1;
      }
    }

    let commitChain = Promise.resolve();
    function scheduleCommit() {
      commitChain = commitChain.then(drainCommitted);
      return commitChain;
    }

    async function workerLoop() {
      while (true) {
        throwIfAborted(job);
        const idx = nextDispatch++;
        if (idx >= total) return;
        const result = await tasks[idx]();
        throwIfAborted(job);
        completed.set(idx, result);
        await scheduleCommit();
      }
    }

    const workers = [];
    for (let w = 0; w < maxWorkers; w += 1) {
      workers.push(workerLoop());
    }
    await Promise.all(workers);
    await commitChain;
  }

  // --- Handlers ---
  async function handleInspectManifest(msg) {
    const reqId = msg.reqId;
    const url = msg.url;
    if (!url || typeof url !== "string") {
      return { type: "WORKER_RESULT", reqId, ok: false, error: "MISSING_MANIFEST_URL" };
    }

    const job = { aborted: false, controllers: new Set() };
    try {
      const text = await fetchWithRetry(url, job, { asText: true });
      const streamType = detectStreamType(url, text, msg.streamType);
      if (streamType === "dash") {
        const dashInfo = parseDashManifest(text, url);
        return {
          type: "WORKER_RESULT",
          reqId,
          ok: true,
          streamType: "dash",
          drmProtected: dashInfo.drmProtected,
          isMaster: dashInfo.isMaster,
          variants: dashInfo.variants
        };
      }

      const hlsInfo = parseHlsMaster(text, url);
      if (!hlsInfo.isMaster) {
        const mediaInfo = parseHlsMediaPlaylist(text, url);
        return {
          type: "WORKER_RESULT",
          reqId,
          ok: true,
          streamType: "hls",
          drmProtected: hlsInfo.drmProtected || mediaInfo.drmProtected,
          isMaster: false,
          variants: []
        };
      }

      return {
        type: "WORKER_RESULT",
        reqId,
        ok: true,
        streamType: "hls",
        drmProtected: hlsInfo.drmProtected,
        isMaster: true,
        variants: hlsInfo.variants
      };
    } catch (err) {
      return {
        type: "WORKER_RESULT",
        reqId,
        ok: false,
        error: errMsg(err)
      };
    }
  }

  async function downloadHlsStream(msg, job, writer, emitProgress) {
    const masterOrMediaUrl = msg.variantUrl || msg.url;
    const masterText = await fetchWithRetry(masterOrMediaUrl, job, { asText: true });
    const masterInfo = parseHlsMaster(masterText, masterOrMediaUrl);

    if (masterInfo.drmProtected) {
      return { ok: false, drmProtected: true, error: "DRM_PROTECTED" };
    }

    let videoPlaylistUrl = masterOrMediaUrl;
    let audioPlaylistUrl = msg.audioUrl || null;
    let videoMediaText = masterText;

    if (masterInfo.isMaster) {
      const chosen =
        (msg.variantUrl &&
          masterInfo.variants.find((v) => v.variantUrl === msg.variantUrl)) ||
        masterInfo.variants[0];
      if (!chosen) {
        return { ok: false, error: "NO_HLS_VARIANTS" };
      }
      videoPlaylistUrl = chosen.variantUrl;
      if (!audioPlaylistUrl && chosen.audioUrl) {
        audioPlaylistUrl = chosen.audioUrl;
      }
      videoMediaText = await fetchWithRetry(videoPlaylistUrl, job, { asText: true });
    }

    const vPlaylist = parseHlsMediaPlaylist(videoMediaText, videoPlaylistUrl);
    if (vPlaylist.drmProtected) {
      return { ok: false, drmProtected: true, error: "DRM_PROTECTED" };
    }
    if (vPlaylist.segments.length === 0) {
      return { ok: false, error: "EMPTY_HLS_PLAYLIST" };
    }

    let aPlaylist = null;
    if (audioPlaylistUrl && audioPlaylistUrl !== videoPlaylistUrl) {
      const aText = await fetchWithRetry(audioPlaylistUrl, job, { asText: true });
      aPlaylist = parseHlsMediaPlaylist(aText, audioPlaylistUrl);
      if (aPlaylist.drmProtected) {
        return { ok: false, drmProtected: true, error: "DRM_PROTECTED" };
      }
    }

    const keyCache = new Map();
    const concurrency = Number(msg.concurrency) || DEFAULT_CONCURRENCY;
    const totalSegments =
      vPlaylist.segments.length + (aPlaylist ? aPlaylist.segments.length : 0);
    let fetchedCount = 0;
    let bytesWritten = 0;

    emitProgress("fetching", 0, totalSegments, 0, true);

    async function fetchAndDecryptSegment(seg) {
      const raw = await fetchWithRetry(seg.url, job, {
        asText: false,
        byteRange: seg.byteRange
      });
      if (seg.key && seg.key.method === "AES-128") {
        return await decryptAes128Segment(raw, seg.key, seg.seqNum, keyCache, job);
      }
      return raw;
    }

    // Separate audio + video fMP4 (#EXT-X-MAP)
    if (vPlaylist.initMap && aPlaylist && aPlaylist.initMap) {
      const [vInit, aInit] = await Promise.all([
        fetchWithRetry(vPlaylist.initMap.url, job, {
          asText: false,
          byteRange: vPlaylist.initMap.byteRange
        }),
        fetchWithRetry(aPlaylist.initMap.url, job, {
          asText: false,
          byteRange: aPlaylist.initMap.byteRange
        })
      ]);

      const combinedTasks = [];
      const maxLen = Math.max(vPlaylist.segments.length, aPlaylist.segments.length);
      for (let i = 0; i < maxLen; i += 1) {
        if (i < vPlaylist.segments.length) {
          const seg = vPlaylist.segments[i];
          combinedTasks.push(async () => ({
            track: "video",
            bytes: await fetchAndDecryptSegment(seg)
          }));
        }
        if (i < aPlaylist.segments.length) {
          const seg = aPlaylist.segments[i];
          combinedTasks.push(async () => ({
            track: "audio",
            bytes: await fetchAndDecryptSegment(seg)
          }));
        }
      }

      const videoFragments = [];
      const audioFragments = [];
      let fetchedBytes = vInit.byteLength + aInit.byteLength;

      await runOrderedConcurrent(combinedTasks, concurrency, job, async (_idx, item) => {
        if (item.track === "video") {
          videoFragments.push(item.bytes);
        } else {
          audioFragments.push(item.bytes);
        }
        fetchedBytes += item.bytes.byteLength;
        fetchedCount += 1;
        emitProgress("fetching", fetchedCount, totalSegments, fetchedBytes, false);
      });

      emitProgress("muxing", fetchedCount, totalSegments, fetchedBytes, true);

      const plan = tryPlanStandardMp4({
        videoInit: vInit,
        videoFragments,
        audioInit: aInit,
        audioFragments
      });
      if (plan) {
        bytesWritten = await writeStandardMp4PlanToWriter(writer, plan);
      } else {
        const merger = new MediaSieveMuxer.Fmp4TrackMerger();
        const mergedInit = merger.mergeInit(vInit, aInit);
        await writer.write(mergedInit);
        bytesWritten += mergedInit.byteLength;
        const fragMax = Math.max(videoFragments.length, audioFragments.length);
        for (let i = 0; i < fragMax; i += 1) {
          if (i < videoFragments.length) {
            const patched = merger.processVideoFragment(videoFragments[i]);
            await writer.write(patched);
            bytesWritten += patched.byteLength;
          }
          if (i < audioFragments.length) {
            const patched = merger.processAudioFragment(audioFragments[i]);
            await writer.write(patched);
            bytesWritten += patched.byteLength;
          }
        }
      }

      emitProgress("finalizing", fetchedCount, totalSegments, bytesWritten, true);
      return { ok: true, ext: "mp4", mime: "video/mp4", totalSegments };
    }

    // Single-playlist HLS (fMP4 initMap OR MPEG-TS transmux OR passthrough)
    let outExt = "mp4";
    let outMime = "video/mp4";
    let isFmp4 = Boolean(vPlaylist.initMap);

    if (vPlaylist.initMap) {
      const initBytes = await fetchWithRetry(vPlaylist.initMap.url, job, {
        asText: false,
        byteRange: vPlaylist.initMap.byteRange
      });
      await writer.write(initBytes);
      bytesWritten += initBytes.byteLength;
    }

    let transmuxer = null;
    let passthroughWritten = false;
    let wroteAnyMp4 = isFmp4;

    const tasks = vPlaylist.segments.map((seg) => () => fetchAndDecryptSegment(seg));
    await runOrderedConcurrent(tasks, concurrency, job, async (idx, segBytes) => {
      fetchedCount += 1;

      if (isFmp4) {
        await writer.write(segBytes);
        bytesWritten += segBytes.byteLength;
        emitProgress("muxing", fetchedCount, totalSegments, bytesWritten, false);
        return;
      }

      if (idx === 0 && MediaSieveMuxer.isIsoBmff(segBytes)) {
        isFmp4 = true;
        wroteAnyMp4 = true;
        await writer.write(segBytes);
        bytesWritten += segBytes.byteLength;
        emitProgress("muxing", fetchedCount, totalSegments, bytesWritten, false);
        return;
      }

      if (!transmuxer) {
        transmuxer = new MediaSieveMuxer.MpegTsTransmuxer();
      }

      const res = transmuxer.pushSegment(segBytes);
      if (res.passthrough) {
        passthroughWritten = true;
        outExt = res.ext || "ts";
        outMime = res.mime || "video/mp2t";
        for (let c = 0; c < res.passthroughChunks.length; c += 1) {
          const ch = res.passthroughChunks[c];
          await writer.write(ch);
          bytesWritten += ch.byteLength;
        }
      } else {
        if (res.initSegment) {
          wroteAnyMp4 = true;
          await writer.write(res.initSegment);
          bytesWritten += res.initSegment.byteLength;
        }
        for (let f = 0; f < res.fragments.length; f += 1) {
          const frag = res.fragments[f];
          await writer.write(frag);
          bytesWritten += frag.byteLength;
        }
      }

      emitProgress("muxing", fetchedCount, totalSegments, bytesWritten, false);
    });

    if (transmuxer && !passthroughWritten) {
      const tail = transmuxer.flush();
      if (tail.passthrough && !wroteAnyMp4) {
        outExt = tail.ext || "ts";
        outMime = tail.mime || "video/mp2t";
        for (let c = 0; c < tail.passthroughChunks.length; c += 1) {
          const ch = tail.passthroughChunks[c];
          await writer.write(ch);
          bytesWritten += ch.byteLength;
        }
      } else {
        if (tail.initSegment) {
          await writer.write(tail.initSegment);
          bytesWritten += tail.initSegment.byteLength;
        }
        for (let f = 0; f < tail.fragments.length; f += 1) {
          const frag = tail.fragments[f];
          await writer.write(frag);
          bytesWritten += frag.byteLength;
        }
      }
    }

    emitProgress("finalizing", fetchedCount, totalSegments, bytesWritten, true);
    return { ok: true, ext: outExt, mime: outMime, totalSegments };
  }

  async function downloadDashStream(msg, job, writer, emitProgress) {
    const manifestText = await fetchWithRetry(msg.url, job, { asText: true });
    const dashInfo = parseDashManifest(manifestText, msg.url);

    if (dashInfo.drmProtected) {
      return { ok: false, drmProtected: true, error: "DRM_PROTECTED" };
    }

    const reqVideoId = extractHashRepId(msg.variantUrl);
    const reqAudioId = extractHashRepId(msg.audioUrl);

    const videoRep =
      (reqVideoId && dashInfo.videoReps.find((r) => r.id === reqVideoId)) ||
      dashInfo.videoReps[0] ||
      null;
    const audioRep =
      (reqAudioId && dashInfo.audioReps.find((r) => r.id === reqAudioId)) ||
      dashInfo.audioReps[0] ||
      null;

    if (!videoRep && !audioRep) {
      return { ok: false, error: "NO_DASH_REPRESENTATIONS" };
    }

    const concurrency = Number(msg.concurrency) || DEFAULT_CONCURRENCY;
    const totalSegments =
      (videoRep ? videoRep.segments.length : 0) + (audioRep ? audioRep.segments.length : 0);
    let fetchedCount = 0;
    let bytesWritten = 0;

    emitProgress("fetching", 0, totalSegments, 0, true);

    if (videoRep && audioRep) {
      const [vInit, aInit] = await Promise.all([
        videoRep.initSeg
          ? fetchWithRetry(videoRep.initSeg.url, job, { byteRange: videoRep.initSeg.byteRange })
          : Promise.resolve(null),
        audioRep.initSeg
          ? fetchWithRetry(audioRep.initSeg.url, job, { byteRange: audioRep.initSeg.byteRange })
          : Promise.resolve(null)
      ]);

      const canMerge =
        vInit &&
        aInit &&
        MediaSieveMuxer.isIsoBmff(vInit) &&
        MediaSieveMuxer.isIsoBmff(aInit);

      if (canMerge) {
        const tasks = [];
        const maxLen = Math.max(videoRep.segments.length, audioRep.segments.length);
        for (let i = 0; i < maxLen; i += 1) {
          if (i < videoRep.segments.length) {
            const seg = videoRep.segments[i];
            tasks.push(async () => ({
              track: "video",
              bytes: await fetchWithRetry(seg.url, job, { byteRange: seg.byteRange })
            }));
          }
          if (i < audioRep.segments.length) {
            const seg = audioRep.segments[i];
            tasks.push(async () => ({
              track: "audio",
              bytes: await fetchWithRetry(seg.url, job, { byteRange: seg.byteRange })
            }));
          }
        }

        const videoFragments = [];
        const audioFragments = [];
        let fetchedBytes = vInit.byteLength + aInit.byteLength;

        await runOrderedConcurrent(tasks, concurrency, job, async (_idx, item) => {
          if (item.track === "video") {
            videoFragments.push(item.bytes);
          } else {
            audioFragments.push(item.bytes);
          }
          fetchedBytes += item.bytes.byteLength;
          fetchedCount += 1;
          emitProgress("fetching", fetchedCount, totalSegments, fetchedBytes, false);
        });

        emitProgress("muxing", fetchedCount, totalSegments, fetchedBytes, true);

        const plan = tryPlanStandardMp4({
          videoInit: vInit,
          videoFragments,
          audioInit: aInit,
          audioFragments
        });
        if (plan) {
          bytesWritten = await writeStandardMp4PlanToWriter(writer, plan);
        } else {
          const merger = new MediaSieveMuxer.Fmp4TrackMerger();
          const mergedInit = merger.mergeInit(vInit, aInit);
          await writer.write(mergedInit);
          bytesWritten += mergedInit.byteLength;
          const fragMax = Math.max(videoFragments.length, audioFragments.length);
          for (let i = 0; i < fragMax; i += 1) {
            if (i < videoFragments.length) {
              const patched = merger.processVideoFragment(videoFragments[i]);
              await writer.write(patched);
              bytesWritten += patched.byteLength;
            }
            if (i < audioFragments.length) {
              const patched = merger.processAudioFragment(audioFragments[i]);
              await writer.write(patched);
              bytesWritten += patched.byteLength;
            }
          }
        }

        emitProgress("finalizing", fetchedCount, totalSegments, bytesWritten, true);
        return { ok: true, ext: "mp4", mime: "video/mp4", totalSegments };
      }
    }

    // Single-track DASH fallback (video-only or audio-only, or non-ISOBMFF e.g. WebM)
    const primaryRep = videoRep || audioRep;
    const isWebm = /webm/i.test(primaryRep.mimeType);
    const isAudioOnly = !videoRep && Boolean(audioRep);
    const outExt = isWebm ? "webm" : isAudioOnly ? "m4a" : "mp4";
    const outMime = isWebm
      ? isAudioOnly
        ? "audio/webm"
        : "video/webm"
      : isAudioOnly
        ? "audio/mp4"
        : "video/mp4";

    let singleInitBytes = null;
    if (primaryRep.initSeg) {
      singleInitBytes = await fetchWithRetry(primaryRep.initSeg.url, job, {
        byteRange: primaryRep.initSeg.byteRange
      });
    }

    const canFlattenSingleFmp4 =
      !isWebm && singleInitBytes && MediaSieveMuxer.isIsoBmff(singleInitBytes);

    const tasks = primaryRep.segments.map((seg) => () =>
      fetchWithRetry(seg.url, job, { byteRange: seg.byteRange })
    );

    if (canFlattenSingleFmp4) {
      const singleFragments = [];
      let fetchedBytes = singleInitBytes.byteLength;
      await runOrderedConcurrent(tasks, concurrency, job, async (_idx, segBytes) => {
        singleFragments.push(segBytes);
        fetchedBytes += segBytes.byteLength;
        fetchedCount += 1;
        emitProgress("fetching", fetchedCount, totalSegments, fetchedBytes, false);
      });

      emitProgress("muxing", fetchedCount, totalSegments, fetchedBytes, true);
      const plan = tryPlanStandardMp4(
        isAudioOnly
          ? { audioInit: singleInitBytes, audioFragments: singleFragments }
          : { videoInit: singleInitBytes, videoFragments: singleFragments }
      );
      if (plan) {
        bytesWritten = await writeStandardMp4PlanToWriter(writer, plan);
      } else {
        await writer.write(singleInitBytes);
        bytesWritten += singleInitBytes.byteLength;
        for (let i = 0; i < singleFragments.length; i += 1) {
          await writer.write(singleFragments[i]);
          bytesWritten += singleFragments[i].byteLength;
        }
      }
    } else {
      if (singleInitBytes) {
        await writer.write(singleInitBytes);
        bytesWritten += singleInitBytes.byteLength;
      }
      await runOrderedConcurrent(tasks, concurrency, job, async (_idx, segBytes) => {
        await writer.write(segBytes);
        bytesWritten += segBytes.byteLength;
        fetchedCount += 1;
        emitProgress("muxing", fetchedCount, totalSegments, bytesWritten, false);
      });
    }

    emitProgress("finalizing", fetchedCount, totalSegments, bytesWritten, true);
    return {
      ok: true,
      ext: outExt,
      mime: outMime,
      totalSegments: primaryRep.segments.length
    };
  }

  async function handleDownloadStream(msg) {
    const reqId = msg.reqId;
    const streamJobId = msg.streamJobId || "strm_" + Date.now();
    const partName = "ms_stream_" + streamJobId + ".part";
    const job = { aborted: false, controllers: new Set(), partName };
    activeJobs.set(streamJobId, job);

    let writer = null;
    try {
      writer = await createOpfsStreamWriter(partName);
      job.writer = writer;
      const emitProgress = createProgressEmitter(streamJobId);

      let streamType = msg.streamType;
      if (streamType !== "hls" && streamType !== "dash") {
        const probeText = await fetchWithRetry(msg.url, job, { asText: true });
        streamType = detectStreamType(msg.url, probeText, null);
      }

      const outcome =
        streamType === "dash"
          ? await downloadDashStream(msg, job, writer, emitProgress)
          : await downloadHlsStream(msg, job, writer, emitProgress);

      if (!outcome.ok) {
        await writer.abortCleanup();
        return Object.assign({ type: "WORKER_RESULT", reqId, streamJobId }, outcome);
      }

      const finalFileName =
        msg.opfsFileName || "ms_stream_" + streamJobId + "." + (outcome.ext || "mp4");
      const fin = await writer.finalize(finalFileName);

      const res = {
        type: "WORKER_RESULT",
        reqId,
        ok: true,
        streamJobId,
        opfsFileName: fin.opfsFileName,
        ext: outcome.ext,
        mime: outcome.mime,
        bytesWritten: fin.bytesWritten,
        totalSegments: outcome.totalSegments
      };
      if (fin.fallbackChunks) {
        res.fallbackChunks = fin.fallbackChunks;
      }
      return res;
    } catch (err) {
      if (writer) {
        try {
          await writer.abortCleanup();
        } catch (_) {
          // Ignore cleanup errors
        }
      }
      return {
        type: "WORKER_RESULT",
        reqId,
        ok: false,
        streamJobId,
        error: job.aborted ? "STREAM_ABORTED" : errMsg(err)
      };
    } finally {
      activeJobs.delete(streamJobId);
    }
  }

  function handleAbortStream(msg) {
    const job = msg.streamJobId ? activeJobs.get(msg.streamJobId) : null;
    if (job) {
      job.aborted = true;
      for (const ctrl of job.controllers) {
        try {
          ctrl.abort();
        } catch (_) {
          // Ignore
        }
      }
    }
    if (msg.reqId) {
      return {
        type: "WORKER_RESULT",
        reqId: msg.reqId,
        ok: true,
        streamJobId: msg.streamJobId,
        aborted: true
      };
    }
    return null;
  }

  // --- MSE Track Loading & 3-Scenario Multi-Codec Muxing ---
  async function readOpfsFileBytesWorker(fileName) {
    if (
      !fileName ||
      typeof navigator === "undefined" ||
      !navigator.storage ||
      typeof navigator.storage.getDirectory !== "function"
    ) {
      return new Uint8Array(0);
    }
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
        const size = typeof handle.getSize === "function" ? await Promise.resolve(handle.getSize()) : 0;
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

  async function loadMseTrackBytes(track) {
    const parts = [];
    if (track && typeof track.opfsTrackFile === "string" && track.opfsTrackFile) {
      const opfsBytes = await readOpfsFileBytesWorker(track.opfsTrackFile);
      if (opfsBytes && opfsBytes.byteLength > 0) {
        parts.push(opfsBytes);
      }
    }
    if (track && Array.isArray(track.chunks)) {
      for (let i = 0; i < track.chunks.length; i += 1) {
        const ch = track.chunks[i];
        if (!ch) continue;
        const u8 =
          ch instanceof Uint8Array
            ? ch
            : ch instanceof ArrayBuffer
              ? new Uint8Array(ch)
              : ArrayBuffer.isView(ch)
                ? new Uint8Array(ch.buffer, ch.byteOffset, ch.byteLength)
                : null;
        if (u8 && u8.byteLength > 0) {
          parts.push(u8);
        }
      }
    }
    if (parts.length === 0) return new Uint8Array(0);
    if (parts.length === 1) return parts[0];
    return MediaSieveMuxer.concatUint8Arrays(parts);
  }

  function inferContainerFormat(bytes, mimeType) {
    if (MediaSieveMuxer.isIsoBmff(bytes)) return "fmp4";
    if (MediaSieveMuxer.isWebm(bytes)) return "webm";
    const lower = String(mimeType || "").toLowerCase();
    if (lower.includes("webm")) return "webm";
    if (lower.includes("mp4") || lower.includes("m4a") || lower.includes("m4v")) return "fmp4";
    return "unknown";
  }

  async function muxMseInternal(captureIdInput, rawTracksInput) {
    const captureId = captureIdInput || "cap_" + Date.now();
    const rawTracks = Array.isArray(rawTracksInput) ? rawTracksInput : [];
    if (rawTracks.length === 0) {
      return { ok: false, error: "EMPTY_MSE_CAPTURE" };
    }

    const partName = "ms_mse_" + captureId + ".part";
    const audioPartName = "ms_mse_" + captureId + "_audio.part";
    let writer = null;
    let audioWriter = null;

    try {
      const loadedTracks = [];
      for (let i = 0; i < rawTracks.length; i += 1) {
        const t = rawTracks[i];
        const bytes = await loadMseTrackBytes(t);
        if (bytes.byteLength > 0) {
          const mimeStr = typeof t.mimeType === "string" ? t.mimeType : "";
          const inferredKind =
            t.kind === "video" || t.kind === "audio"
              ? t.kind
              : mimeStr.toLowerCase().startsWith("video/")
                ? "video"
                : mimeStr.toLowerCase().startsWith("audio/")
                  ? "audio"
                  : "unknown";
          loadedTracks.push({
            trackId: t.trackId || "t_" + i,
            kind: inferredKind,
            mimeType: mimeStr,
            bytes
          });
        }
      }

      if (loadedTracks.length === 0) {
        return { ok: false, error: "EMPTY_MSE_CAPTURE" };
      }

      const videoTrack = loadedTracks.find((t) => t.kind === "video") || null;
      const audioTrack = loadedTracks.find((t) => t.kind === "audio") || null;

      writer = await createOpfsStreamWriter(partName);

      // Dual-track scenarios (Video + Audio)
      if (videoTrack && audioTrack) {
        const vBytes = videoTrack.bytes;
        const aBytes = audioTrack.bytes;
        const vIsIso = MediaSieveMuxer.isIsoBmff(vBytes);
        const aIsIso = MediaSieveMuxer.isIsoBmff(aBytes);
        const vIsWebm = MediaSieveMuxer.isWebm(vBytes);
        const aIsWebm = MediaSieveMuxer.isWebm(aBytes);

        // Scenario A: fMP4 + fMP4 -> flatten to Standard MP4 (+faststart), fallback to Fmp4TrackMerger
        if (vIsIso && aIsIso) {
          const vParsed = MediaSieveMuxer.extractIsoInitAndFragments(vBytes);
          const aParsed = MediaSieveMuxer.extractIsoInitAndFragments(aBytes);
          if (vParsed.initBytes && aParsed.initBytes) {
            const plan = tryPlanStandardMp4({
              videoInit: vParsed.initBytes,
              videoFragments: vParsed.fragments,
              audioInit: aParsed.initBytes,
              audioFragments: aParsed.fragments
            });
            if (plan) {
              await writeStandardMp4PlanToWriter(writer, plan);
            } else {
              const merger = new MediaSieveMuxer.Fmp4TrackMerger();
              const mergedInit = merger.mergeInit(vParsed.initBytes, aParsed.initBytes);
              await writer.write(mergedInit);

              const maxLen = Math.max(vParsed.fragments.length, aParsed.fragments.length);
              for (let i = 0; i < maxLen; i += 1) {
                if (i < vParsed.fragments.length) {
                  await writer.write(merger.processVideoFragment(vParsed.fragments[i]));
                }
                if (i < aParsed.fragments.length) {
                  await writer.write(merger.processAudioFragment(aParsed.fragments[i]));
                }
              }
            }

            const fin = await writer.finalize("ms_mse_" + captureId + ".mp4");
            const res = {
              ok: true,
              captureId,
              opfsFileName: fin.opfsFileName,
              ext: "mp4",
              mime: "video/mp4",
              bytesWritten: fin.bytesWritten,
              splitTracks: false,
              companionAudio: null
            };
            if (fin.fallbackChunks) res.fallbackChunks = fin.fallbackChunks;
            return res;
          }
        }

        // Scenario B: WebM + WebM -> single dual-track .webm
        if (vIsWebm && aIsWebm && MediaSieveMuxer.WebmTrackMerger) {
          let mergedWebm = null;
          try {
            mergedWebm = MediaSieveMuxer.WebmTrackMerger.mergeToChunks(vBytes, aBytes);
          } catch (_) {
            mergedWebm = null;
          }
          if (mergedWebm && mergedWebm.initSegment && mergedWebm.initSegment.byteLength > 0) {
            await writer.write(mergedWebm.initSegment);
            for (let c = 0; c < mergedWebm.clusters.length; c += 1) {
              await writer.write(mergedWebm.clusters[c]);
            }
            const fin = await writer.finalize("ms_mse_" + captureId + ".webm");
            const res = {
              ok: true,
              captureId,
              opfsFileName: fin.opfsFileName,
              ext: "webm",
              mime: "video/webm",
              bytesWritten: fin.bytesWritten,
              splitTracks: false,
              companionAudio: null
            };
            if (fin.fallbackChunks) res.fallbackChunks = fin.fallbackChunks;
            return res;
          }
        }

        // Scenario C: Mixed Containers (e.g. WebM video + fMP4 audio or vice versa) — NEVER drop audio!
        const vFmt = inferContainerFormat(vBytes, videoTrack.mimeType);
        const aFmt = inferContainerFormat(aBytes, audioTrack.mimeType);
        const vExt = vFmt === "webm" ? "webm" : "mp4";
        const vMime = vFmt === "webm" ? "video/webm" : "video/mp4";
        const aExt = aFmt === "webm" ? "webm" : "m4a";
        const aMime = aFmt === "webm" ? "audio/webm" : "audio/mp4";

        let vPlan = null;
        if (vIsIso) {
          const vp = MediaSieveMuxer.extractIsoInitAndFragments(vBytes);
          if (vp.initBytes && vp.fragments.length > 0) {
            vPlan = tryPlanStandardMp4({ videoInit: vp.initBytes, videoFragments: vp.fragments });
          }
        }
        if (vPlan) {
          await writeStandardMp4PlanToWriter(writer, vPlan);
        } else {
          await writer.write(vBytes);
        }
        const vFin = await writer.finalize("ms_mse_" + captureId + "." + vExt);

        audioWriter = await createOpfsStreamWriter(audioPartName);
        let aPlan = null;
        if (aIsIso) {
          const ap = MediaSieveMuxer.extractIsoInitAndFragments(aBytes);
          if (ap.initBytes && ap.fragments.length > 0) {
            aPlan = tryPlanStandardMp4({ audioInit: ap.initBytes, audioFragments: ap.fragments });
          }
        }
        if (aPlan) {
          await writeStandardMp4PlanToWriter(audioWriter, aPlan);
        } else {
          await audioWriter.write(aBytes);
        }
        const aFin = await audioWriter.finalize("ms_mse_" + captureId + "_audio." + aExt);

        const companionAudio = {
          opfsFileName: aFin.opfsFileName,
          ext: aExt,
          mime: aMime,
          bytesWritten: aFin.bytesWritten
        };
        if (aFin.fallbackChunks) {
          companionAudio.fallbackChunks = aFin.fallbackChunks;
        }

        const res = {
          ok: true,
          captureId,
          opfsFileName: vFin.opfsFileName,
          ext: vExt,
          mime: vMime,
          bytesWritten: vFin.bytesWritten,
          splitTracks: true,
          companionAudio
        };
        if (vFin.fallbackChunks) res.fallbackChunks = vFin.fallbackChunks;
        return res;
      }

      // Single-track MSE (video-only or audio-only)
      const chosen = videoTrack || audioTrack || loadedTracks[0];
      const fmt = inferContainerFormat(chosen.bytes, chosen.mimeType);
      const isWebmTrack = fmt === "webm";
      const isAudioOnly = chosen.kind === "audio";
      const outExt = isWebmTrack ? "webm" : isAudioOnly ? "m4a" : "mp4";
      const outMime = isWebmTrack
        ? isAudioOnly
          ? "audio/webm"
          : "video/webm"
        : isAudioOnly
          ? "audio/mp4"
          : "video/mp4";

      let singlePlan = null;
      if (!isWebmTrack && MediaSieveMuxer.isIsoBmff(chosen.bytes)) {
        const parsed = MediaSieveMuxer.extractIsoInitAndFragments(chosen.bytes);
        if (parsed.initBytes && parsed.fragments.length > 0) {
          singlePlan = tryPlanStandardMp4(
            isAudioOnly
              ? { audioInit: parsed.initBytes, audioFragments: parsed.fragments }
              : { videoInit: parsed.initBytes, videoFragments: parsed.fragments }
          );
        }
      }
      if (singlePlan) {
        await writeStandardMp4PlanToWriter(writer, singlePlan);
      } else {
        await writer.write(chosen.bytes);
      }
      const fin = await writer.finalize("ms_mse_" + captureId + "." + outExt);
      const res = {
        ok: true,
        captureId,
        opfsFileName: fin.opfsFileName,
        ext: outExt,
        mime: outMime,
        bytesWritten: fin.bytesWritten,
        splitTracks: false,
        companionAudio: null
      };
      if (fin.fallbackChunks) {
        res.fallbackChunks = fin.fallbackChunks;
      }
      return res;
    } catch (err) {
      if (writer) {
        try {
          await writer.abortCleanup();
        } catch (_) {
          // Ignore
        }
      }
      if (audioWriter) {
        try {
          await audioWriter.abortCleanup();
        } catch (_) {
          // Ignore
        }
      }
      return { ok: false, error: errMsg(err) };
    }
  }

  async function handleMuxMse(msg) {
    const res = await muxMseInternal(msg.captureId, msg.tracks);
    return Object.assign({ type: "WORKER_RESULT", reqId: msg.reqId }, res);
  }

  // --- Filename, MIME & OPFS File Utilities for ZIP Pipeline ---
  const MIME_EXT_MAP = {
    "image/jpeg": "jpg",
    "image/jpg": "jpg",
    "image/png": "png",
    "image/webp": "webp",
    "image/gif": "gif",
    "image/svg+xml": "svg",
    "image/avif": "avif",
    "image/bmp": "bmp",
    "image/x-icon": "ico",
    "image/vnd.microsoft.icon": "ico",
    "image/tiff": "tiff",
    "video/mp4": "mp4",
    "video/webm": "webm",
    "video/quicktime": "mov",
    "video/x-matroska": "mkv",
    "video/mp2t": "ts",
    "video/ogg": "ogv",
    "video/x-msvideo": "avi",
    "audio/mpeg": "mp3",
    "audio/mp3": "mp3",
    "audio/mp4": "m4a",
    "audio/x-m4a": "m4a",
    "audio/aac": "aac",
    "audio/webm": "webm",
    "audio/ogg": "ogg",
    "audio/wav": "wav",
    "audio/x-wav": "wav",
    "audio/wave": "wav",
    "audio/flac": "flac",
    "application/vnd.apple.mpegurl": "m3u8",
    "application/x-mpegurl": "m3u8",
    "application/dash+xml": "mpd",
    "text/vtt": "vtt",
    "application/x-subrip": "srt",
    "application/json": "json"
  };

  function sanitizeExt(ext) {
    if (!ext || typeof ext !== "string") return "";
    const cleaned = ext.trim().replace(/^\.+/, "").toLowerCase().replace(/[^a-z0-9]/g, "");
    if (!cleaned || cleaned.length > 8) return "";
    return cleaned;
  }

  function mimeToExt(mime) {
    if (!mime || typeof mime !== "string") return "";
    const base = mime.split(";")[0].trim().toLowerCase();
    if (!base || base === "application/octet-stream" || base === "binary/octet-stream") {
      return "";
    }
    return MIME_EXT_MAP[base] || "";
  }

  function extFromContentDisposition(headerVal) {
    if (!headerVal || typeof headerVal !== "string") return "";
    let filename = "";
    const utf8Match = /filename\*\s*=\s*(?:UTF-8''|utf-8'')([^;\r\n]+)/i.exec(headerVal);
    if (utf8Match && utf8Match[1]) {
      try {
        filename = decodeURIComponent(utf8Match[1].trim().replace(/^["']|["']$/g, ""));
      } catch (_) {
        filename = utf8Match[1].trim();
      }
    } else {
      const plainMatch = /filename\s*=\s*("([^"]+)"|([^;\r\n]+))/i.exec(headerVal);
      if (plainMatch) {
        filename = (plainMatch[2] || plainMatch[3] || "").trim();
      }
    }
    if (!filename) return "";
    const dotIdx = filename.lastIndexOf(".");
    if (dotIdx <= 0 || dotIdx === filename.length - 1) return "";
    return sanitizeExt(filename.slice(dotIdx + 1));
  }

  function extFromUrlPathname(urlStr) {
    if (!urlStr || typeof urlStr !== "string") return "";
    try {
      const parsed = new URL(urlStr);
      const path = parsed.pathname || "";
      const slashIdx = path.lastIndexOf("/");
      const base = slashIdx >= 0 ? path.slice(slashIdx + 1) : path;
      const dotIdx = base.lastIndexOf(".");
      if (dotIdx <= 0 || dotIdx === base.length - 1) return "";
      return sanitizeExt(base.slice(dotIdx + 1));
    } catch (_) {
      return "";
    }
  }

  function extFromKind(kind) {
    if (kind === "image") return "jpg";
    if (kind === "video" || kind === "stream") return "mp4";
    if (kind === "audio") return "m4a";
    return "bin";
  }

  function resolveFinalExt(item, contentType, contentDisposition, finalUrl) {
    const initial = sanitizeExt(item.initialExt);
    if (!item.needsMimeExt && initial) {
      return initial;
    }
    return (
      mimeToExt(contentType) ||
      extFromContentDisposition(contentDisposition) ||
      extFromUrlPathname(finalUrl || item.url) ||
      mimeToExt(item.mime) ||
      (initial && initial !== "bin" ? initial : "") ||
      extFromKind(item.kind)
    );
  }

  function sanitizeStem(rawName) {
    const str = typeof rawName === "string" ? rawName : "";
    const noDirs = str.replace(/^.*[/\\]/, "");
    const cleaned = noDirs
      .replace(/[<>:"/\\|?*\x00-\x1f]/g, "_")
      .replace(/\s+/g, " ")
      .trim()
      .replace(/^\.+|\.+$/g, "");
    if (!cleaned) return "media";
    return cleaned.length > 120 ? cleaned.slice(0, 120) : cleaned;
  }

  function toUint8Array(buf) {
    if (!buf) return new Uint8Array(0);
    if (buf instanceof Uint8Array) return buf;
    if (buf instanceof ArrayBuffer) return new Uint8Array(buf);
    if (ArrayBuffer.isView(buf)) {
      return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
    }
    return new Uint8Array(0);
  }

  function decodeDataUrl(dataUrl) {
    const commaIdx = dataUrl.indexOf(",");
    if (commaIdx === -1) {
      throw new Error("INVALID_DATA_URL");
    }
    const header = dataUrl.slice(5, commaIdx);
    const body = dataUrl.slice(commaIdx + 1);
    const parts = header.split(";");
    const mime = parts[0] && parts[0].includes("/") ? parts[0].trim() : "";
    const isBase64 = parts.some((p) => p.trim().toLowerCase() === "base64");
    if (isBase64) {
      const bin = atob(body.replace(/\s+/g, ""));
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i += 1) {
        out[i] = bin.charCodeAt(i);
      }
      return { bytes: out, mime };
    }
    const decoded = decodeURIComponent(body);
    return { bytes: new TextEncoder().encode(decoded), mime };
  }

  async function deleteOpfsFileQuietly(fileName) {
    if (
      !fileName ||
      typeof navigator === "undefined" ||
      !navigator.storage ||
      typeof navigator.storage.getDirectory !== "function"
    ) {
      return;
    }
    try {
      const root = await navigator.storage.getDirectory();
      await root.removeEntry(fileName);
    } catch (_) {
      // Ignore cleanup errors
    }
  }

  async function streamOpfsFileToZipWriter(fileName, zipWriter, job) {
    const root = await navigator.storage.getDirectory();
    const fh = await root.getFileHandle(fileName);
    if (typeof fh.getFile === "function") {
      const file = await fh.getFile();
      if (file && typeof file.slice === "function" && typeof file.size === "number") {
        let offset = 0;
        while (offset < file.size) {
          throwIfAborted(job);
          const end = Math.min(offset + ZIP_TWO_MB, file.size);
          const slice = file.slice(offset, end);
          const ab = await slice.arrayBuffer();
          await zipWriter.appendEntryData(new Uint8Array(ab));
          offset = end;
        }
        return;
      }
      if (file && file._buf) {
        const buf = file._buf;
        for (let offset = 0; offset < buf.byteLength; offset += ZIP_TWO_MB) {
          throwIfAborted(job);
          const end = Math.min(offset + ZIP_TWO_MB, buf.byteLength);
          await zipWriter.appendEntryData(buf.subarray(offset, end));
        }
        return;
      }
      if (file && typeof file.arrayBuffer === "function") {
        const full = new Uint8Array(await file.arrayBuffer());
        for (let offset = 0; offset < full.byteLength; offset += ZIP_TWO_MB) {
          throwIfAborted(job);
          const end = Math.min(offset + ZIP_TWO_MB, full.byteLength);
          await zipWriter.appendEntryData(full.subarray(offset, end));
        }
        return;
      }
    }
    if (typeof fh.createSyncAccessHandle === "function") {
      const handle = await fh.createSyncAccessHandle();
      try {
        const size = typeof handle.getSize === "function" ? await Promise.resolve(handle.getSize()) : 0;
        const readBuf = new Uint8Array(Math.min(ZIP_TWO_MB, Math.max(1, size)));
        let offset = 0;
        while (offset < size) {
          throwIfAborted(job);
          const len = Math.min(ZIP_TWO_MB, size - offset);
          const n = await Promise.resolve(handle.read(readBuf.subarray(0, len), { at: offset }));
          const actual = typeof n === "number" && n > 0 ? n : len;
          await zipWriter.appendEntryData(readBuf.subarray(0, actual));
          offset += actual;
        }
      } finally {
        if (typeof handle.close === "function") {
          await Promise.resolve(handle.close());
        }
      }
    }
  }

  // --- PKZIP + ZIP64 Streaming Writer ---
  async function createOpfsZipWriter(jobId) {
    const partName = "ms_zip_" + jobId + ".part";
    const finalZipName = "ms_zip_" + jobId + ".zip";
    const encoder = new TextEncoder();
    const usedNamesLower = new Set();
    const entries = [];

    let writerOffset = 0;
    let activeEntry = null;
    let closed = false;

    const hasOpfs =
      typeof navigator !== "undefined" &&
      navigator.storage &&
      typeof navigator.storage.getDirectory === "function";

    let root = null;
    let fileHandle = null;
    let syncHandle = null;
    let writable = null;
    let memBuf = null;
    let memSize = 0;

    if (hasOpfs) {
      root = await navigator.storage.getDirectory();
      fileHandle = await root.getFileHandle(partName, { create: true });
      if (typeof fileHandle.createSyncAccessHandle === "function") {
        syncHandle = await fileHandle.createSyncAccessHandle();
      } else if (typeof fileHandle.createWritable === "function") {
        writable = await fileHandle.createWritable();
      } else {
        throw new Error("OPFS handle lacks createSyncAccessHandle and createWritable");
      }
    } else {
      memBuf = new Uint8Array(64 * 1024);
    }

    function ensureMemCapacity(needed) {
      if (needed <= memBuf.byteLength) return;
      let newCap = memBuf.byteLength;
      while (newCap < needed) {
        newCap *= 2;
      }
      const next = new Uint8Array(newCap);
      next.set(memBuf.subarray(0, memSize), 0);
      memBuf = next;
    }

    async function writeAt(offset, bytes) {
      if (!bytes || bytes.byteLength === 0) return;
      if (syncHandle) {
        let pos = 0;
        while (pos < bytes.byteLength) {
          const n = await Promise.resolve(
            syncHandle.write(bytes.subarray(pos), { at: offset + pos })
          );
          const written = typeof n === "number" ? n : bytes.byteLength - pos;
          if (written <= 0) throw new Error("OPFS sync write failed");
          pos += written;
        }
      } else if (writable) {
        if (typeof writable.seek === "function") {
          await Promise.resolve(writable.seek(offset));
          await Promise.resolve(writable.write(bytes));
        } else {
          await Promise.resolve(writable.write({ type: "write", position: offset, data: bytes }));
        }
      } else {
        const end = offset + bytes.byteLength;
        ensureMemCapacity(end);
        memBuf.set(bytes, offset);
        if (end > memSize) {
          memSize = end;
        }
      }
    }

    async function truncateTo(size) {
      if (syncHandle) {
        await Promise.resolve(syncHandle.truncate(size));
      } else if (writable) {
        await Promise.resolve(writable.truncate(size));
      } else {
        memSize = size;
      }
    }

    async function closeHandles() {
      if (closed) return;
      closed = true;
      if (syncHandle) {
        try {
          if (typeof syncHandle.flush === "function") {
            await Promise.resolve(syncHandle.flush());
          }
        } finally {
          if (typeof syncHandle.close === "function") {
            await Promise.resolve(syncHandle.close());
          }
        }
      } else if (writable) {
        if (typeof writable.close === "function") {
          await Promise.resolve(writable.close());
        }
      }
    }

    function allocateFlatName(seqNum, padWidth, baseName, suffix, ext) {
      const width = Math.max(1, Number(padWidth) || 3);
      const prefix = String(seqNum != null ? seqNum : 0).padStart(width, "0");
      const safeStem = sanitizeStem(baseName);
      const safeSuffix = suffix ? String(suffix).replace(/[<>:"/\\|?*\x00-\x1f]/g, "_") : "";
      const safeExt = sanitizeExt(ext) || "bin";

      let candidate = `${prefix}_${safeStem}${safeSuffix}.${safeExt}`;
      if (usedNamesLower.has(candidate.toLowerCase())) {
        let counter = 2;
        while (true) {
          const next = `${prefix}_${safeStem}${safeSuffix}_${counter}.${safeExt}`;
          if (!usedNamesLower.has(next.toLowerCase())) {
            candidate = next;
            break;
          }
          counter += 1;
        }
      }
      usedNamesLower.add(candidate.toLowerCase());
      return candidate;
    }

    async function beginEntry(entryName) {
      const nameBytes = encoder.encode(entryName);
      const entryStartOffset = writerOffset;
      const { dosTime, dosDate } = getDosDateTime();

      const header = new Uint8Array(30 + nameBytes.byteLength + 20);
      const view = new DataView(header.buffer);
      view.setUint32(0, 0x04034b50, true);
      view.setUint16(4, 20, true);
      view.setUint16(6, 0x0800, true);
      view.setUint16(8, 0, true);
      view.setUint16(10, dosTime, true);
      view.setUint16(12, dosDate, true);
      view.setUint32(14, 0, true);
      view.setUint32(18, 0, true);
      view.setUint32(22, 0, true);
      view.setUint16(26, nameBytes.byteLength, true);
      view.setUint16(28, 20, true);
      header.set(nameBytes, 30);

      const extraOff = 30 + nameBytes.byteLength;
      view.setUint16(extraOff, 0x534d, true);
      view.setUint16(extraOff + 2, 16, true);

      await writeAt(entryStartOffset, header);
      writerOffset += header.byteLength;

      activeEntry = {
        name: entryName,
        nameBytes,
        entryStartOffset,
        entrySize: 0,
        crcState: 0xffffffff,
        dosTime,
        dosDate
      };
    }

    async function appendEntryData(chunk) {
      if (!activeEntry) throw new Error("NO_ACTIVE_ZIP_ENTRY");
      if (!chunk || chunk.byteLength === 0) return;
      const u8 = toUint8Array(chunk);
      if (u8.byteLength === 0) return;
      activeEntry.crcState = crc32Update(activeEntry.crcState, u8);
      await writeAt(writerOffset, u8);
      writerOffset += u8.byteLength;
      activeEntry.entrySize += u8.byteLength;
    }

    async function endEntry() {
      if (!activeEntry) throw new Error("NO_ACTIVE_ZIP_ENTRY");
      const finalCrc = (activeEntry.crcState ^ 0xffffffff) >>> 0;
      const size = activeEntry.entrySize;
      const isZip64Size = size >= 0xffffffff;

      if (!isZip64Size) {
        const patch = new Uint8Array(12);
        const pv = new DataView(patch.buffer);
        pv.setUint32(0, finalCrc, true);
        pv.setUint32(4, size, true);
        pv.setUint32(8, size, true);
        await writeAt(activeEntry.entryStartOffset + 14, patch);
      } else {
        const verPatch = new Uint8Array(2);
        new DataView(verPatch.buffer).setUint16(0, 45, true);
        await writeAt(activeEntry.entryStartOffset + 4, verPatch);

        const descPatch = new Uint8Array(12);
        const dv = new DataView(descPatch.buffer);
        dv.setUint32(0, finalCrc, true);
        dv.setUint32(4, 0xffffffff, true);
        dv.setUint32(8, 0xffffffff, true);
        await writeAt(activeEntry.entryStartOffset + 14, descPatch);

        const z64Extra = new Uint8Array(20);
        const zv = new DataView(z64Extra.buffer);
        zv.setUint16(0, 0x0001, true);
        zv.setUint16(2, 16, true);
        zv.setBigUint64(4, BigInt(size), true);
        zv.setBigUint64(12, BigInt(size), true);
        await writeAt(activeEntry.entryStartOffset + 30 + activeEntry.nameBytes.byteLength, z64Extra);
      }

      entries.push({
        nameBytes: activeEntry.nameBytes,
        crc32: finalCrc,
        size,
        localHeaderOffset: activeEntry.entryStartOffset,
        dosTime: activeEntry.dosTime,
        dosDate: activeEntry.dosDate,
        isZip64Size
      });
      const doneName = activeEntry.name;
      activeEntry = null;
      return doneName;
    }

    async function abortEntry() {
      if (!activeEntry) return;
      const rollbackOffset = activeEntry.entryStartOffset;
      activeEntry = null;
      await truncateTo(rollbackOffset);
      writerOffset = rollbackOffset;
    }

    async function finalize() {
      const cdOffset = writerOffset;
      let anyEntryZip64 = false;

      for (let i = 0; i < entries.length; i += 1) {
        const e = entries[i];
        const needSize64 = e.size >= 0xffffffff;
        const needOffset64 = e.localHeaderOffset >= 0xffffffff;
        if (needSize64 || needOffset64) {
          anyEntryZip64 = true;
        }
        const z64PayloadLen = (needSize64 ? 16 : 0) + (needOffset64 ? 8 : 0);
        const extraLen = z64PayloadLen > 0 ? 4 + z64PayloadLen : 0;

        const cdRec = new Uint8Array(46 + e.nameBytes.byteLength + extraLen);
        const cv = new DataView(cdRec.buffer);
        const ver = needSize64 || needOffset64 ? 45 : 20;
        cv.setUint32(0, 0x02014b50, true);
        cv.setUint16(4, ver, true);
        cv.setUint16(6, ver, true);
        cv.setUint16(8, 0x0800, true);
        cv.setUint16(10, 0, true);
        cv.setUint16(12, e.dosTime, true);
        cv.setUint16(14, e.dosDate, true);
        cv.setUint32(16, e.crc32, true);
        cv.setUint32(20, needSize64 ? 0xffffffff : e.size, true);
        cv.setUint32(24, needSize64 ? 0xffffffff : e.size, true);
        cv.setUint16(28, e.nameBytes.byteLength, true);
        cv.setUint16(30, extraLen, true);
        cv.setUint16(32, 0, true);
        cv.setUint16(34, 0, true);
        cv.setUint16(36, 0, true);
        cv.setUint32(38, 0, true);
        cv.setUint32(42, needOffset64 ? 0xffffffff : e.localHeaderOffset, true);
        cdRec.set(e.nameBytes, 46);

        if (extraLen > 0) {
          let p = 46 + e.nameBytes.byteLength;
          cv.setUint16(p, 0x0001, true);
          cv.setUint16(p + 2, z64PayloadLen, true);
          p += 4;
          if (needSize64) {
            cv.setBigUint64(p, BigInt(e.size), true);
            cv.setBigUint64(p + 8, BigInt(e.size), true);
            p += 16;
          }
          if (needOffset64) {
            cv.setBigUint64(p, BigInt(e.localHeaderOffset), true);
          }
        }

        await writeAt(writerOffset, cdRec);
        writerOffset += cdRec.byteLength;
      }

      const cdSize = writerOffset - cdOffset;
      const needZip64Eocd =
        entries.length >= 0xffff ||
        cdSize >= 0xffffffff ||
        cdOffset >= 0xffffffff ||
        anyEntryZip64;

      if (needZip64Eocd) {
        const z64EocdOffset = writerOffset;
        const z64Eocd = new Uint8Array(56);
        const zv = new DataView(z64Eocd.buffer);
        zv.setUint32(0, 0x06064b50, true);
        zv.setBigUint64(4, 44n, true);
        zv.setUint16(12, 45, true);
        zv.setUint16(14, 45, true);
        zv.setUint32(16, 0, true);
        zv.setUint32(20, 0, true);
        zv.setBigUint64(24, BigInt(entries.length), true);
        zv.setBigUint64(32, BigInt(entries.length), true);
        zv.setBigUint64(40, BigInt(cdSize), true);
        zv.setBigUint64(48, BigInt(cdOffset), true);
        await writeAt(writerOffset, z64Eocd);
        writerOffset += z64Eocd.byteLength;

        const z64Loc = new Uint8Array(20);
        const lv = new DataView(z64Loc.buffer);
        lv.setUint32(0, 0x07064b50, true);
        lv.setUint32(4, 0, true);
        lv.setBigUint64(8, BigInt(z64EocdOffset), true);
        lv.setUint32(16, 1, true);
        await writeAt(writerOffset, z64Loc);
        writerOffset += z64Loc.byteLength;
      }

      const eocd = new Uint8Array(22);
      const ev = new DataView(eocd.buffer);
      ev.setUint32(0, 0x06054b50, true);
      ev.setUint16(4, 0, true);
      ev.setUint16(6, 0, true);
      ev.setUint16(8, entries.length >= 0xffff ? 0xffff : entries.length, true);
      ev.setUint16(10, entries.length >= 0xffff ? 0xffff : entries.length, true);
      ev.setUint32(12, cdSize >= 0xffffffff ? 0xffffffff : cdSize, true);
      ev.setUint32(16, cdOffset >= 0xffffffff ? 0xffffffff : cdOffset, true);
      ev.setUint16(20, 0, true);
      await writeAt(writerOffset, eocd);
      writerOffset += eocd.byteLength;

      await closeHandles();

      if (!hasOpfs) {
        return {
          opfsFileName: null,
          fallbackChunks: [memBuf.slice(0, memSize)],
          byteLength: writerOffset,
          entryCount: entries.length
        };
      }

      let resolvedName = partName;
      if (fileHandle && typeof fileHandle.move === "function") {
        try {
          await fileHandle.move(finalZipName);
          resolvedName = finalZipName;
        } catch (_) {
          resolvedName = partName;
        }
      }

      return {
        opfsFileName: resolvedName,
        fallbackChunks: null,
        byteLength: writerOffset,
        entryCount: entries.length
      };
    }

    async function abortCleanup() {
      activeEntry = null;
      if (!hasOpfs) {
        memBuf = new Uint8Array(0);
        memSize = 0;
        return;
      }
      try {
        if (writable && !closed && typeof writable.abort === "function") {
          closed = true;
          await Promise.resolve(writable.abort());
        } else {
          await closeHandles();
        }
      } catch (_) {
        // Ignore close/abort errors
      } finally {
        try {
          if (root) await root.removeEntry(partName);
        } catch (_) {
          // Ignore remove errors
        }
      }
    }

    return {
      allocateFlatName,
      beginEntry,
      appendEntryData,
      endEntry,
      abortEntry,
      finalize,
      abortCleanup,
      getBytesWritten: () => writerOffset,
      getEntryCount: () => entries.length
    };
  }

  // --- Reverse RPC (Worker -> Offscreen) ---
  function callOffscreenRpc(action, params, job) {
    throwIfAborted(job);
    const rpcId = "rpc_" + (rpcSeq += 1) + "_" + Date.now();
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        pendingRpcRequests.delete(rpcId);
        reject(new Error("RPC_TIMEOUT_" + action));
      }, RPC_TIMEOUT_MS);
      if (timer && typeof timer.unref === "function") {
        timer.unref();
      }
      pendingRpcRequests.set(rpcId, { resolve, reject, timer, job });
      postOut(Object.assign({ type: "WORKER_RPC_REQUEST", rpcId, action }, params || {}));
    });
  }

  function handleRpcResponse(msg) {
    const rpcId = msg.rpcId;
    if (!rpcId || !pendingRpcRequests.has(rpcId)) return;
    const entry = pendingRpcRequests.get(rpcId);
    pendingRpcRequests.delete(rpcId);
    clearTimeout(entry.timer);
    entry.resolve(msg);
  }

  function rejectPendingRpcsForJob(job) {
    for (const [rpcId, entry] of pendingRpcRequests.entries()) {
      if (entry.job === job) {
        pendingRpcRequests.delete(rpcId);
        clearTimeout(entry.timer);
        const err = new Error("STREAM_ABORTED");
        err.name = "AbortError";
        entry.reject(err);
      }
    }
  }

  // --- Unified ZIP Media Pipelines ---
  function isPlainHttpZipItem(item) {
    if (!item || item.captureId) return false;
    if (!item.downloadRawManifest && (item.streamType === "hls" || item.streamType === "dash")) {
      return false;
    }
    return /^https?:/i.test(item.url || "");
  }

  async function prefetchHttpZipItem(item, job) {
    const controller = typeof AbortController === "function" ? new AbortController() : null;
    if (controller && job && job.controllers) {
      job.controllers.add(controller);
    }
    const timerId = controller
      ? setTimeout(() => {
          try {
            controller.abort();
          } catch (_) {
            // Ignore
          }
        }, FETCH_TIMEOUT_MS)
      : null;
    if (timerId && typeof timerId.unref === "function") {
      timerId.unref();
    }

    try {
      throwIfAborted(job);
      if (typeof fetch !== "function") {
        throw new Error("Fetch unavailable in worker");
      }
      const cleanUrl = stripHashRep(item.url);
      const init = { method: "GET", credentials: "include" };
      if (controller && controller.signal) {
        init.signal = controller.signal;
      }

      const res = await fetch(cleanUrl, init);
      if (!res || !res.ok) {
        const status = res && typeof res.status === "number" ? res.status : 0;
        const err = new Error(status === 403 ? "SERVER_FORBIDDEN" : "HTTP_" + status);
        err.status = status;
        throw err;
      }

      const contentType = res.headers && typeof res.headers.get === "function" ? res.headers.get("content-type") || "" : "";
      const contentDisposition =
        res.headers && typeof res.headers.get === "function" ? res.headers.get("content-disposition") || "" : "";
      const finalExt = resolveFinalExt(item, contentType, contentDisposition, res.url || cleanUrl);

      if (res.body && typeof res.body.getReader === "function") {
        const reader = res.body.getReader();
        const bufferedChunks = [];
        let bufferedBytes = 0;
        let streamDone = false;

        try {
          while (bufferedBytes < ZIP_PREFETCH_BUFFER_CAP) {
            throwIfAborted(job);
            const { value, done } = await reader.read();
            if (done) {
              streamDone = true;
              break;
            }
            if (value && value.byteLength > 0) {
              const u8 = toUint8Array(value);
              bufferedChunks.push(u8);
              bufferedBytes += u8.byteLength;
            }
          }
        } catch (readErr) {
          try {
            await reader.cancel();
          } catch (_) {
            // Ignore
          }
          throw readErr;
        }

        if (streamDone) {
          try {
            reader.releaseLock();
          } catch (_) {
            // Ignore
          }
          return {
            ok: true,
            bufferedChunks,
            reader: null,
            finalExt,
            controller
          };
        }
        return {
          ok: true,
          bufferedChunks,
          reader,
          finalExt,
          controller
        };
      }

      const bytes = await readResponseBytes(res);
      return {
        ok: true,
        bufferedChunks: bytes.byteLength > 0 ? [bytes] : [],
        reader: null,
        finalExt,
        controller
      };
    } catch (err) {
      if (controller && job && job.controllers) {
        job.controllers.delete(controller);
      }
      return {
        ok: false,
        error: errMsg(err),
        isAbort: Boolean(job.aborted) || (err && err.name === "AbortError" && Boolean(job.aborted))
      };
    } finally {
      if (timerId) clearTimeout(timerId);
    }
  }

  function kickZipPrefetch(zipJob, fromIdx) {
    if (zipJob.aborted) return;
    let inFlight = 0;
    for (const entry of zipJob.prefetchMap.values()) {
      if (!entry.settled) inFlight += 1;
    }
    for (let i = fromIdx; i < zipJob.items.length && inFlight < ZIP_PREFETCH_LIMIT; i += 1) {
      if (zipJob.prefetchMap.has(i)) continue;
      const item = zipJob.items[i];
      if (!isPlainHttpZipItem(item)) continue;
      inFlight += 1;
      const record = { settled: false, result: null, promise: null };
      record.promise = prefetchHttpZipItem(item, zipJob).then((res) => {
        record.settled = true;
        record.result = res;
        return res;
      });
      zipJob.prefetchMap.set(i, record);
    }
  }

  async function runZipJob(zipJob) {
    let zipWriter = null;
    try {
      zipWriter = await createOpfsZipWriter(zipJob.jobId);
      zipJob.zipWriter = zipWriter;

      let lastProgressAt = 0;
      const emitZipProgress = (force) => {
        const now = Date.now();
        if (!force && now - lastProgressAt < PROGRESS_THROTTLE_MS) return;
        lastProgressAt = now;
        const totalItems = zipJob.allInputReceived
          ? zipJob.items.length
          : Math.max(zipJob.expectedTotal, zipJob.items.length);
        postOut({
          type: "WORKER_ZIP_PROGRESS",
          jobId: zipJob.jobId,
          completedItems: zipJob.completedItems,
          failedItems: zipJob.failedItems,
          totalItems,
          zipBytesWritten: zipWriter.getBytesWritten(),
          recoveredItems: zipJob.recoveredItems,
          splitTracksCount: zipJob.splitTracksCount,
          activeStreamProgress: zipJob.activeStreamProgress
        });
      };

      emitZipProgress(true);

      let idx = 0;
      while (true) {
        if (zipJob.aborted) break;

        if (idx >= zipJob.items.length) {
          if (zipJob.allInputReceived) break;
          await new Promise((resolve) => {
            zipJob.waiterResolve = resolve;
          });
          zipJob.waiterResolve = null;
          continue;
        }

        kickZipPrefetch(zipJob, idx);
        const item = zipJob.items[idx];
        const itemPad = item.padWidth != null ? item.padWidth : zipJob.padWidth;
        const outcome = {
          seqNum: item.seqNum,
          itemId: item.id,
          status: "done",
          error: null,
          fallbackRecovered: false,
          splitTracks: false,
          archiveNames: []
        };

        let entryStarted = false;
        try {
          if (item.captureId) {
            // Pipeline 4: MSE capture
            const rpcRes = await callOffscreenRpc(
              "WORKER_RPC_FINALIZE_MSE",
              { captureId: item.captureId },
              zipJob
            );
            const trackFiles = rpcRes && Array.isArray(rpcRes.allTrackOpfsFiles) ? rpcRes.allTrackOpfsFiles : [];
            const tempMuxFiles = [];
            try {
              if (!rpcRes || !rpcRes.ok) {
                throw new Error((rpcRes && rpcRes.error) || "MSE_FINALIZE_FAILED");
              }
              const muxRes = await muxMseInternal(item.captureId, rpcRes.tracks);
              if (!muxRes || !muxRes.ok) {
                throw new Error((muxRes && muxRes.error) || "MSE_MUX_FAILED");
              }
              if (muxRes.opfsFileName) tempMuxFiles.push(muxRes.opfsFileName);
              if (muxRes.companionAudio && muxRes.companionAudio.opfsFileName) {
                tempMuxFiles.push(muxRes.companionAudio.opfsFileName);
              }

              if (muxRes.splitTracks && muxRes.companionAudio) {
                outcome.splitTracks = true;
                const vName = zipWriter.allocateFlatName(
                  item.seqNum,
                  itemPad,
                  item.baseName,
                  "_video",
                  muxRes.ext || "mp4"
                );
                await zipWriter.beginEntry(vName);
                entryStarted = true;
                if (muxRes.opfsFileName) {
                  await streamOpfsFileToZipWriter(muxRes.opfsFileName, zipWriter, zipJob);
                } else if (Array.isArray(muxRes.fallbackChunks)) {
                  for (const ch of muxRes.fallbackChunks) {
                    await zipWriter.appendEntryData(ch);
                  }
                }
                await zipWriter.endEntry();
                entryStarted = false;
                outcome.archiveNames.push(vName);

                const aName = zipWriter.allocateFlatName(
                  item.seqNum,
                  itemPad,
                  item.baseName,
                  "_audio",
                  muxRes.companionAudio.ext || "m4a"
                );
                await zipWriter.beginEntry(aName);
                entryStarted = true;
                if (muxRes.companionAudio.opfsFileName) {
                  await streamOpfsFileToZipWriter(muxRes.companionAudio.opfsFileName, zipWriter, zipJob);
                } else if (Array.isArray(muxRes.companionAudio.fallbackChunks)) {
                  for (const ch of muxRes.companionAudio.fallbackChunks) {
                    await zipWriter.appendEntryData(ch);
                  }
                }
                await zipWriter.endEntry();
                entryStarted = false;
                outcome.archiveNames.push(aName);
                zipJob.splitTracksCount += 1;
              } else {
                const entryName = zipWriter.allocateFlatName(
                  item.seqNum,
                  itemPad,
                  item.baseName,
                  "",
                  muxRes.ext || item.initialExt || "mp4"
                );
                await zipWriter.beginEntry(entryName);
                entryStarted = true;
                if (muxRes.opfsFileName) {
                  await streamOpfsFileToZipWriter(muxRes.opfsFileName, zipWriter, zipJob);
                } else if (Array.isArray(muxRes.fallbackChunks)) {
                  for (const ch of muxRes.fallbackChunks) {
                    await zipWriter.appendEntryData(ch);
                  }
                }
                await zipWriter.endEntry();
                entryStarted = false;
                outcome.archiveNames.push(entryName);
              }
            } finally {
              for (const f of trackFiles) {
                await deleteOpfsFileQuietly(f);
              }
              for (const f of tempMuxFiles) {
                await deleteOpfsFileQuietly(f);
              }
            }
          } else if (!item.downloadRawManifest && (item.streamType === "hls" || item.streamType === "dash")) {
            // Pipeline 3: HLS / DASH stream
            const streamPartName = "ms_stream_zip_" + zipJob.jobId + "_" + item.seqNum + ".part";
            let streamWriter = null;
            let finalizedName = null;
            try {
              streamWriter = await createOpfsStreamWriter(streamPartName);
              const streamMsg = {
                url: item.url,
                variantUrl: item.variantUrl,
                audioUrl: item.audioUrl
              };
              const emitStreamProgress = (phase, fetchedSegments, totalSegments, bytesWritten, force) => {
                const percent =
                  totalSegments > 0
                    ? Math.min(100, Math.round((fetchedSegments / totalSegments) * 100))
                    : 0;
                zipJob.activeStreamProgress = {
                  seqNum: item.seqNum,
                  itemId: item.id,
                  phase,
                  percent,
                  fetchedSegments,
                  totalSegments,
                  bytesWritten
                };
                emitZipProgress(Boolean(force));
              };

              const streamRes =
                item.streamType === "dash"
                  ? await downloadDashStream(streamMsg, zipJob, streamWriter, emitStreamProgress)
                  : await downloadHlsStream(streamMsg, zipJob, streamWriter, emitStreamProgress);

              if (!streamRes || !streamRes.ok) {
                throw new Error((streamRes && streamRes.error) || "STREAM_DOWNLOAD_FAILED");
              }

              const fin = await streamWriter.finalize(streamPartName);
              finalizedName = fin.opfsFileName;
              const finalExt = sanitizeExt(streamRes.ext) || sanitizeExt(item.initialExt) || "mp4";
              const entryName = zipWriter.allocateFlatName(
                item.seqNum,
                itemPad,
                item.baseName,
                "",
                finalExt
              );
              await zipWriter.beginEntry(entryName);
              entryStarted = true;
              if (fin.opfsFileName) {
                await streamOpfsFileToZipWriter(fin.opfsFileName, zipWriter, zipJob);
              } else if (Array.isArray(fin.fallbackChunks)) {
                for (const ch of fin.fallbackChunks) {
                  await zipWriter.appendEntryData(ch);
                }
              }
              await zipWriter.endEntry();
              entryStarted = false;
              outcome.archiveNames.push(entryName);
            } finally {
              zipJob.activeStreamProgress = null;
              if (streamWriter) {
                try {
                  await streamWriter.abortCleanup();
                } catch (_) {
                  // Ignore
                }
              }
              if (finalizedName && finalizedName !== streamPartName) {
                await deleteOpfsFileQuietly(finalizedName);
              }
              await deleteOpfsFileQuietly(streamPartName);
            }
          } else if (typeof item.url === "string" && item.url.startsWith("offscreen-blob://")) {
            // Pipeline 2a: offscreen-blob://
            const tokenId = item.url.slice("offscreen-blob://".length);
            const blobRes = await callOffscreenRpc("WORKER_RPC_READ_BLOB", { tokenId }, zipJob);
            if (!blobRes || !blobRes.ok) {
              throw new Error((blobRes && blobRes.error) || "BLOB_READ_FAILED");
            }
            const bytes = toUint8Array(blobRes.buffer);
            const finalExt = resolveFinalExt(item, blobRes.mime, null, null);
            const resolvedExt =
              item.needsMimeExt && blobRes.ext
                ? sanitizeExt(blobRes.ext) || finalExt
                : finalExt;
            const entryName = zipWriter.allocateFlatName(
              item.seqNum,
              itemPad,
              item.baseName,
              "",
              resolvedExt
            );
            await zipWriter.beginEntry(entryName);
            entryStarted = true;
            await zipWriter.appendEntryData(bytes);
            await zipWriter.endEntry();
            entryStarted = false;
            outcome.archiveNames.push(entryName);
          } else if (typeof item.url === "string" && item.url.startsWith("data:")) {
            // Pipeline 2b: inline data: URL
            const { bytes, mime } = decodeDataUrl(item.url);
            const finalExt = resolveFinalExt(item, mime, null, null);
            const entryName = zipWriter.allocateFlatName(
              item.seqNum,
              itemPad,
              item.baseName,
              "",
              finalExt
            );
            await zipWriter.beginEntry(entryName);
            entryStarted = true;
            await zipWriter.appendEntryData(bytes);
            await zipWriter.endEntry();
            entryStarted = false;
            outcome.archiveNames.push(entryName);
          } else {
            // Pipeline 1: HTTP(S) (with prefetch) + Page Fallback
            const prefEntry = zipJob.prefetchMap.get(idx);
            const pref = prefEntry ? await prefEntry.promise : await prefetchHttpZipItem(item, zipJob);
            zipJob.prefetchMap.delete(idx);

            if (pref && pref.ok) {
              const entryName = zipWriter.allocateFlatName(
                item.seqNum,
                itemPad,
                item.baseName,
                "",
                pref.finalExt
              );
              try {
                await zipWriter.beginEntry(entryName);
                entryStarted = true;
                for (let c = 0; c < pref.bufferedChunks.length; c += 1) {
                  throwIfAborted(zipJob);
                  await zipWriter.appendEntryData(pref.bufferedChunks[c]);
                }
                if (pref.reader) {
                  while (true) {
                    throwIfAborted(zipJob);
                    const { value, done } = await pref.reader.read();
                    if (done) break;
                    if (value && value.byteLength > 0) {
                      await zipWriter.appendEntryData(toUint8Array(value));
                    }
                  }
                }
                await zipWriter.endEntry();
                entryStarted = false;
                outcome.archiveNames.push(entryName);
              } finally {
                if (pref.reader) {
                  try {
                    await pref.reader.cancel();
                  } catch (_) {
                    // Ignore
                  }
                }
                if (pref.controller && zipJob.controllers) {
                  zipJob.controllers.delete(pref.controller);
                }
              }
            } else {
              throwIfAborted(zipJob);
              if (pref && pref.isAbort) {
                throw new Error("STREAM_ABORTED");
              }
              if (item.tabId != null) {
                const fbRes = await callOffscreenRpc(
                  "WORKER_RPC_FALLBACK",
                  {
                    jobId: zipJob.jobId,
                    itemId: item.id,
                    seqNum: item.seqNum,
                    tabId: item.tabId,
                    frameId: item.frameId,
                    url: item.url,
                    localId: item.localId,
                    mime: item.mime,
                    ext: item.initialExt,
                    kind: item.kind
                  },
                  zipJob
                );
                if (!fbRes || !fbRes.ok) {
                  throw new Error((fbRes && fbRes.error) || (pref && pref.error) || "HTTP_AND_FALLBACK_FAILED");
                }
                const bytes = toUint8Array(fbRes.buffer);
                const fbExt =
                  (item.needsMimeExt && (sanitizeExt(fbRes.ext) || mimeToExt(fbRes.mime))) ||
                  resolveFinalExt(item, fbRes.mime, null, item.url);
                const entryName = zipWriter.allocateFlatName(
                  item.seqNum,
                  itemPad,
                  item.baseName,
                  "",
                  fbExt
                );
                await zipWriter.beginEntry(entryName);
                entryStarted = true;
                await zipWriter.appendEntryData(bytes);
                await zipWriter.endEntry();
                entryStarted = false;
                outcome.archiveNames.push(entryName);
                outcome.fallbackRecovered = true;
                zipJob.recoveredItems += 1;
              } else {
                throw new Error((pref && pref.error) || "HTTP_FETCH_FAILED");
              }
            }
          }

          zipJob.completedItems += 1;
        } catch (itemErr) {
          if (entryStarted) {
            try {
              await zipWriter.abortEntry();
            } catch (_) {
              // Ignore rollback errors
            }
          }
          outcome.status = "error";
          outcome.error = errMsg(itemErr);
          outcome.archiveNames = [];
          zipJob.failedItems += 1;
        }

        zipJob.itemOutcomes.push(outcome);
        idx += 1;
        emitZipProgress(true);
      }

      if (zipJob.aborted || zipJob.completedItems === 0) {
        await zipWriter.abortCleanup();
        postOut({
          type: "WORKER_ZIP_DONE",
          jobId: zipJob.jobId,
          ok: false,
          aborted: Boolean(zipJob.aborted),
          opfsFileName: null,
          fallbackChunks: null,
          byteLength: 0,
          entryCount: 0,
          completedItems: zipJob.completedItems,
          failedItems: zipJob.failedItems,
          recoveredItems: zipJob.recoveredItems,
          splitTracksCount: zipJob.splitTracksCount,
          itemOutcomes: zipJob.itemOutcomes,
          error: zipJob.aborted ? "ZIP_ABORTED" : "NO_ITEMS_SUCCEEDED"
        });
        return;
      }

      const fin = await zipWriter.finalize();
      postOut({
        type: "WORKER_ZIP_DONE",
        jobId: zipJob.jobId,
        ok: true,
        aborted: false,
        opfsFileName: fin.opfsFileName,
        fallbackChunks: fin.fallbackChunks,
        byteLength: fin.byteLength,
        entryCount: fin.entryCount,
        completedItems: zipJob.completedItems,
        failedItems: zipJob.failedItems,
        recoveredItems: zipJob.recoveredItems,
        splitTracksCount: zipJob.splitTracksCount,
        itemOutcomes: zipJob.itemOutcomes,
        error: null
      });
    } catch (err) {
      if (zipWriter) {
        try {
          await zipWriter.abortCleanup();
        } catch (_) {
          // Ignore
        }
      }
      postOut({
        type: "WORKER_ZIP_DONE",
        jobId: zipJob.jobId,
        ok: false,
        aborted: Boolean(zipJob.aborted),
        opfsFileName: null,
        fallbackChunks: null,
        byteLength: 0,
        entryCount: 0,
        completedItems: zipJob.completedItems,
        failedItems: zipJob.failedItems,
        recoveredItems: zipJob.recoveredItems,
        splitTracksCount: zipJob.splitTracksCount,
        itemOutcomes: zipJob.itemOutcomes,
        error: zipJob.aborted ? "ZIP_ABORTED" : errMsg(err)
      });
    } finally {
      for (const ctrl of zipJob.controllers) {
        try {
          ctrl.abort();
        } catch (_) {
          // Ignore
        }
      }
      zipJob.controllers.clear();
      activeZipJobs.delete(zipJob.jobId);
    }
  }

  function handleStartZip(msg) {
    const reqId = msg.reqId;
    const jobId = msg.jobId;
    if (!jobId) {
      return { type: "WORKER_RESULT", reqId, ok: false, error: "MISSING_JOB_ID" };
    }
    if (activeZipJobs.has(jobId)) {
      return { type: "WORKER_RESULT", reqId, ok: false, error: "ZIP_JOB_ALREADY_EXISTS" };
    }

    const zipJob = {
      jobId,
      padWidth: Number(msg.padWidth) || 3,
      expectedTotal: Number(msg.expectedTotal) || 0,
      items: [],
      allInputReceived: false,
      aborted: false,
      controllers: new Set(),
      prefetchMap: new Map(),
      waiterResolve: null,
      completedItems: 0,
      failedItems: 0,
      recoveredItems: 0,
      splitTracksCount: 0,
      activeStreamProgress: null,
      itemOutcomes: [],
      zipWriter: null,
      notify() {
        if (this.waiterResolve) {
          const r = this.waiterResolve;
          this.waiterResolve = null;
          r();
        }
      }
    };

    activeZipJobs.set(jobId, zipJob);
    runZipJob(zipJob);
    return { type: "WORKER_RESULT", reqId, ok: true, jobId };
  }

  function handleAppendZipItems(msg) {
    const reqId = msg.reqId;
    const zipJob = msg.jobId ? activeZipJobs.get(msg.jobId) : null;
    if (!zipJob) {
      return { type: "WORKER_RESULT", reqId, ok: false, error: "ZIP_JOB_NOT_FOUND" };
    }
    if (msg.padWidth != null) {
      zipJob.padWidth = Number(msg.padWidth) || zipJob.padWidth;
    }
    if (Array.isArray(msg.items) && msg.items.length > 0) {
      for (let i = 0; i < msg.items.length; i += 1) {
        zipJob.items.push(msg.items[i]);
      }
    }
    if (msg.isFinalChunk) {
      zipJob.allInputReceived = true;
    }
    zipJob.notify();
    return { type: "WORKER_RESULT", reqId, ok: true, jobId: zipJob.jobId };
  }

  function handleSealZip(msg) {
    const reqId = msg.reqId;
    const zipJob = msg.jobId ? activeZipJobs.get(msg.jobId) : null;
    if (!zipJob) {
      return { type: "WORKER_RESULT", reqId, ok: false, error: "ZIP_JOB_NOT_FOUND" };
    }
    zipJob.allInputReceived = true;
    zipJob.notify();
    return { type: "WORKER_RESULT", reqId, ok: true, jobId: zipJob.jobId };
  }

  function handleAbortZip(msg) {
    const reqId = msg.reqId;
    const zipJob = msg.jobId ? activeZipJobs.get(msg.jobId) : null;
    if (zipJob) {
      zipJob.aborted = true;
      for (const ctrl of zipJob.controllers) {
        try {
          ctrl.abort();
        } catch (_) {
          // Ignore
        }
      }
      rejectPendingRpcsForJob(zipJob);
      zipJob.notify();
    }
    return { type: "WORKER_RESULT", reqId, ok: true, jobId: msg.jobId, aborted: true };
  }

  function handleGetZipStatus(msg) {
    const reqId = msg.reqId;
    const active = Boolean(msg.jobId && activeZipJobs.has(msg.jobId));
    return { type: "WORKER_RESULT", reqId, ok: true, active };
  }

  function handleMessage(event) {
    const msg = event && event.data ? event.data : event;
    if (!msg || typeof msg !== "object") return;
    const action = typeof msg.type === "string" ? msg.type : typeof msg.action === "string" ? msg.action : "";

    if (action === "WORKER_RPC_RESPONSE") {
      handleRpcResponse(msg);
    } else if (action === "WORKER_START_ZIP") {
      postOut(handleStartZip(msg));
    } else if (action === "WORKER_APPEND_ZIP_ITEMS") {
      postOut(handleAppendZipItems(msg));
    } else if (action === "WORKER_SEAL_ZIP") {
      postOut(handleSealZip(msg));
    } else if (action === "WORKER_ABORT_ZIP") {
      postOut(handleAbortZip(msg));
    } else if (action === "WORKER_GET_ZIP_STATUS") {
      postOut(handleGetZipStatus(msg));
    } else if (action === "WORKER_INSPECT_MANIFEST") {
      handleInspectManifest(msg).then(postOut, (err) => {
        postOut({ type: "WORKER_RESULT", reqId: msg.reqId, ok: false, error: errMsg(err) });
      });
    } else if (action === "WORKER_DOWNLOAD_STREAM") {
      handleDownloadStream(msg).then(postOut, (err) => {
        postOut({ type: "WORKER_RESULT", reqId: msg.reqId, ok: false, error: errMsg(err) });
      });
    } else if (action === "WORKER_ABORT_STREAM") {
      const ack = handleAbortStream(msg);
      if (ack) postOut(ack);
    } else if (action === "WORKER_MUX_MSE") {
      handleMuxMse(msg).then(postOut, (err) => {
        postOut({ type: "WORKER_RESULT", reqId: msg.reqId, ok: false, error: errMsg(err) });
      });
    } else if (msg.reqId) {
      postOut({ type: "WORKER_RESULT", reqId: msg.reqId, ok: false, error: "UNKNOWN_WORKER_ACTION" });
    }
  }

  if (typeof self !== "undefined") {
    self.onmessage = handleMessage;
  }
})();
