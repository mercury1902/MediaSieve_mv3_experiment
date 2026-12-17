// Media Sieve v2.0.0 — Background Download Engine
"use strict";

const STORAGE_KEY = "ms_download_queue";
const WATCHDOG_ALARM_NAME = "ms_queue_watchdog";
const TRANSIENT_PREFIX = "transient://";
const OFFSCREEN_PREFIX = "offscreen-blob://";
const OFFSCREEN_URL = "offscreen.html";
const OFFSCREEN_CHUNK_THRESHOLD_BYTES = 8 * 1024 * 1024;
const OFFSCREEN_CHUNK_SLICE_SIZE = 4 * 1024 * 1024;
const MAX_TRANSIENT = 128;
const MAX_TRANSIENT_BYTES = 48 * 1024 * 1024;
const TRANSIENT_TTL_MS = 300_000;
const DISPATCH_SPACING_MS = 120;
const MAX_CONCURRENT_FALLBACKS = 3;
const DNR_RULE_ID_MIN = 400000;
const DNR_RULE_ID_MAX = 499999;
const SNIFF_STORAGE_KEY = "ms_sniffed_media";
const MSE_TABS_STORAGE_KEY = "ms_mse_enabled_tabs";
const MSE_CONFIG_STORAGE_KEY = "ms_mse_config";
const MSE_SCRIPT_ID_PREFIX = "ms_mse_";
const MAX_SNIFF_ITEMS_PER_TAB = 120;
const MAX_SNIFF_TABS = 12;
const MAX_MSE_ENABLED_TABS = 24;
const MAX_MSE_ENABLED_HOSTS = 24;

const ALLOWED_EXTS = new Set([
  "jpg",
  "jpeg",
  "png",
  "gif",
  "webp",
  "avif",
  "svg",
  "ico",
  "bmp",
  "mp4",
  "webm",
  "m3u8",
  "mpd",
  "mov",
  "m4v",
  "mp3",
  "wav",
  "ogg",
  "m4a",
  "flac",
  "aac",
  "opus"
]);

const MIME_TO_EXT = Object.freeze({
  "image/jpeg": "jpg",
  "image/jpg": "jpg",
  "image/pjpeg": "jpg",
  "image/png": "png",
  "image/gif": "gif",
  "image/webp": "webp",
  "image/avif": "avif",
  "image/svg+xml": "svg",
  "image/x-icon": "ico",
  "image/vnd.microsoft.icon": "ico",
  "image/bmp": "bmp",
  "image/x-ms-bmp": "bmp",
  "video/mp4": "mp4",
  "video/webm": "webm",
  "video/quicktime": "mov",
  "video/x-m4v": "m4v",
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
  "video/ogg": "ogg",
  "application/ogg": "ogg",
  "audio/mp4": "m4a",
  "audio/x-m4a": "m4a",
  "audio/flac": "flac",
  "audio/x-flac": "flac",
  "audio/aac": "aac",
  "audio/x-aac": "aac",
  "audio/opus": "opus",
  "audio/webm": "webm"
});

const KIND_FALLBACK_EXT = Object.freeze({
  image: "png",
  video: "mp4",
  audio: "mp3"
});

const IMAGE_EXTS = new Set(["jpg", "jpeg", "png", "gif", "webp", "avif", "svg", "ico", "bmp"]);
const VIDEO_EXTS = new Set(["mp4", "webm", "m3u8", "mpd", "mov", "m4v"]);
const AUDIO_EXTS = new Set(["mp3", "wav", "ogg", "m4a", "flac", "aac", "opus"]);
const SEGMENT_EXTS = new Set(["ts", "m4s", "m4f", "cmfv", "cmfa"]);
const SEGMENT_MIMES = new Set(["video/mp2t", "video/iso.segment", "audio/iso.segment"]);

const WINDOWS_RESERVED_RE = /^(?:con|prn|aux|nul|com[1-9]|lpt[1-9])(?:\..*)?$/i;

let opQueue = Promise.resolve();
const transientPayloads = new Map();
let currentTransientBytes = 0;
const offscreenResources = new Map();
let creatingOffscreenPromise = null;
let nextDnrRuleId = DNR_RULE_ID_MIN;
const activeDnrRuleIds = new Set();
let sniffQueue = Promise.resolve();
const sniffTabs = new Map();
let sniffHydrated = false;
let sniffDirty = false;
let sniffPendingOps = 0;
const activeDownloadsById = new Map();
const inMemoryFallbackKeys = new Set();
const inMemoryStreamKeys = new Set();
const pendingFallbackTasks = [];
let activeFallbackCount = 0;
const latestProgressByJob = new Map();
const pendingProgressJobIds = new Set();
const latestZipProgressByJob = new Map();
const pendingZipProgressJobIds = new Set();
let mseTabsQueue = Promise.resolve();
const mseEnabledTabs = new Set();
const mseEnabledHosts = new Map();
let mseCodecMode = "all";
let mseTabsHydrated = false;
let mseEventQueue = Promise.resolve();
const activeMseCaptures = new Map();
let isPumping = false;
let pumpPendingRestart = false;
let pumpPendingDelayFirst = false;

function errMsg(err) {
  if (!err) return "Unknown error";
  return typeof err.message === "string" && err.message ? err.message : String(err);
}

function enqueueOp(fn) {
  const run = opQueue.then(() => fn());
  opQueue = run.catch(() => {});
  return run;
}

function callChrome(fn, ...args) {
  return new Promise((resolve, reject) => {
    let settled = false;
    const onDone = (result) => {
      const lastErr = chrome.runtime && chrome.runtime.lastError;
      if (settled) return;
      settled = true;
      if (lastErr) {
        reject(new Error(lastErr.message || String(lastErr)));
      } else {
        resolve(result);
      }
    };
    try {
      const maybePromise = fn(...args, onDone);
      if (maybePromise && typeof maybePromise.then === "function") {
        maybePromise.then(
          (result) => {
            if (!settled) {
              settled = true;
              resolve(result);
            }
          },
          (err) => {
            if (!settled) {
              settled = true;
              reject(err);
            }
          }
        );
      }
    } catch (err) {
      if (!settled) {
        settled = true;
        reject(err);
      }
    }
  });
}

function storageGet(key) {
  return callChrome(chrome.storage.local.get.bind(chrome.storage.local), key);
}

function storageSet(payload) {
  return callChrome(chrome.storage.local.set.bind(chrome.storage.local), payload);
}

async function readQueueFromStorage() {
  const data = await storageGet(STORAGE_KEY);
  const q = data && data[STORAGE_KEY];
  return q && typeof q === "object" ? q : null;
}

function writeQueueToStorage(queue) {
  return storageSet({ [STORAGE_KEY]: queue });
}

function ensureWatchdogAlarm() {
  if (!chrome.alarms || typeof chrome.alarms.create !== "function") {
    return;
  }
  try {
    const maybePromise = chrome.alarms.create(WATCHDOG_ALARM_NAME, { periodInMinutes: 1 });
    if (maybePromise && typeof maybePromise.catch === "function") {
      maybePromise.catch(() => {});
    }
  } catch (_) {
    // Ignore mock alarm errors
  }
}

function clearWatchdogAlarm() {
  if (!chrome.alarms || typeof chrome.alarms.clear !== "function") {
    return Promise.resolve(false);
  }
  return new Promise((resolve) => {
    let settled = false;
    const finish = (cleared) => {
      void (chrome.runtime && chrome.runtime.lastError);
      if (settled) return;
      settled = true;
      resolve(Boolean(cleared));
    };
    try {
      const maybePromise = chrome.alarms.clear(WATCHDOG_ALARM_NAME, finish);
      if (maybePromise && typeof maybePromise.then === "function") {
        maybePromise.then(finish, () => finish(false));
      } else if (chrome.alarms.clear.length <= 1) {
        queueMicrotask(() => finish(true));
      }
    } catch (_) {
      finish(false);
    }
  });
}

function truncateSafeUtf16(str, maxLen) {
  if (typeof maxLen !== "number" || maxLen <= 0) return "";
  if (str.length <= maxLen) return str;
  let cut = str.slice(0, maxLen);
  const lastCode = cut.charCodeAt(cut.length - 1);
  if (lastCode >= 0xd800 && lastCode <= 0xdbff) {
    cut = cut.slice(0, -1);
  }
  return cut;
}

function sanitizeSegment(raw, maxLen, fallback) {
  const safeFallback = typeof fallback === "string" && fallback ? fallback : "media_item";
  const input = raw == null ? "" : String(raw);
  let cleaned = input
    .replace(/[\x00-\x1f\x7f]/g, "")
    .replace(/[<>:"/\\|?*]/g, "_")
    .replace(/\s+/g, " ")
    .trim()
    .replace(/^[.\s]+|[.\s]+$/g, "");

  if (!cleaned) {
    return safeFallback;
  }

  cleaned = truncateSafeUtf16(cleaned, maxLen).replace(/[.\s]+$/g, "");
  if (!cleaned) {
    return safeFallback;
  }

  if (WINDOWS_RESERVED_RE.test(cleaned)) {
    cleaned = "_" + cleaned;
    if (typeof maxLen === "number" && maxLen > 1 && cleaned.length > maxLen) {
      cleaned = truncateSafeUtf16(cleaned, maxLen).replace(/[.\s]+$/g, "");
    }
  }

  return cleaned || safeFallback;
}

function extractNameFromUrl(rawUrl) {
  if (typeof rawUrl !== "string" || !rawUrl) return "";
  if (
    rawUrl.startsWith("data:") ||
    rawUrl.startsWith(TRANSIENT_PREFIX) ||
    rawUrl.startsWith("svg-inline://")
  ) {
    return "";
  }
  try {
    const parsed = new URL(rawUrl);
    const segments = parsed.pathname.split("/").filter(Boolean);
    if (segments.length === 0) return "";
    let last = segments[segments.length - 1];
    try {
      last = decodeURIComponent(last);
    } catch (_) {
      // Keep raw segment if percent-encoding is malformed
    }
    return stripKnownTrailingExt(last);
  } catch (_) {
    return "";
  }
}

function normalizeExt(rawExt) {
  if (typeof rawExt !== "string") return "";
  const cleaned = rawExt.trim().replace(/^\.+/, "").toLowerCase();
  return ALLOWED_EXTS.has(cleaned) ? cleaned : "";
}

function extFromMime(rawMime) {
  if (typeof rawMime !== "string" || !rawMime) return "";
  const baseMime = rawMime.split(";")[0].trim().toLowerCase();
  return MIME_TO_EXT[baseMime] || "";
}

function extFromDataUrl(rawUrl) {
  if (typeof rawUrl !== "string" || !rawUrl.startsWith("data:")) return "";
  const commaIdx = rawUrl.indexOf(",");
  const header = commaIdx === -1 ? rawUrl.slice(5) : rawUrl.slice(5, commaIdx);
  const mimePart = header.split(";")[0].trim().toLowerCase();
  return MIME_TO_EXT[mimePart] || "";
}

function extFromUrlPathname(rawUrl) {
  if (
    typeof rawUrl !== "string" ||
    !rawUrl ||
    rawUrl.startsWith("data:") ||
    rawUrl.startsWith(TRANSIENT_PREFIX) ||
    rawUrl.startsWith("svg-inline://")
  ) {
    return "";
  }
  try {
    const parsed = new URL(rawUrl);
    const segments = parsed.pathname.split("/").filter(Boolean);
    if (segments.length === 0) return "";
    const last = segments[segments.length - 1];
    const match = last.match(/\.([a-zA-Z0-9]{1,8})$/);
    if (!match) return "";
    const candidate = match[1].toLowerCase();
    return ALLOWED_EXTS.has(candidate) ? candidate : "";
  } catch (_) {
    return "";
  }
}

function resolveExtensionFromHints(ext, mime, url) {
  return (
    normalizeExt(ext) ||
    extFromMime(mime) ||
    extFromDataUrl(url) ||
    extFromUrlPathname(url) ||
    ""
  );
}

function stripKnownTrailingExt(rawName) {
  if (typeof rawName !== "string") return "";
  const trimmed = rawName.trim();
  const match = trimmed.match(/\.([a-zA-Z0-9]{1,8})$/);
  if (match && ALLOWED_EXTS.has(match[1].toLowerCase())) {
    return trimmed.slice(0, -match[0].length);
  }
  return trimmed;
}

function formatSeqPrefix(seqNum, padWidth) {
  return String(seqNum).padStart(padWidth, "0") + "_";
}

function buildTargetFilename(folder, seqNum, padWidth, baseName, ext) {
  return folder + "/" + formatSeqPrefix(seqNum, padWidth) + baseName + "." + ext;
}

function replaceTrailingExt(filename, newExt) {
  if (typeof filename !== "string" || !filename) return filename;
  return filename.replace(/\.[^./\\]+$/, "." + newExt);
}

function addSuffixBeforeExt(filename, suffix) {
  if (typeof filename !== "string" || !filename) return filename;
  const match = filename.match(/(\.[^./\\]+)$/);
  if (match) {
    return filename.slice(0, -match[1].length) + suffix + match[1];
  }
  return filename + suffix;
}

function computeFolderName(pageTitle, pageHostname) {
  const titleStr = typeof pageTitle === "string" ? pageTitle.trim() : "";
  const hostStr = typeof pageHostname === "string" ? pageHostname.trim() : "";
  return sanitizeSegment(titleStr || hostStr, 60, "media_sieve");
}

function normalizeHttpUrl(raw) {
  if (typeof raw !== "string") return "";
  const trimmed = raw.trim();
  if (!/^https?:\/\//i.test(trimmed)) return "";
  try {
    const parsed = new URL(trimmed);
    return parsed.protocol === "http:" || parsed.protocol === "https:" ? parsed.href : "";
  } catch (_) {
    return "";
  }
}

function extractHttpOrigin(rawPageUrl, rawPageOrigin) {
  const candidate = normalizeHttpUrl(rawPageOrigin) || normalizeHttpUrl(rawPageUrl);
  if (!candidate) return "";
  try {
    const parsed = new URL(candidate);
    return parsed.origin && parsed.origin !== "null" ? parsed.origin : "";
  } catch (_) {
    return "";
  }
}

function hasDnrSupport() {
  return (
    typeof chrome !== "undefined" &&
    chrome.declarativeNetRequest &&
    typeof chrome.declarativeNetRequest.updateSessionRules === "function"
  );
}

function allocateRuleIdNumber() {
  for (let i = 0; i <= DNR_RULE_ID_MAX - DNR_RULE_ID_MIN; i += 1) {
    const candidate = nextDnrRuleId;
    nextDnrRuleId = candidate >= DNR_RULE_ID_MAX ? DNR_RULE_ID_MIN : candidate + 1;
    if (!activeDnrRuleIds.has(candidate)) {
      activeDnrRuleIds.add(candidate);
      return candidate;
    }
  }
  const fallback = DNR_RULE_ID_MIN;
  activeDnrRuleIds.add(fallback);
  return fallback;
}

async function allocateDnrSessionRule(targetUrl, pageUrl, pageOrigin) {
  if (!hasDnrSupport()) return null;
  const validTarget = normalizeHttpUrl(targetUrl);
  const validReferer = normalizeHttpUrl(pageUrl);
  if (!validTarget || !validReferer) return null;

  let asciiUrl;
  try {
    asciiUrl = new URL(validTarget).href;
  } catch (_) {
    return null;
  }
  const safeAsciiUrl = asciiUrl.replace(/[|^]/g, "*");
  const urlFilter = "|" + safeAsciiUrl + "|";
  const requestHeaders = [{ header: "Referer", operation: "set", value: validReferer }];
  const validOrigin = extractHttpOrigin(validReferer, pageOrigin);
  if (validOrigin) {
    requestHeaders.push({ header: "Origin", operation: "set", value: validOrigin });
  }

  const ruleId = allocateRuleIdNumber();
  const condition = {
    urlFilter,
    resourceTypes: ["other", "xmlhttprequest", "media", "image"]
  };
  if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.id) {
    condition.initiatorDomains = [chrome.runtime.id];
  }

  const rule = {
    id: ruleId,
    priority: 1,
    action: {
      type: "modifyHeaders",
      requestHeaders
    },
    condition
  };

  try {
    await callChrome(
      chrome.declarativeNetRequest.updateSessionRules.bind(chrome.declarativeNetRequest),
      { removeRuleIds: [ruleId], addRules: [rule] }
    );
    return ruleId;
  } catch (_) {
    activeDnrRuleIds.delete(ruleId);
    return null;
  }
}

async function removeDnrSessionRules(ruleIds) {
  if (!hasDnrSupport() || !Array.isArray(ruleIds)) return;
  const ids = [];
  for (let i = 0; i < ruleIds.length; i += 1) {
    const id = ruleIds[i];
    if (typeof id === "number" && Number.isInteger(id) && id >= DNR_RULE_ID_MIN && id <= DNR_RULE_ID_MAX) {
      ids.push(id);
      activeDnrRuleIds.delete(id);
    }
  }
  if (ids.length === 0) return;
  try {
    await callChrome(
      chrome.declarativeNetRequest.updateSessionRules.bind(chrome.declarativeNetRequest),
      { removeRuleIds: ids }
    );
  } catch (_) {
    // Ignore DNR cleanup errors
  }
}

async function sweepOrphanDnrRules(retainedRuleIds) {
  if (
    !hasDnrSupport() ||
    typeof chrome.declarativeNetRequest.getSessionRules !== "function"
  ) {
    return;
  }
  try {
    const rules = await callChrome(
      chrome.declarativeNetRequest.getSessionRules.bind(chrome.declarativeNetRequest)
    );
    if (!Array.isArray(rules) || rules.length === 0) return;
    const orphanIds = [];
    let maxRetained = DNR_RULE_ID_MIN - 1;
    for (let i = 0; i < rules.length; i += 1) {
      const rule = rules[i];
      if (!rule || typeof rule.id !== "number") continue;
      if (rule.id >= DNR_RULE_ID_MIN && rule.id <= DNR_RULE_ID_MAX) {
        if (retainedRuleIds && retainedRuleIds.has(rule.id)) {
          activeDnrRuleIds.add(rule.id);
          if (rule.id > maxRetained) maxRetained = rule.id;
        } else {
          orphanIds.push(rule.id);
        }
      }
    }
    if (maxRetained >= nextDnrRuleId) {
      nextDnrRuleId = maxRetained >= DNR_RULE_ID_MAX ? DNR_RULE_ID_MIN : maxRetained + 1;
    }
    if (orphanIds.length > 0) {
      await removeDnrSessionRules(orphanIds);
    }
  } catch (_) {
    // Ignore DNR sweep errors
  }
}

function hasOffscreenSupport() {
  return (
    typeof chrome !== "undefined" &&
    chrome.offscreen &&
    typeof chrome.offscreen.createDocument === "function"
  );
}

async function hasActiveOffscreenDocument() {
  if (
    typeof chrome !== "undefined" &&
    chrome.runtime &&
    typeof chrome.runtime.getContexts === "function"
  ) {
    try {
      const offscreenUrl =
        typeof chrome.runtime.getURL === "function"
          ? chrome.runtime.getURL(OFFSCREEN_URL)
          : OFFSCREEN_URL;
      const contexts = await callChrome(
        chrome.runtime.getContexts.bind(chrome.runtime),
        {
          contextTypes: ["OFFSCREEN_DOCUMENT"],
          documentUrls: [offscreenUrl]
        }
      );
      if (Array.isArray(contexts) && contexts.length > 0) {
        return true;
      }
    } catch (_) {
      // Fallback to chrome.offscreen.hasDocument
    }
  }

  if (
    typeof chrome !== "undefined" &&
    chrome.offscreen &&
    typeof chrome.offscreen.hasDocument === "function"
  ) {
    try {
      const exists = await callChrome(chrome.offscreen.hasDocument.bind(chrome.offscreen));
      if (exists) return true;
    } catch (_) {
      // Proceed to createDocument
    }
  }

  return false;
}

async function ensureOffscreenDocument() {
  if (!hasOffscreenSupport()) {
    return false;
  }
  if (await hasActiveOffscreenDocument()) {
    return true;
  }
  if (creatingOffscreenPromise) {
    return creatingOffscreenPromise;
  }

  creatingOffscreenPromise = (async () => {
    try {
      if (await hasActiveOffscreenDocument()) {
        return true;
      }
      await callChrome(chrome.offscreen.createDocument.bind(chrome.offscreen), {
        url: OFFSCREEN_URL,
        reasons: ["BLOBS", "WORKERS"],
        justification: "Create Blob ObjectURLs and run HLS/DASH mux worker"
      });
      return true;
    } catch (err) {
      if (/single offscreen|already exists/i.test(errMsg(err))) {
        return true;
      }
      return false;
    } finally {
      creatingOffscreenPromise = null;
    }
  })();

  return creatingOffscreenPromise;
}

async function sendToOffscreen(actionPayload) {
  if (
    typeof chrome === "undefined" ||
    !chrome.runtime ||
    typeof chrome.runtime.sendMessage !== "function"
  ) {
    return { ok: false, error: "Offscreen messaging unavailable" };
  }
  try {
    const res = await callChrome(
      chrome.runtime.sendMessage.bind(chrome.runtime),
      Object.assign({ target: "offscreen" }, actionPayload)
    );
    return res && typeof res === "object" ? res : { ok: false, error: "Empty offscreen response" };
  } catch (err) {
    return { ok: false, error: errMsg(err) };
  }
}

async function revokeOffscreenEntry(tokenId, objectUrl, opfsFileName) {
  const entry = tokenId ? offscreenResources.get(tokenId) : null;
  if (tokenId) {
    offscreenResources.delete(tokenId);
  }
  const targetUrl = (entry && entry.objectUrl) || objectUrl || null;
  const targetOpfs = (entry && entry.opfsFileName) || opfsFileName || null;
  if (!tokenId && !targetUrl && !targetOpfs) return;
  if (await hasActiveOffscreenDocument()) {
    await sendToOffscreen({
      type: "OFFSCREEN_REVOKE_OBJECT_URL",
      tokenId: tokenId || undefined,
      objectUrl: targetUrl || undefined,
      opfsFileName: targetOpfs || undefined
    });
  }
}

async function sweepOrphanOpfsFiles(keepOpfsFiles) {
  if (!(await hasActiveOffscreenDocument())) {
    return;
  }
  await sendToOffscreen({
    type: "OFFSCREEN_SWEEP_ORPHANS",
    keepOpfsFiles: Array.isArray(keepOpfsFiles) ? keepOpfsFiles : []
  });
}

async function allocateStreamDnrRules(streamUrl, variantUrl, audioUrl, pageUrl, pageOrigin) {
  if (!hasDnrSupport()) return [];
  const validReferer = normalizeHttpUrl(pageUrl);
  if (!validReferer) return [];

  const hostPrefixes = new Set();
  const candidates = [streamUrl, variantUrl, audioUrl];
  for (let i = 0; i < candidates.length; i += 1) {
    const valid = normalizeHttpUrl(candidates[i]);
    if (!valid) continue;
    try {
      const parsed = new URL(valid);
      hostPrefixes.add(parsed.protocol + "//" + parsed.host + "/");
    } catch (_) {
      // Ignore malformed candidate URL
    }
  }
  if (hostPrefixes.size === 0) return [];

  const requestHeaders = [{ header: "Referer", operation: "set", value: validReferer }];
  const validOrigin = extractHttpOrigin(validReferer, pageOrigin);
  if (validOrigin) {
    requestHeaders.push({ header: "Origin", operation: "set", value: validOrigin });
  }

  const ruleIds = [];
  const rules = [];
  for (const prefix of hostPrefixes) {
    const ruleId = allocateRuleIdNumber();
    const condition = {
      urlFilter: "|" + prefix.replace(/[|^]/g, "*") + "*",
      resourceTypes: ["other", "xmlhttprequest", "media"]
    };
    if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.id) {
      condition.initiatorDomains = [chrome.runtime.id];
    }
    ruleIds.push(ruleId);
    rules.push({
      id: ruleId,
      priority: 1,
      action: {
        type: "modifyHeaders",
        requestHeaders
      },
      condition
    });
  }

  try {
    await callChrome(
      chrome.declarativeNetRequest.updateSessionRules.bind(chrome.declarativeNetRequest),
      { removeRuleIds: ruleIds, addRules: rules }
    );
    return ruleIds;
  } catch (_) {
    for (let i = 0; i < ruleIds.length; i += 1) {
      activeDnrRuleIds.delete(ruleIds[i]);
    }
    return [];
  }
}

async function allocateZipDnrRules(items, queuePageUrl, queuePageOrigin, existingKeys) {
  if (!hasDnrSupport() || !Array.isArray(items) || items.length === 0) return [];

  const seenKeys = existingKeys instanceof Set ? existingKeys : new Set();
  const ruleIds = [];
  const rules = [];

  for (let i = 0; i < items.length; i += 1) {
    const it = items[i];
    if (!it) continue;
    const validReferer = normalizeHttpUrl(it.pageUrl) || normalizeHttpUrl(queuePageUrl);
    if (!validReferer) continue;
    const validOrigin = extractHttpOrigin(validReferer, it.pageOrigin || queuePageOrigin);

    const candidates = [it.url, it.variantUrl, it.audioUrl];
    for (let j = 0; j < candidates.length; j += 1) {
      const valid = normalizeHttpUrl(candidates[j]);
      if (!valid) continue;
      let prefix;
      try {
        const parsed = new URL(valid);
        prefix = parsed.protocol + "//" + parsed.host + "/";
      } catch (_) {
        continue;
      }
      const dedupKey = prefix + "|" + validReferer + "|" + (validOrigin || "");
      if (seenKeys.has(dedupKey)) continue;
      seenKeys.add(dedupKey);

      const requestHeaders = [{ header: "Referer", operation: "set", value: validReferer }];
      if (validOrigin) {
        requestHeaders.push({ header: "Origin", operation: "set", value: validOrigin });
      }
      const ruleId = allocateRuleIdNumber();
      const condition = {
        urlFilter: "|" + prefix.replace(/[|^]/g, "*") + "*",
        resourceTypes: ["other", "xmlhttprequest", "media", "image"]
      };
      if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.id) {
        condition.initiatorDomains = [chrome.runtime.id];
      }
      ruleIds.push(ruleId);
      rules.push({
        id: ruleId,
        priority: 1,
        action: {
          type: "modifyHeaders",
          requestHeaders
        },
        condition
      });
    }
  }

  if (rules.length === 0) return [];

  try {
    await callChrome(
      chrome.declarativeNetRequest.updateSessionRules.bind(chrome.declarativeNetRequest),
      { removeRuleIds: ruleIds, addRules: rules }
    );
    return ruleIds;
  } catch (_) {
    for (let i = 0; i < ruleIds.length; i += 1) {
      activeDnrRuleIds.delete(ruleIds[i]);
    }
    return [];
  }
}

async function revokeAllOffscreenEntries() {
  const hadAny = offscreenResources.size > 0;
  offscreenResources.clear();
  if (!hadAny && !(await hasActiveOffscreenDocument())) {
    return;
  }
  if (await hasActiveOffscreenDocument()) {
    await sendToOffscreen({
      type: "OFFSCREEN_REVOKE_OBJECT_URL",
      revokeAll: true
    });
  }
}

async function handleStageOffscreenPayload(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const base64 = data && typeof data.base64 === "string" && data.base64 ? data.base64 : null;
  const textUtf8 = data && typeof data.textUtf8 === "string" && data.textUtf8 ? data.textUtf8 : null;
  const dataUrl = data && typeof data.dataUrl === "string" && data.dataUrl ? data.dataUrl : null;
  const mime = data && typeof data.mime === "string" && data.mime ? data.mime : null;
  const ext = data && typeof data.ext === "string" && data.ext ? data.ext : null;

  if (!base64 && !textUtf8 && !dataUrl) {
    return { ok: false, error: "Invalid offscreen payload" };
  }

  const ready = await ensureOffscreenDocument();
  if (!ready) {
    return { ok: false, error: "Offscreen document unavailable" };
  }

  const tokenId =
    data && typeof data.tokenId === "string" && data.tokenId.trim()
      ? data.tokenId.trim()
      : createTokenId();

  let chunkSourceBase64 = null;
  let chunkMime = mime;

  if (base64 && base64.length > OFFSCREEN_CHUNK_THRESHOLD_BYTES) {
    chunkSourceBase64 = base64;
  } else if (dataUrl && dataUrl.length > OFFSCREEN_CHUNK_THRESHOLD_BYTES && dataUrl.startsWith("data:")) {
    const commaIdx = dataUrl.indexOf(",");
    if (commaIdx !== -1) {
      const header = dataUrl.slice(5, commaIdx);
      if (/;base64$/i.test(header) || header.toLowerCase().includes(";base64;")) {
        chunkSourceBase64 = dataUrl.slice(commaIdx + 1);
        if (!chunkMime) {
          const parsedMime = header.split(";")[0].trim().toLowerCase();
          if (parsedMime) chunkMime = parsedMime;
        }
      }
    }
  }

  let res;
  if (chunkSourceBase64) {
    const transferId = "xfer_" + createTokenId();
    for (let offset = 0; offset < chunkSourceBase64.length; offset += OFFSCREEN_CHUNK_SLICE_SIZE) {
      const chunkRes = await sendToOffscreen({
        type: "OFFSCREEN_CHUNK_APPEND",
        transferId,
        base64Chunk: chunkSourceBase64.slice(offset, offset + OFFSCREEN_CHUNK_SLICE_SIZE),
        mime: chunkMime,
        ext
      });
      if (!chunkRes || !chunkRes.ok) {
        return {
          ok: false,
          error: (chunkRes && chunkRes.error) || "Offscreen chunk append failed"
        };
      }
    }
    res = await sendToOffscreen({
      type: "OFFSCREEN_CHUNK_FINALIZE",
      transferId,
      tokenId,
      mime: chunkMime,
      ext
    });
  } else {
    res = await sendToOffscreen({
      type: "OFFSCREEN_CREATE_BLOB_URL",
      tokenId,
      base64: base64 || undefined,
      textUtf8: textUtf8 || undefined,
      dataUrl: dataUrl || undefined,
      mime,
      ext
    });
  }

  if (!res || !res.ok || typeof res.objectUrl !== "string" || !res.objectUrl) {
    return { ok: false, error: (res && res.error) || "Offscreen staging failed" };
  }

  const finalTokenId = typeof res.tokenId === "string" && res.tokenId ? res.tokenId : tokenId;
  if (offscreenResources.has(finalTokenId)) {
    const prev = offscreenResources.get(finalTokenId);
    if (prev && prev.objectUrl && prev.objectUrl !== res.objectUrl) {
      await sendToOffscreen({
        type: "OFFSCREEN_REVOKE_OBJECT_URL",
        objectUrl: prev.objectUrl
      });
    }
  }

  offscreenResources.set(finalTokenId, {
    objectUrl: res.objectUrl,
    mime: res.mime || chunkMime || mime || null,
    ext: res.ext || ext || null,
    byteLength: Number(res.byteLength) || 0
  });

  return {
    ok: true,
    tokenId: finalTokenId,
    transientUrl: OFFSCREEN_PREFIX + finalTokenId,
    objectUrl: res.objectUrl
  };
}

function buildQueueItem(folder, seqNum, padWidth, rawItem, sourceTabId, pageUrl, pageOrigin) {
  const rawUrl = String(rawItem.url);
  const rawDisplay =
    typeof rawItem.displayName === "string" && rawItem.displayName.trim()
      ? stripKnownTrailingExt(rawItem.displayName)
      : extractNameFromUrl(rawUrl);
  const baseName = sanitizeSegment(rawDisplay, 80, "media_item");
  const detectedExt = resolveExtensionFromHints(rawItem.ext, rawItem.mime, rawUrl);
  const needsMimeExt = !detectedExt;
  const initialExt = detectedExt || "bin";
  const filename = buildTargetFilename(folder, seqNum, padWidth, baseName, initialExt);

  let url = rawUrl;
  if (url.startsWith("data:") && url.length > 2048) {
    const staged = stageTransientDataUrl(
      url,
      typeof rawItem.mime === "string" ? rawItem.mime : null,
      detectedExt || (typeof rawItem.ext === "string" ? rawItem.ext : null),
      null
    );
    if (staged && staged.ok && staged.transientUrl) {
      url = staged.transientUrl;
    }
  }

  const itemTabId =
    typeof rawItem.tabId === "number" && Number.isFinite(rawItem.tabId)
      ? rawItem.tabId
      : typeof sourceTabId === "number" && Number.isFinite(sourceTabId)
        ? sourceTabId
        : null;

  const itemPageUrl = normalizeHttpUrl(rawItem.pageUrl) || normalizeHttpUrl(pageUrl);
  const itemPageOrigin = extractHttpOrigin(
    itemPageUrl,
    rawItem.pageOrigin || pageOrigin
  );

  return {
    id: rawItem.id != null ? String(rawItem.id) : "item_" + seqNum,
    seqNum,
    url,
    baseName,
    initialExt,
    needsMimeExt,
    kind: typeof rawItem.kind === "string" ? rawItem.kind : "",
    filename,
    status: "pending",
    downloadId: null,
    error: null,
    tabId: itemTabId,
    frameId:
      typeof rawItem.frameId === "number" && Number.isFinite(rawItem.frameId) ? rawItem.frameId : 0,
    localId: rawItem.localId != null && rawItem.localId !== "" ? String(rawItem.localId) : null,
    mime: typeof rawItem.mime === "string" && rawItem.mime ? rawItem.mime : null,
    pageUrl: itemPageUrl,
    pageOrigin: itemPageOrigin,
    dnrRuleId: null,
    streamDnrRuleIds: [],
    offscreenTokenId: null,
    offscreenObjectUrl: null,
    opfsFileName: null,
    streamType:
      rawItem.streamType === "hls" || rawItem.streamType === "dash" ? rawItem.streamType : null,
    variantUrl:
      typeof rawItem.variantUrl === "string" && rawItem.variantUrl.trim()
        ? rawItem.variantUrl.trim()
        : null,
    audioUrl:
      typeof rawItem.audioUrl === "string" && rawItem.audioUrl.trim()
        ? rawItem.audioUrl.trim()
        : null,
    downloadRawManifest: Boolean(rawItem.downloadRawManifest),
    captureId:
      typeof rawItem.captureId === "string" && rawItem.captureId.trim()
        ? rawItem.captureId.trim()
        : null,
    streamJobId: null,
    streamInFlight: false,
    mseInFlight: false,
    streamProgress: null,
    splitTracks: false,
    isCompanionAudio: false,
    fallbackAttempted: false,
    fallbackInFlight: false,
    fallbackRecovered: false,
    fallbackSwRetried: false,
    prevError: null
  };
}

function isStreamDownloadItem(item) {
  if (!item || item.downloadRawManifest) return false;
  if (item.streamType === "hls" || item.streamType === "dash") return true;
  const ext = typeof item.initialExt === "string" ? item.initialExt.toLowerCase() : "";
  if (ext === "m3u8" || ext === "mpd") return true;
  const urlExt = extractRawUrlExt(item.url);
  return urlExt === "m3u8" || urlExt === "mpd";
}

function createEmptyErrorSummary() {
  return {
    forbidden: 0,
    corsBlocked: 0,
    expired: 0,
    cancelled: 0,
    tooLarge: 0,
    drm: 0,
    other: 0
  };
}

function recountQueue(queue) {
  if (!queue || !Array.isArray(queue.items)) {
    return;
  }
  if (queue.mode === "zip" && queue.zipPhase === "packing") {
    queue.total = queue.zipSealed ? queue.items.length : Math.max(queue.items.length, Number(queue.total) || 0);
    queue.completed = Number(queue.completed) || 0;
    queue.failed = Number(queue.failed) || 0;
    queue.pending = Number(queue.pending) || 0;
    queue.downloading = Number(queue.downloading) || 0;
    if (queue.status === "running" && !queue.zipSealed) {
      queue.downloading = Math.max(1, queue.downloading);
    }
    queue.recovered = Number(queue.recovered) || 0;
    queue.splitTracks = Number(queue.splitTracks) || 0;
    if (!queue.errorSummary || typeof queue.errorSummary !== "object") {
      queue.errorSummary = createEmptyErrorSummary();
    }
    return;
  }
  let completed = 0;
  let failed = 0;
  let pending = 0;
  let downloading = 0;
  let recovered = 0;
  let splitTracks = 0;
  let activeStreamProgress = null;
  const errorSummary = createEmptyErrorSummary();

  for (let i = 0; i < queue.items.length; i += 1) {
    const it = queue.items[i];
    if (!it) continue;
    if (it.splitTracks === true && !it.isCompanionAudio && it.status !== "error") {
      splitTracks += 1;
    }
    if (it.status === "done") {
      completed += 1;
      if (it.fallbackRecovered === true) {
        recovered += 1;
      }
    } else if (it.status === "error") {
      failed += 1;
      const err = typeof it.error === "string" ? it.error : "";
      if (err === "cancelled" || err === "USER_CANCELED") {
        errorSummary.cancelled += 1;
      } else if (err === "transient-expired" || err === "offscreen-expired") {
        errorSummary.expired += 1;
      } else if (err === "FALLBACK_TOO_LARGE") {
        errorSummary.tooLarge += 1;
      } else if (err === "DRM_PROTECTED" || /\bDRM\b/i.test(err)) {
        errorSummary.drm += 1;
      } else if (err === "SERVER_FORBIDDEN_CORS") {
        errorSummary.corsBlocked += 1;
        errorSummary.forbidden += 1;
      } else if (/FORBIDDEN|403|401|UNAUTHORIZED|HOTLINK|REFERER/i.test(err)) {
        errorSummary.forbidden += 1;
      } else {
        errorSummary.other += 1;
      }
    } else if (it.status === "downloading") {
      downloading += 1;
      if (!activeStreamProgress && it.streamProgress && typeof it.streamProgress === "object") {
        activeStreamProgress = {
          percent: Number(it.streamProgress.percent) || 0,
          fetchedSegments: Number(it.streamProgress.fetchedSegments) || 0,
          totalSegments: Number(it.streamProgress.totalSegments) || 0,
          bytesWritten: Number(it.streamProgress.bytesWritten) || 0,
          phase: typeof it.streamProgress.phase === "string" ? it.streamProgress.phase : "downloading"
        };
      }
    } else {
      pending += 1;
    }
  }

  queue.total = queue.items.length;
  queue.completed = completed;
  queue.failed = failed;
  queue.pending = pending;
  queue.downloading =
    queue.mode === "zip" &&
    queue.status === "running" &&
    (queue.zipPhase === "saving" || !queue.zipSealed)
      ? Math.max(1, downloading)
      : downloading;
  queue.recovered = recovered;
  queue.splitTracks = splitTracks;
  queue.errorSummary = errorSummary;
  queue.activeStreamProgress = activeStreamProgress;
}

function summarizeQueue(queue) {
  if (!queue || typeof queue !== "object") {
    return {
      jobId: null,
      mode: null,
      folder: "",
      zipFilename: "",
      zipPhase: null,
      zipBytesWritten: 0,
      status: "idle",
      total: 0,
      completed: 0,
      failed: 0,
      pending: 0,
      downloading: 0,
      recovered: 0,
      splitTracks: 0,
      activeStreamProgress: null,
      errorSummary: createEmptyErrorSummary()
    };
  }
  recountQueue(queue);
  return {
    jobId: queue.jobId || null,
    mode: queue.mode === "zip" ? "zip" : queue.mode || "individual",
    folder: typeof queue.folder === "string" ? queue.folder : "",
    zipFilename: typeof queue.zipFilename === "string" ? queue.zipFilename : "",
    zipPhase: typeof queue.zipPhase === "string" ? queue.zipPhase : null,
    zipBytesWritten: Number(queue.zipBytesWritten) || 0,
    status: typeof queue.status === "string" ? queue.status : "idle",
    total: Number(queue.total) || 0,
    completed: Number(queue.completed) || 0,
    failed: Number(queue.failed) || 0,
    pending: Number(queue.pending) || 0,
    downloading: Number(queue.downloading) || 0,
    recovered: Number(queue.recovered) || 0,
    splitTracks: Number(queue.splitTracks) || 0,
    activeStreamProgress: queue.activeStreamProgress
      ? Object.assign({}, queue.activeStreamProgress)
      : null,
    errorSummary: Object.assign(createEmptyErrorSummary(), queue.errorSummary || {})
  };
}

function createJobId() {
  if (typeof crypto !== "undefined" && typeof crypto.randomUUID === "function") {
    return "job_" + crypto.randomUUID();
  }
  return "job_" + Date.now().toString(36) + "_" + Math.random().toString(36).slice(2, 8);
}

function createTokenId() {
  if (typeof crypto !== "undefined" && typeof crypto.randomUUID === "function") {
    return crypto.randomUUID();
  }
  return "tok_" + Date.now().toString(36) + "_" + Math.random().toString(36).slice(2, 10);
}

function consumeTransientPayload(tokenId) {
  const entry = transientPayloads.get(tokenId);
  if (!entry) return null;
  if (entry.timerId != null) {
    clearTimeout(entry.timerId);
  }
  currentTransientBytes = Math.max(0, currentTransientBytes - (entry.byteLength || 0));
  transientPayloads.delete(tokenId);
  return entry;
}

function clearAllTransientPayloads() {
  for (const entry of transientPayloads.values()) {
    if (entry && entry.timerId != null) {
      clearTimeout(entry.timerId);
    }
  }
  transientPayloads.clear();
  currentTransientBytes = 0;
}

function refreshAllTransientTimers() {
  for (const [tokenId, entry] of transientPayloads.entries()) {
    if (!entry) continue;
    if (entry.timerId != null) {
      clearTimeout(entry.timerId);
    }
    const nextTimerId = setTimeout(() => {
      const expired = transientPayloads.get(tokenId);
      if (expired && expired.timerId === nextTimerId) {
        currentTransientBytes = Math.max(0, currentTransientBytes - (expired.byteLength || 0));
        transientPayloads.delete(tokenId);
      }
    }, TRANSIENT_TTL_MS);
    entry.timerId = nextTimerId;
  }
}

function stageTransientDataUrl(dataUrl, mime, ext, explicitTokenId) {
  if (typeof dataUrl !== "string" || !dataUrl || !dataUrl.startsWith("data:")) {
    return { ok: false, error: "Invalid transient dataUrl" };
  }

  const entryBytes = dataUrl.length;
  if (entryBytes > MAX_TRANSIENT_BYTES) {
    return { ok: false, error: "Transient payload exceeds byte budget" };
  }

  const tokenId =
    typeof explicitTokenId === "string" && explicitTokenId.trim()
      ? explicitTokenId.trim()
      : createTokenId();

  if (transientPayloads.has(tokenId)) {
    const prev = transientPayloads.get(tokenId);
    if (prev) {
      if (prev.timerId != null) {
        clearTimeout(prev.timerId);
      }
      currentTransientBytes = Math.max(0, currentTransientBytes - (prev.byteLength || 0));
    }
    transientPayloads.delete(tokenId);
  }

  while (
    transientPayloads.size >= MAX_TRANSIENT ||
    (transientPayloads.size > 0 && currentTransientBytes + entryBytes > MAX_TRANSIENT_BYTES)
  ) {
    const oldestKey = transientPayloads.keys().next().value;
    const oldest = transientPayloads.get(oldestKey);
    if (oldest) {
      if (oldest.timerId != null) {
        clearTimeout(oldest.timerId);
      }
      currentTransientBytes = Math.max(0, currentTransientBytes - (oldest.byteLength || 0));
    }
    transientPayloads.delete(oldestKey);
  }

  const timerId = setTimeout(() => {
    const expired = transientPayloads.get(tokenId);
    if (expired && expired.timerId === timerId) {
      currentTransientBytes = Math.max(0, currentTransientBytes - (expired.byteLength || 0));
      transientPayloads.delete(tokenId);
    }
  }, TRANSIENT_TTL_MS);

  transientPayloads.set(tokenId, {
    dataUrl,
    mime: typeof mime === "string" ? mime : null,
    ext: typeof ext === "string" ? ext : null,
    byteLength: entryBytes,
    timerId
  });
  currentTransientBytes += entryBytes;

  return { ok: true, tokenId, transientUrl: TRANSIENT_PREFIX + tokenId };
}

function handleStageTransientPayload(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const res = stageTransientDataUrl(
    data ? data.dataUrl : "",
    data ? data.mime : null,
    data ? data.ext : null,
    data ? data.tokenId : null
  );
  if (!res.ok) {
    return { ok: false, error: res.error };
  }
  return { ok: true, transientUrl: res.transientUrl };
}

async function handleGetQueueStatus() {
  const q = await readQueueFromStorage();
  return {
    ok: true,
    queue: summarizeQueue(q),
    transient: {
      count: transientPayloads.size,
      max: MAX_TRANSIENT,
      bytes: currentTransientBytes,
      maxBytes: MAX_TRANSIENT_BYTES
    }
  };
}

async function enqueueBatchItems(pageTitle, pageHostname, rawItems, options = {}) {
  const validItems = Array.isArray(rawItems)
    ? rawItems.filter((it) => it && typeof it.url === "string" && it.url.trim() !== "")
    : [];

  if (validItems.length === 0) {
    return { ok: false, error: "No downloadable items provided" };
  }

  const now = Date.now();
  const existing = await readQueueFromStorage();
  let queue;

  const isExistingRunning =
    existing &&
    existing.status === "running" &&
    Array.isArray(existing.items) &&
    (() => {
      recountQueue(existing);
      return existing.pending > 0 || existing.downloading > 0;
    })();

  const isAppendToJob =
    Boolean(options && options.appendToJobId) &&
    existing &&
    existing.jobId === options.appendToJobId &&
    Array.isArray(existing.items);

  const wantZip = isAppendToJob
    ? existing.mode === "zip"
    : validItems.length >= 2 || Number(options && options.expectedTotal) >= 2;

  if (existing && existing.status === "running" && existing.mode === "zip" && !isAppendToJob) {
    return { ok: false, error: "A ZIP download is already in progress." };
  }
  if (isExistingRunning && existing.mode !== "zip" && wantZip) {
    return { ok: false, error: "A download queue is already in progress." };
  }
  if (isAppendToJob && existing.mode === "zip" && existing.status !== "running") {
    return { ok: false, error: "ZIP download is no longer running." };
  }

  const optTabId =
    options && typeof options.tabId === "number" && Number.isFinite(options.tabId)
      ? options.tabId
      : null;
  const optPageUrl = normalizeHttpUrl(options && options.pageUrl);
  const optPageOrigin = extractHttpOrigin(optPageUrl, options && options.pageOrigin);

  if (wantZip) {
    const isFinalChunk = !(options && options.isFinalChunk === false);
    let newItems = [];
    let targetTotal = 0;

    if (isAppendToJob) {
      queue = existing;
      queue.status = "running";
      const resolvedTabId =
        optTabId !== null
          ? optTabId
          : typeof existing.sourceTabId === "number" && Number.isFinite(existing.sourceTabId)
            ? existing.sourceTabId
            : null;
      const resolvedPageUrl = optPageUrl || normalizeHttpUrl(existing.pageUrl);
      const resolvedPageOrigin =
        optPageOrigin || extractHttpOrigin(resolvedPageUrl, existing.pageOrigin);
      queue.sourceTabId = resolvedTabId;
      queue.pageUrl = resolvedPageUrl;
      queue.pageOrigin = resolvedPageOrigin;
      targetTotal = Math.max(
        queue.items.length + validItems.length,
        Number(options && options.expectedTotal) || 0
      );
      const nextPadWidth = Math.max(queue.padWidth || 3, String(targetTotal).length);
      const folder = queue.folder || computeFolderName(pageTitle, pageHostname);
      queue.folder = folder;
      if (!queue.zipFilename) {
        queue.zipFilename = folder + ".zip";
      }
      queue.padWidth = nextPadWidth;
      queue.total = Math.max(targetTotal, queue.items.length + validItems.length);

      const startSeq = queue.items.length + 1;
      for (let i = 0; i < validItems.length; i += 1) {
        const built = buildQueueItem(
          folder,
          startSeq + i,
          queue.padWidth || 3,
          validItems[i],
          resolvedTabId,
          resolvedPageUrl,
          resolvedPageOrigin
        );
        newItems.push(built);
        queue.items.push(built);
      }
      queue.updatedAt = now;
    } else {
      targetTotal = Math.max(validItems.length, Number(options && options.expectedTotal) || 0);
      const padWidth = Math.max(3, String(targetTotal).length);
      const folder = computeFolderName(pageTitle, pageHostname);
      for (let i = 0; i < validItems.length; i += 1) {
        newItems.push(
          buildQueueItem(folder, i + 1, padWidth, validItems[i], optTabId, optPageUrl, optPageOrigin)
        );
      }
      queue = {
        mode: "zip",
        jobId: createJobId(),
        folder,
        zipFilename: folder + ".zip",
        zipPhase: "packing",
        zipSealed: false,
        zipDownloadId: null,
        zipBytesWritten: 0,
        zipOffscreenTokenId: null,
        zipOffscreenObjectUrl: null,
        zipOpfsFileName: null,
        zipDnrRuleIds: [],
        sourceTabId: optTabId,
        pageUrl: optPageUrl,
        pageOrigin: optPageOrigin,
        status: "running",
        padWidth,
        total: targetTotal,
        completed: 0,
        failed: 0,
        pending: newItems.length,
        downloading: 0,
        recovered: 0,
        splitTracks: 0,
        activeStreamProgress: null,
        errorSummary: createEmptyErrorSummary(),
        createdAt: now,
        updatedAt: now,
        items: newItems
      };
    }

    for (let i = 0; i < newItems.length; i += 1) {
      const it = newItems[i];
      if (!it || typeof it.url !== "string") continue;
      if (it.url.startsWith(TRANSIENT_PREFIX)) {
        const tok = it.url.slice(TRANSIENT_PREFIX.length);
        const entry = consumeTransientPayload(tok);
        if (entry && entry.dataUrl) {
          const staged = await handleStageOffscreenPayload({
            dataUrl: entry.dataUrl,
            mime: it.mime || entry.mime || null,
            ext: it.initialExt || entry.ext || null
          });
          if (staged && staged.ok && staged.transientUrl) {
            it.url = staged.transientUrl;
            it.offscreenTokenId = staged.tokenId;
            it.offscreenObjectUrl = staged.objectUrl;
          }
        }
      } else if (it.url.startsWith("data:") && it.url.length > 2048) {
        const staged = await handleStageOffscreenPayload({
          dataUrl: it.url,
          mime: it.mime || null,
          ext: it.initialExt || null
        });
        if (staged && staged.ok && staged.transientUrl) {
          it.url = staged.transientUrl;
          it.offscreenTokenId = staged.tokenId;
          it.offscreenObjectUrl = staged.objectUrl;
        }
      }
    }

    const existingDnrKeys = new Set();
    if (isAppendToJob) {
      const prevCount = queue.items.length - newItems.length;
      for (let i = 0; i < prevCount; i += 1) {
        const prev = queue.items[i];
        if (!prev) continue;
        const ref = normalizeHttpUrl(prev.pageUrl) || normalizeHttpUrl(queue.pageUrl);
        if (!ref) continue;
        const orig = extractHttpOrigin(ref, prev.pageOrigin || queue.pageOrigin) || "";
        const cands = [prev.url, prev.variantUrl, prev.audioUrl];
        for (let j = 0; j < cands.length; j += 1) {
          const valid = normalizeHttpUrl(cands[j]);
          if (!valid) continue;
          try {
            const p = new URL(valid);
            existingDnrKeys.add(p.protocol + "//" + p.host + "/|" + ref + "|" + orig);
          } catch (_) {
            // Ignore malformed URL
          }
        }
      }
    }

    const newRuleIds = await allocateZipDnrRules(
      newItems,
      queue.pageUrl,
      queue.pageOrigin,
      existingDnrKeys
    );
    if (newRuleIds.length > 0) {
      queue.zipDnrRuleIds = (Array.isArray(queue.zipDnrRuleIds) ? queue.zipDnrRuleIds : []).concat(
        newRuleIds
      );
    }

    const offscreenReady = await ensureOffscreenDocument();
    if (!offscreenReady) {
      if (newRuleIds.length > 0) {
        await removeDnrSessionRules(newRuleIds);
      }
      return { ok: false, error: "Offscreen document unavailable" };
    }

    if (!isAppendToJob) {
      const startRes = await sendToOffscreen({
        type: "OFFSCREEN_ZIP_START",
        jobId: queue.jobId,
        padWidth: queue.padWidth,
        expectedTotal: targetTotal
      });
      if (!startRes || !startRes.ok) {
        if (Array.isArray(queue.zipDnrRuleIds) && queue.zipDnrRuleIds.length > 0) {
          await removeDnrSessionRules(queue.zipDnrRuleIds);
        }
        return { ok: false, error: (startRes && startRes.error) || "Failed to start ZIP job" };
      }
    }

    const appendRes = await sendToOffscreen({
      type: "OFFSCREEN_ZIP_APPEND_ITEMS",
      jobId: queue.jobId,
      padWidth: queue.padWidth,
      items: newItems,
      isFinalChunk
    });
    if (!appendRes || !appendRes.ok) {
      if (!isAppendToJob) {
        await sendToOffscreen({ type: "OFFSCREEN_ZIP_ABORT", jobId: queue.jobId });
        if (Array.isArray(queue.zipDnrRuleIds) && queue.zipDnrRuleIds.length > 0) {
          await removeDnrSessionRules(queue.zipDnrRuleIds);
        }
      } else if (newRuleIds.length > 0) {
        await removeDnrSessionRules(newRuleIds);
      }
      return { ok: false, error: (appendRes && appendRes.error) || "Failed to append ZIP items" };
    }

    if (isFinalChunk) {
      queue.zipSealed = true;
    }

    recountQueue(queue);
    await writeQueueToStorage(queue);
    ensureWatchdogAlarm();

    return {
      ok: true,
      queuedCount: validItems.length,
      queue: summarizeQueue(queue)
    };
  }

  if (isExistingRunning || isAppendToJob) {
    queue = existing;
    queue.status = "running";
    const resolvedTabId =
      optTabId !== null
        ? optTabId
        : typeof existing.sourceTabId === "number" && Number.isFinite(existing.sourceTabId)
          ? existing.sourceTabId
          : null;
    const resolvedPageUrl = optPageUrl || normalizeHttpUrl(existing.pageUrl);
    const resolvedPageOrigin =
      optPageOrigin || extractHttpOrigin(resolvedPageUrl, existing.pageOrigin);
    queue.sourceTabId = resolvedTabId;
    queue.pageUrl = resolvedPageUrl;
    queue.pageOrigin = resolvedPageOrigin;
    const targetTotal = Math.max(
      queue.items.length + validItems.length,
      Number(options && options.expectedTotal) || 0
    );
    const nextPadWidth = Math.max(queue.padWidth || 3, String(targetTotal).length);
    const folder = queue.folder || computeFolderName(pageTitle, pageHostname);
    queue.folder = folder;

    if (nextPadWidth > (queue.padWidth || 3)) {
      queue.padWidth = nextPadWidth;
      for (let i = 0; i < queue.items.length; i += 1) {
        const prevItem = queue.items[i];
        if (prevItem && prevItem.status === "pending") {
          const seqNum = typeof prevItem.seqNum === "number" ? prevItem.seqNum : i + 1;
          prevItem.seqNum = seqNum;
          prevItem.filename = buildTargetFilename(
            folder,
            seqNum,
            nextPadWidth,
            prevItem.baseName || "media_item",
            prevItem.initialExt || "bin"
          );
        }
      }
    }

    const startSeq = queue.items.length + 1;
    for (let i = 0; i < validItems.length; i += 1) {
      queue.items.push(
        buildQueueItem(
          folder,
          startSeq + i,
          queue.padWidth || 3,
          validItems[i],
          resolvedTabId,
          resolvedPageUrl,
          resolvedPageOrigin
        )
      );
    }
    queue.updatedAt = now;
  } else {
    const targetTotal = Math.max(validItems.length, Number(options && options.expectedTotal) || 0);
    const padWidth = Math.max(3, String(targetTotal).length);
    const folder = computeFolderName(pageTitle, pageHostname);
    const builtItems = [];
    for (let i = 0; i < validItems.length; i += 1) {
      builtItems.push(
        buildQueueItem(folder, i + 1, padWidth, validItems[i], optTabId, optPageUrl, optPageOrigin)
      );
    }
    queue = {
      jobId: createJobId(),
      folder,
      sourceTabId: optTabId,
      pageUrl: optPageUrl,
      pageOrigin: optPageOrigin,
      status: "running",
      padWidth,
      total: builtItems.length,
      completed: 0,
      failed: 0,
      pending: builtItems.length,
      downloading: 0,
      recovered: 0,
      splitTracks: 0,
      errorSummary: createEmptyErrorSummary(),
      createdAt: now,
      updatedAt: now,
      items: builtItems
    };
  }

  recountQueue(queue);
  await writeQueueToStorage(queue);
  ensureWatchdogAlarm();

  return {
    ok: true,
    queuedCount: validItems.length,
    queue: summarizeQueue(queue)
  };
}

function handleDownloadSingle(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const item = data && data.item;
  if (!item || typeof item.url !== "string" || !item.url.trim()) {
    return Promise.resolve({ ok: false, error: "Missing download item" });
  }
  return enqueueBatchItems(data.pageTitle, data.pageHostname, [item], {
    tabId: data && typeof data.tabId === "number" ? data.tabId : null,
    pageUrl: data ? data.pageUrl : "",
    pageOrigin: data ? data.pageOrigin : ""
  });
}

function handleEnqueueDownloads(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  return enqueueBatchItems(
    data ? data.pageTitle : "",
    data ? data.pageHostname : "",
    data ? data.items : [],
    {
      appendToJobId: data && typeof data.appendToJobId === "string" ? data.appendToJobId : null,
      expectedTotal: data ? data.expectedTotal : 0,
      isFinalChunk: data && data.isFinalChunk === false ? false : true,
      tabId: data && typeof data.tabId === "number" ? data.tabId : null,
      pageUrl: data ? data.pageUrl : "",
      pageOrigin: data ? data.pageOrigin : ""
    }
  );
}

async function handleCancelQueue() {
  clearAllTransientPayloads();
  pendingFallbackTasks.length = 0;
  inMemoryFallbackKeys.clear();
  inMemoryStreamKeys.clear();
  latestProgressByJob.clear();
  pendingProgressJobIds.clear();
  latestZipProgressByJob.clear();
  pendingZipProgressJobIds.clear();
  await clearWatchdogAlarm();

  const existing = await readQueueFromStorage();
  if (!existing || !Array.isArray(existing.items)) {
    await revokeAllOffscreenEntries();
    await sweepOrphanOpfsFiles([]);
    await sweepOrphanDnrRules(new Set());
    return { ok: true, queue: summarizeQueue(null) };
  }

  if (existing.mode === "zip") {
    if (await hasActiveOffscreenDocument()) {
      await sendToOffscreen({
        type: "OFFSCREEN_ZIP_ABORT",
        jobId: existing.jobId
      });
    }
    if (typeof existing.zipDownloadId === "number" && Number.isFinite(existing.zipDownloadId)) {
      activeDownloadsById.delete(existing.zipDownloadId);
      if (
        typeof chrome !== "undefined" &&
        chrome.downloads &&
        typeof chrome.downloads.cancel === "function"
      ) {
        try {
          await callChrome(chrome.downloads.cancel.bind(chrome.downloads), existing.zipDownloadId);
        } catch (_) {
          // Ignore cancel errors if download already settled
        }
      }
    }
    await revokeOffscreenEntry(
      existing.zipOffscreenTokenId,
      existing.zipOffscreenObjectUrl,
      existing.zipOpfsFileName
    );
    existing.zipOffscreenTokenId = null;
    existing.zipOffscreenObjectUrl = null;
    existing.zipOpfsFileName = null;
    if (Array.isArray(existing.zipDnrRuleIds) && existing.zipDnrRuleIds.length > 0) {
      await removeDnrSessionRules(existing.zipDnrRuleIds);
      existing.zipDnrRuleIds = [];
    }
    for (let i = 0; i < existing.items.length; i += 1) {
      const it = existing.items[i];
      if (!it) continue;
      if (it.status !== "done" && it.status !== "error") {
        it.status = "error";
        it.error = "cancelled";
      }
      it.fallbackInFlight = false;
      it.streamInFlight = false;
      it.mseInFlight = false;
      it.offscreenTokenId = null;
      it.offscreenObjectUrl = null;
      it.opfsFileName = null;
      it.dnrRuleId = null;
      it.streamDnrRuleIds = [];
    }
    await revokeAllOffscreenEntries();
    await sweepOrphanOpfsFiles([]);
    await sweepOrphanDnrRules(new Set());
    existing.zipPhase = "cancelled";
    existing.status = "completed";
    existing.updatedAt = Date.now();
    recountQueue(existing);
    await writeQueueToStorage(existing);
    return { ok: true, queue: summarizeQueue(existing) };
  }

  const ruleIdsToRemove = [];
  const activeStreamJobIds = [];
  for (let i = 0; i < existing.items.length; i += 1) {
    const it = existing.items[i];
    if (!it) continue;
    if (typeof it.dnrRuleId === "number") {
      ruleIdsToRemove.push(it.dnrRuleId);
      it.dnrRuleId = null;
    }
    if (Array.isArray(it.streamDnrRuleIds) && it.streamDnrRuleIds.length > 0) {
      for (let j = 0; j < it.streamDnrRuleIds.length; j += 1) {
        ruleIdsToRemove.push(it.streamDnrRuleIds[j]);
      }
      it.streamDnrRuleIds = [];
    }
    if (it.streamInFlight && it.streamJobId) {
      activeStreamJobIds.push(it.streamJobId);
    }
    if (it.status === "pending" || it.fallbackInFlight || it.streamInFlight || it.mseInFlight) {
      it.status = "error";
      it.error = "cancelled";
      it.fallbackInFlight = false;
      it.streamInFlight = false;
      it.mseInFlight = false;
      it.offscreenTokenId = null;
      it.offscreenObjectUrl = null;
      it.opfsFileName = null;
    }
  }

  if (activeStreamJobIds.length > 0 && (await hasActiveOffscreenDocument())) {
    for (let i = 0; i < activeStreamJobIds.length; i += 1) {
      await sendToOffscreen({
        type: "OFFSCREEN_ABORT_STREAM",
        streamJobId: activeStreamJobIds[i]
      });
    }
  }

  await revokeAllOffscreenEntries();
  await sweepOrphanOpfsFiles([]);
  await removeDnrSessionRules(ruleIdsToRemove);
  await sweepOrphanDnrRules(new Set());

  existing.status = "completed";
  existing.updatedAt = Date.now();
  recountQueue(existing);
  await writeQueueToStorage(existing);

  return { ok: true, queue: summarizeQueue(existing) };
}

function isForbiddenOrHotlinkError(errCode) {
  if (typeof errCode !== "string" || !errCode.trim()) return false;
  const upper = errCode.trim().toUpperCase();
  if (
    upper === "CANCELLED" ||
    upper === "USER_CANCELED" ||
    upper === "USER_SHUTDOWN" ||
    upper.startsWith("FILE_") ||
    upper.startsWith("SERVER_CERT_") ||
    upper.startsWith("SAFE_BROWSING_")
  ) {
    return false;
  }
  return /(?:FORBIDDEN|403|401|UNAUTHORIZED|HOTLINK|REFERER|SERVER_BAD_CONTENT|SERVER_FAILED|NETWORK_FAILED|INTERRUPTED)/.test(
    upper
  );
}

function canAttemptFrameFallback(item, queue) {
  if (!item || item.fallbackAttempted || item.fallbackInFlight) {
    return null;
  }
  if (typeof item.url !== "string" || !/^https?:\/\//i.test(item.url)) {
    return null;
  }
  const tabId =
    typeof item.tabId === "number" && Number.isFinite(item.tabId)
      ? item.tabId
      : queue && typeof queue.sourceTabId === "number" && Number.isFinite(queue.sourceTabId)
        ? queue.sourceTabId
        : null;
  const pageUrl =
    normalizeHttpUrl(item.pageUrl) || (queue ? normalizeHttpUrl(queue.pageUrl) : "");
  const pageOrigin = extractHttpOrigin(
    pageUrl,
    item.pageOrigin || (queue ? queue.pageOrigin : "")
  );

  if (tabId === null && (!pageUrl || !hasOffscreenSupport())) {
    return null;
  }
  const frameId =
    typeof item.frameId === "number" && Number.isFinite(item.frameId) ? item.frameId : 0;
  return { tabId, frameId, url: item.url, pageUrl, pageOrigin };
}

function makeFallbackTaskKey(jobId, seqNum, itemId) {
  return String(jobId || "") + "::" + String(seqNum) + "::" + String(itemId || "");
}

function createFallbackTaskDescriptor(queue, item, target, errCode) {
  return {
    key: makeFallbackTaskKey(queue.jobId, item.seqNum, item.id),
    jobId: queue.jobId,
    seqNum: item.seqNum,
    itemId: item.id,
    tabId: target.tabId,
    frameId: target.frameId,
    url: target.url,
    pageUrl: target.pageUrl || "",
    pageOrigin: target.pageOrigin || "",
    dnrRuleId: typeof item.dnrRuleId === "number" ? item.dnrRuleId : null,
    localId: item.localId || null,
    mime: item.mime || null,
    ext: !item.needsMimeExt && item.initialExt && item.initialExt !== "bin" ? item.initialExt : null,
    kind: item.kind || "",
    prevError: errCode
  };
}

function claimItemForFallback(queue, item, target, errCode) {
  item.fallbackAttempted = true;
  item.fallbackInFlight = true;
  item.status = "downloading";
  item.downloadId = null;
  item.prevError = errCode;
  item.error = null;
  queue.status = "running";
  return createFallbackTaskDescriptor(queue, item, target, errCode);
}

function scheduleFrameFallbackTasks(tasks) {
  if (!Array.isArray(tasks) || tasks.length === 0) return;
  for (let i = 0; i < tasks.length; i += 1) {
    const t = tasks[i];
    if (!t) continue;
    if (t.key) {
      inMemoryFallbackKeys.add(t.key);
    }
    pendingFallbackTasks.push(t);
  }
  drainFallbackPool();
}

function drainFallbackPool() {
  while (activeFallbackCount < MAX_CONCURRENT_FALLBACKS && pendingFallbackTasks.length > 0) {
    const task = pendingFallbackTasks.shift();
    activeFallbackCount += 1;
    executeFrameFallbackTask(task)
      .catch(() => {})
      .finally(() => {
        activeFallbackCount = Math.max(0, activeFallbackCount - 1);
        drainFallbackPool();
      });
  }
}

async function commitFrameFallbackResult(task, fallbackRes) {
  let shouldKickPump = false;
  let orphanOffscreenTokenId = null;
  let orphanOffscreenObjectUrl = null;

  await enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || q.jobId !== task.jobId || !Array.isArray(q.items)) {
      if (fallbackRes && fallbackRes.isOffscreen && fallbackRes.tokenId) {
        orphanOffscreenTokenId = fallbackRes.tokenId;
        orphanOffscreenObjectUrl = fallbackRes.objectUrl || null;
      }
      return;
    }

    const it =
      q.items.find((entry) => entry && entry.seqNum === task.seqNum && entry.id === task.itemId) ||
      q.items.find((entry) => entry && entry.seqNum === task.seqNum);
    if (!it) {
      if (fallbackRes && fallbackRes.isOffscreen && fallbackRes.tokenId) {
        orphanOffscreenTokenId = fallbackRes.tokenId;
        orphanOffscreenObjectUrl = fallbackRes.objectUrl || null;
      }
      return;
    }

    it.dnrRuleId = null;

    if (q.status !== "running" || it.error === "cancelled") {
      it.fallbackInFlight = false;
      if (it.status === "downloading") {
        it.status = "error";
        it.error = it.error || "cancelled";
      }
      if (fallbackRes && fallbackRes.isOffscreen && fallbackRes.tokenId) {
        orphanOffscreenTokenId = fallbackRes.tokenId;
        orphanOffscreenObjectUrl = fallbackRes.objectUrl || null;
      }
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      return;
    }

    if (
      fallbackRes &&
      fallbackRes.ok &&
      fallbackRes.isOffscreen &&
      typeof fallbackRes.transientUrl === "string" &&
      fallbackRes.transientUrl.startsWith(OFFSCREEN_PREFIX)
    ) {
      const resolvedExt =
        resolveExtensionFromHints(fallbackRes.ext, fallbackRes.mime, task.url) ||
        (!it.needsMimeExt && it.initialExt && it.initialExt !== "bin" ? it.initialExt : "") ||
        KIND_FALLBACK_EXT[it.kind] ||
        "bin";
      it.filename = replaceTrailingExt(it.filename, resolvedExt);
      it.initialExt = resolvedExt;
      it.needsMimeExt = resolvedExt === "bin";
      if (typeof fallbackRes.mime === "string" && fallbackRes.mime) {
        it.mime = fallbackRes.mime;
      }
      it.url = fallbackRes.transientUrl;
      it.offscreenTokenId = fallbackRes.tokenId || null;
      it.offscreenObjectUrl = fallbackRes.objectUrl || null;
      it.fallbackInFlight = false;
      it.fallbackRecovered = true;
      it.status = "pending";
      it.downloadId = null;
      it.error = null;
      q.status = "running";
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      ensureWatchdogAlarm();
      shouldKickPump = true;
      return;
    }

    let stageFailureError = null;
    if (
      fallbackRes &&
      fallbackRes.ok &&
      typeof fallbackRes.dataUrl === "string" &&
      fallbackRes.dataUrl.startsWith("data:")
    ) {
      const resolvedExt =
        resolveExtensionFromHints(fallbackRes.ext, fallbackRes.mime, fallbackRes.dataUrl) ||
        (!it.needsMimeExt && it.initialExt && it.initialExt !== "bin" ? it.initialExt : "") ||
        KIND_FALLBACK_EXT[it.kind] ||
        "bin";
      const staged = stageTransientDataUrl(
        fallbackRes.dataUrl,
        fallbackRes.mime || it.mime || null,
        resolvedExt !== "bin" ? resolvedExt : null,
        null
      );
      if (staged && staged.ok && staged.transientUrl) {
        it.filename = replaceTrailingExt(it.filename, resolvedExt);
        it.initialExt = resolvedExt;
        it.needsMimeExt = resolvedExt === "bin";
        if (typeof fallbackRes.mime === "string" && fallbackRes.mime) {
          it.mime = fallbackRes.mime;
        }
        it.url = staged.transientUrl;
        it.fallbackInFlight = false;
        it.fallbackRecovered = true;
        it.status = "pending";
        it.downloadId = null;
        it.error = null;
        q.status = "running";
        q.updatedAt = Date.now();
        recountQueue(q);
        await writeQueueToStorage(q);
        ensureWatchdogAlarm();
        shouldKickPump = true;
        return;
      }
      stageFailureError = (staged && staged.error) || "FALLBACK_TOO_LARGE";
    }

    it.fallbackInFlight = false;
    it.status = "error";
    it.error =
      stageFailureError ||
      (fallbackRes && typeof fallbackRes.error === "string" && fallbackRes.error) ||
      "SERVER_FORBIDDEN_CORS";
    q.updatedAt = Date.now();
    recountQueue(q);
    if (q.pending === 0 && q.downloading === 0) {
      q.status = "completed";
      await writeQueueToStorage(q);
      await clearWatchdogAlarm();
    } else {
      await writeQueueToStorage(q);
    }
  });

  if (orphanOffscreenTokenId || orphanOffscreenObjectUrl) {
    await revokeOffscreenEntry(orphanOffscreenTokenId, orphanOffscreenObjectUrl);
  }
  if (shouldKickPump) {
    kickPump();
  }
}

async function executeFrameFallbackTask(task) {
  let fallbackRes = null;
  let activeDnrRuleId = typeof task.dnrRuleId === "number" ? task.dnrRuleId : null;
  let offscreenErr = null;

  try {
    if (hasOffscreenSupport()) {
      if (activeDnrRuleId === null && task.pageUrl) {
        activeDnrRuleId = await allocateDnrSessionRule(
          task.url,
          task.pageUrl,
          task.pageOrigin
        );
      }
      const offscreenReady = await ensureOffscreenDocument();
      if (offscreenReady) {
        const tokenId = createTokenId();
        const offRes = await sendToOffscreen({
          type: "OFFSCREEN_FETCH_TO_BLOB_URL",
          tokenId,
          url: task.url,
          mime: task.mime,
          ext: task.ext,
          timeoutMs: 15000
        });
        if (offRes && offRes.ok && typeof offRes.objectUrl === "string" && offRes.objectUrl) {
          const finalTokenId =
            typeof offRes.tokenId === "string" && offRes.tokenId ? offRes.tokenId : tokenId;
          offscreenResources.set(finalTokenId, {
            objectUrl: offRes.objectUrl,
            mime: offRes.mime || task.mime || null,
            ext: offRes.ext || task.ext || null,
            byteLength: Number(offRes.byteLength) || 0
          });
          fallbackRes = {
            ok: true,
            isOffscreen: true,
            tokenId: finalTokenId,
            objectUrl: offRes.objectUrl,
            transientUrl: OFFSCREEN_PREFIX + finalTokenId,
            mime: offRes.mime || task.mime || null,
            ext: offRes.ext || task.ext || null,
            byteLength: Number(offRes.byteLength) || 0
          };
        } else if (offRes && typeof offRes.error === "string" && offRes.error) {
          offscreenErr = offRes.error;
        }
      }
    }

    if (activeDnrRuleId !== null) {
      await removeDnrSessionRules([activeDnrRuleId]);
      activeDnrRuleId = null;
    }

    if (!fallbackRes || !fallbackRes.ok) {
      if (
        task.tabId !== null &&
        typeof chrome !== "undefined" &&
        chrome.tabs &&
        typeof chrome.tabs.sendMessage === "function"
      ) {
        fallbackRes = await callChrome(
          chrome.tabs.sendMessage.bind(chrome.tabs),
          task.tabId,
          {
            type: "FETCH_MEDIA_FALLBACK",
            url: task.url,
            localId: task.localId,
            mime: task.mime,
            ext: task.ext,
            kind: task.kind
          },
          { frameId: task.frameId }
        );
      } else {
        fallbackRes = {
          ok: false,
          error: offscreenErr || task.prevError || "SERVER_FORBIDDEN"
        };
      }
    }
  } catch (err) {
    fallbackRes = {
      ok: false,
      error: offscreenErr || task.prevError || errMsg(err) || "SERVER_FORBIDDEN_CORS"
    };
  } finally {
    if (activeDnrRuleId !== null) {
      await removeDnrSessionRules([activeDnrRuleId]);
      activeDnrRuleId = null;
    }
    if (task && task.key) {
      inMemoryFallbackKeys.delete(task.key);
    }
  }

  await commitFrameFallbackResult(task, fallbackRes);
}

function startChromeDownload(downloadOptions, activeMeta) {
  return new Promise((resolve, reject) => {
    let settled = false;
    const finishSuccess = (downloadId) => {
      if (typeof downloadId !== "number" || !Number.isFinite(downloadId)) {
        reject(new Error("Invalid downloadId"));
        return;
      }
      activeDownloadsById.set(downloadId, activeMeta);
      resolve(downloadId);
    };

    const onCallback = (downloadId) => {
      const lastErr = chrome.runtime && chrome.runtime.lastError;
      if (settled) return;
      settled = true;
      if (lastErr) {
        reject(new Error(lastErr.message || String(lastErr)));
        return;
      }
      finishSuccess(downloadId);
    };

    try {
      const maybePromise = chrome.downloads.download(downloadOptions, onCallback);
      if (maybePromise && typeof maybePromise.then === "function") {
        maybePromise.then(
          (downloadId) => {
            if (!settled) {
              settled = true;
              finishSuccess(downloadId);
            }
          },
          (err) => {
            if (!settled) {
              settled = true;
              reject(err);
            }
          }
        );
      }
    } catch (err) {
      if (!settled) {
        settled = true;
        reject(err);
      }
    }
  });
}

async function pumpQueue(delayFirst) {
  let didDispatchPrev = Boolean(delayFirst);

  while (true) {
    if (didDispatchPrev || pumpPendingDelayFirst) {
      pumpPendingDelayFirst = false;
      await new Promise((resolve) => setTimeout(resolve, DISPATCH_SPACING_MS));
      didDispatchPrev = false;
    }

    const step = await enqueueOp(async () => {
      const q = await readQueueFromStorage();
      if (!q || q.status !== "running" || q.mode === "zip" || !Array.isArray(q.items)) {
        return { done: true, dispatched: false };
      }

      const nextIndex = q.items.findIndex((it) => it && it.status === "pending");
      if (nextIndex === -1) {
        recountQueue(q);
        if (q.pending === 0 && q.downloading === 0) {
          q.status = "completed";
          q.updatedAt = Date.now();
          await writeQueueToStorage(q);
          await clearWatchdogAlarm();
        }
        return { done: true, dispatched: false };
      }

      const item = q.items[nextIndex];
      if (item && item.captureId) {
        const mseKey = makeFallbackTaskKey(q.jobId, item.seqNum, item.id);
        item.status = "downloading";
        item.mseInFlight = true;
        item.streamInFlight = true;
        item.error = null;
        q.status = "running";
        q.updatedAt = Date.now();
        recountQueue(q);
        await writeQueueToStorage(q);
        ensureWatchdogAlarm();
        inMemoryStreamKeys.add(mseKey);
        return {
          done: q.pending === 0,
          dispatched: false,
          mseTask: {
            key: mseKey,
            jobId: q.jobId,
            seqNum: item.seqNum,
            itemId: item.id,
            captureId: item.captureId
          }
        };
      }

      if (item && isStreamDownloadItem(item) && (hasOffscreenSupport() || item.streamType)) {
        const streamKey = makeFallbackTaskKey(q.jobId, item.seqNum, item.id);
        const streamJobId = "strm_" + createTokenId();
        const itemPageUrl = normalizeHttpUrl(item.pageUrl) || normalizeHttpUrl(q.pageUrl);
        const itemPageOrigin = extractHttpOrigin(
          itemPageUrl,
          item.pageOrigin || q.pageOrigin
        );
        const streamDnrRuleIds = await allocateStreamDnrRules(
          item.url,
          item.variantUrl,
          item.audioUrl,
          itemPageUrl,
          itemPageOrigin
        );

        item.status = "downloading";
        item.streamInFlight = true;
        item.streamJobId = streamJobId;
        item.streamDnrRuleIds = streamDnrRuleIds;
        item.streamProgress = {
          percent: 0,
          fetchedSegments: 0,
          totalSegments: 0,
          bytesWritten: 0,
          phase: "starting"
        };
        item.error = null;
        q.status = "running";
        q.updatedAt = Date.now();
        recountQueue(q);
        await writeQueueToStorage(q);
        ensureWatchdogAlarm();
        inMemoryStreamKeys.add(streamKey);

        return {
          done: q.pending === 0,
          dispatched: false,
          streamTask: {
            key: streamKey,
            jobId: q.jobId,
            seqNum: item.seqNum,
            itemId: item.id,
            streamJobId,
            url: item.url,
            streamType: item.streamType || null,
            variantUrl: item.variantUrl || null,
            audioUrl: item.audioUrl || null,
            streamDnrRuleIds
          }
        };
      }

      let downloadUrl = item.url;
      let resolvedNeedsMimeExt = Boolean(item.needsMimeExt);
      let resolvedFilename = item.filename;

      if (typeof downloadUrl === "string" && downloadUrl.startsWith(TRANSIENT_PREFIX)) {
        const tokenId = downloadUrl.slice(TRANSIENT_PREFIX.length);
        const staged = consumeTransientPayload(tokenId);
        if (!staged || typeof staged.dataUrl !== "string" || !staged.dataUrl) {
          item.status = "error";
          item.error = "transient-expired";
          q.updatedAt = Date.now();
          recountQueue(q);
          if (q.pending === 0 && q.downloading === 0) {
            q.status = "completed";
            await writeQueueToStorage(q);
            await clearWatchdogAlarm();
            return { done: true, dispatched: false };
          }
          await writeQueueToStorage(q);
          return { done: q.pending === 0, dispatched: false };
        }

        downloadUrl = staged.dataUrl;
        if (resolvedNeedsMimeExt) {
          const stagedExt = resolveExtensionFromHints(staged.ext, staged.mime, staged.dataUrl);
          if (stagedExt) {
            resolvedNeedsMimeExt = false;
            resolvedFilename = replaceTrailingExt(resolvedFilename, stagedExt);
            item.needsMimeExt = false;
            item.initialExt = stagedExt;
            item.filename = resolvedFilename;
          }
        }
      } else if (typeof downloadUrl === "string" && downloadUrl.startsWith(OFFSCREEN_PREFIX)) {
        const tokenId = downloadUrl.slice(OFFSCREEN_PREFIX.length);
        const offEntry = offscreenResources.get(tokenId);
        if (!offEntry || typeof offEntry.objectUrl !== "string" || !offEntry.objectUrl) {
          item.status = "error";
          item.error = "transient-expired";
          item.offscreenTokenId = null;
          item.offscreenObjectUrl = null;
          q.updatedAt = Date.now();
          recountQueue(q);
          if (q.pending === 0 && q.downloading === 0) {
            q.status = "completed";
            await writeQueueToStorage(q);
            await clearWatchdogAlarm();
            return { done: true, dispatched: false };
          }
          await writeQueueToStorage(q);
          return { done: q.pending === 0, dispatched: false };
        }

        downloadUrl = offEntry.objectUrl;
        item.offscreenTokenId = tokenId;
        item.offscreenObjectUrl = offEntry.objectUrl;
        if (offEntry.opfsFileName) {
          item.opfsFileName = offEntry.opfsFileName;
        }
        if (resolvedNeedsMimeExt) {
          const offExt = resolveExtensionFromHints(offEntry.ext, offEntry.mime, "");
          if (offExt) {
            resolvedNeedsMimeExt = false;
            resolvedFilename = replaceTrailingExt(resolvedFilename, offExt);
            item.needsMimeExt = false;
            item.initialExt = offExt;
            item.filename = resolvedFilename;
          }
        }
      }

      if (typeof downloadUrl === "string" && /^https?:\/\//i.test(downloadUrl)) {
        const itemPageUrl = normalizeHttpUrl(item.pageUrl) || normalizeHttpUrl(q.pageUrl);
        const itemPageOrigin = extractHttpOrigin(
          itemPageUrl,
          item.pageOrigin || q.pageOrigin
        );
        const ruleId = await allocateDnrSessionRule(downloadUrl, itemPageUrl, itemPageOrigin);
        if (typeof ruleId === "number") {
          item.dnrRuleId = ruleId;
        }
      }

      let claimedFallbackTask = null;
      try {
        const downloadId = await startChromeDownload(
          {
            url: downloadUrl,
            filename: resolvedFilename,
            conflictAction: "uniquify",
            saveAs: false
          },
          {
            filename: resolvedFilename,
            needsMimeExt: resolvedNeedsMimeExt,
            kind: item.kind || ""
          }
        );

        item.downloadId = downloadId;
        item.status = "downloading";
        item.error = null;
        if (transientPayloads.size > 0) {
          refreshAllTransientTimers();
        }
      } catch (err) {
        const errCode = errMsg(err) || "download-failed";
        const target = canAttemptFrameFallback(item, q);
        if (target && isForbiddenOrHotlinkError(errCode)) {
          claimedFallbackTask = claimItemForFallback(q, item, target, errCode);
          ensureWatchdogAlarm();
        } else {
          if (typeof item.dnrRuleId === "number") {
            await removeDnrSessionRules([item.dnrRuleId]);
            item.dnrRuleId = null;
          }
          if (item.offscreenTokenId || item.offscreenObjectUrl || item.opfsFileName) {
            await revokeOffscreenEntry(
              item.offscreenTokenId,
              item.offscreenObjectUrl,
              item.opfsFileName
            );
            item.offscreenTokenId = null;
            item.offscreenObjectUrl = null;
            item.opfsFileName = null;
          }
          item.status = "error";
          item.error = errCode;
        }
      }

      if (typeof item.url === "string" && item.url.startsWith("data:") && item.url.length > 512) {
        item.url = "";
      }

      q.updatedAt = Date.now();
      recountQueue(q);

      if (q.pending === 0 && q.downloading === 0) {
        q.status = "completed";
        await writeQueueToStorage(q);
        await clearWatchdogAlarm();
        return {
          done: true,
          dispatched: item.status === "downloading" && !claimedFallbackTask,
          fallbackTask: claimedFallbackTask
        };
      }

      await writeQueueToStorage(q);
      return {
        done: q.pending === 0,
        dispatched: item.status === "downloading" && !claimedFallbackTask,
        fallbackTask: claimedFallbackTask
      };
    });

    if (step.mseTask) {
      launchMseFinalizeTask(step.mseTask);
    }
    if (step.streamTask) {
      launchStreamDownloadTask(step.streamTask);
    }
    if (step.fallbackTask) {
      scheduleFrameFallbackTasks([step.fallbackTask]);
    }
    if (step.done) {
      break;
    }
    didDispatchPrev = Boolean(step.dispatched);
  }
}

function resolveMuxedExt(rawExt, rawMime, fallbackExt) {
  const cleaned =
    typeof rawExt === "string" ? rawExt.trim().replace(/^\.+/, "").toLowerCase() : "";
  if (cleaned && /^[a-z0-9]{1,8}$/.test(cleaned)) {
    return cleaned;
  }
  return extFromMime(rawMime) || fallbackExt || "mp4";
}

function launchStreamDownloadTask(task) {
  executeStreamDownloadTask(task).catch(() => {});
}

async function executeStreamDownloadTask(task) {
  let res = null;
  try {
    const ready = await ensureOffscreenDocument();
    if (!ready) {
      res = { ok: false, error: "OFFSCREEN_UNAVAILABLE" };
    } else {
      res = await sendToOffscreen({
        type: "OFFSCREEN_DOWNLOAD_STREAM",
        streamJobId: task.streamJobId,
        url: task.url,
        streamType: task.streamType || undefined,
        variantUrl: task.variantUrl || undefined,
        audioUrl: task.audioUrl || undefined
      });
    }
  } catch (err) {
    res = { ok: false, error: errMsg(err) || "STREAM_DOWNLOAD_FAILED" };
  } finally {
    if (Array.isArray(task.streamDnrRuleIds) && task.streamDnrRuleIds.length > 0) {
      await removeDnrSessionRules(task.streamDnrRuleIds);
    }
    if (task && task.key) {
      inMemoryStreamKeys.delete(task.key);
    }
  }

  await commitStreamDownloadResult(task, res);
}

async function commitStreamDownloadResult(task, res) {
  let orphanTokenId = null;
  let orphanObjectUrl = null;
  let orphanOpfs = null;

  await enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || q.jobId !== task.jobId || !Array.isArray(q.items)) {
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
      }
      return;
    }

    const it =
      q.items.find((entry) => entry && entry.seqNum === task.seqNum && entry.id === task.itemId) ||
      q.items.find((entry) => entry && entry.seqNum === task.seqNum);
    if (!it) {
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
      }
      return;
    }

    it.streamDnrRuleIds = [];
    it.streamInFlight = false;

    if (q.status !== "running" || it.error === "cancelled") {
      if (it.status === "downloading") {
        it.status = "error";
        it.error = it.error || "cancelled";
      }
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
      }
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      return;
    }

    if (!res || !res.ok || typeof res.objectUrl !== "string" || !res.objectUrl) {
      it.status = "error";
      it.error =
        (res && (res.drmProtected || res.error === "DRM_PROTECTED"))
          ? "DRM_PROTECTED"
          : (res && typeof res.error === "string" && res.error) || "STREAM_DOWNLOAD_FAILED";
      it.streamProgress = null;
      q.updatedAt = Date.now();
      recountQueue(q);
      if (q.pending === 0 && q.downloading === 0) {
        q.status = "completed";
        await writeQueueToStorage(q);
        await clearWatchdogAlarm();
      } else {
        await writeQueueToStorage(q);
      }
      return;
    }

    const tokenId =
      typeof res.tokenId === "string" && res.tokenId ? res.tokenId : "strm_" + task.streamJobId;
    const finalExt = resolveMuxedExt(res.ext, res.mime, "mp4");
    const opfsFileName = typeof res.opfsFileName === "string" ? res.opfsFileName : null;

    offscreenResources.set(tokenId, {
      objectUrl: res.objectUrl,
      mime: res.mime || "video/mp4",
      ext: finalExt,
      byteLength: Number(res.byteLength) || 0,
      opfsFileName
    });

    it.filename = replaceTrailingExt(it.filename, finalExt);
    it.initialExt = finalExt;
    it.needsMimeExt = false;
    it.offscreenTokenId = tokenId;
    it.offscreenObjectUrl = res.objectUrl;
    it.opfsFileName = opfsFileName;
    it.streamProgress = {
      percent: 100,
      fetchedSegments: Number(res.totalSegments) || 0,
      totalSegments: Number(res.totalSegments) || 0,
      bytesWritten: Number(res.byteLength) || 0,
      phase: "saving"
    };

    try {
      const downloadId = await startChromeDownload(
        {
          url: res.objectUrl,
          filename: it.filename,
          conflictAction: "uniquify",
          saveAs: false
        },
        {
          filename: it.filename,
          needsMimeExt: false,
          kind: it.kind || "video"
        }
      );
      it.downloadId = downloadId;
      it.status = "downloading";
      it.error = null;
    } catch (err) {
      orphanTokenId = tokenId;
      orphanObjectUrl = res.objectUrl;
      orphanOpfs = opfsFileName;
      it.offscreenTokenId = null;
      it.offscreenObjectUrl = null;
      it.opfsFileName = null;
      it.status = "error";
      it.error = errMsg(err) || "download-failed";
    }

    q.updatedAt = Date.now();
    recountQueue(q);
    if (q.pending === 0 && q.downloading === 0) {
      q.status = "completed";
      await writeQueueToStorage(q);
      await clearWatchdogAlarm();
    } else {
      await writeQueueToStorage(q);
    }
  });

  if (orphanTokenId || orphanObjectUrl || orphanOpfs) {
    await revokeOffscreenEntry(orphanTokenId, orphanObjectUrl, orphanOpfs);
  }
}

function launchMseFinalizeTask(task) {
  executeMseFinalizeTask(task).catch(() => {});
}

async function executeMseFinalizeTask(task) {
  let res = null;
  try {
    const ready = await ensureOffscreenDocument();
    if (!ready) {
      res = { ok: false, error: "OFFSCREEN_UNAVAILABLE" };
    } else {
      res = await sendToOffscreen({
        type: "OFFSCREEN_MSE_FINALIZE",
        captureId: task.captureId
      });
    }
  } catch (err) {
    res = { ok: false, error: errMsg(err) || "MSE_FINALIZE_FAILED" };
  } finally {
    if (task && task.key) {
      inMemoryStreamKeys.delete(task.key);
    }
  }

  await commitMseFinalizeResult(task, res);
}

async function commitMseFinalizeResult(task, res) {
  let orphanTokenId = null;
  let orphanObjectUrl = null;
  let orphanOpfs = null;
  let orphanAudioTokenId = null;
  let orphanAudioObjectUrl = null;
  let orphanAudioOpfs = null;
  let shouldKickPump = false;

  const captureOrphanCompanion = () => {
    if (res && res.ok && res.companionAudio && typeof res.companionAudio === "object") {
      orphanAudioTokenId =
        typeof res.companionAudio.tokenId === "string" && res.companionAudio.tokenId
          ? res.companionAudio.tokenId
          : null;
      orphanAudioObjectUrl =
        typeof res.companionAudio.objectUrl === "string" && res.companionAudio.objectUrl
          ? res.companionAudio.objectUrl
          : null;
      orphanAudioOpfs =
        typeof res.companionAudio.opfsFileName === "string" && res.companionAudio.opfsFileName
          ? res.companionAudio.opfsFileName
          : null;
    }
  };

  await enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || q.jobId !== task.jobId || !Array.isArray(q.items)) {
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
        captureOrphanCompanion();
      }
      return;
    }

    const it =
      q.items.find((entry) => entry && entry.seqNum === task.seqNum && entry.id === task.itemId) ||
      q.items.find((entry) => entry && entry.seqNum === task.seqNum);
    if (!it) {
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
        captureOrphanCompanion();
      }
      return;
    }

    it.mseInFlight = false;
    it.streamInFlight = false;

    if (q.status !== "running" || it.error === "cancelled") {
      if (it.status === "downloading") {
        it.status = "error";
        it.error = it.error || "cancelled";
      }
      if (res && res.ok) {
        orphanTokenId = res.tokenId || null;
        orphanObjectUrl = res.objectUrl || null;
        orphanOpfs = res.opfsFileName || null;
        captureOrphanCompanion();
      }
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      return;
    }

    if (!res || !res.ok || typeof res.objectUrl !== "string" || !res.objectUrl) {
      it.status = "error";
      it.error =
        (res && (res.drmProtected || res.error === "DRM_PROTECTED"))
          ? "DRM_PROTECTED"
          : (res && typeof res.error === "string" && res.error) || "MSE_FINALIZE_FAILED";
      q.updatedAt = Date.now();
      recountQueue(q);
      if (q.pending === 0 && q.downloading === 0) {
        q.status = "completed";
        await writeQueueToStorage(q);
        await clearWatchdogAlarm();
      } else {
        await writeQueueToStorage(q);
      }
      return;
    }

    const tokenId =
      typeof res.tokenId === "string" && res.tokenId ? res.tokenId : "mse_" + task.captureId;
    const finalExt = resolveMuxedExt(res.ext, res.mime, "mp4");
    const opfsFileName = typeof res.opfsFileName === "string" ? res.opfsFileName : null;
    const origFilename = it.filename;
    const hasCompanionAudio = Boolean(
      res.splitTracks &&
        res.companionAudio &&
        typeof res.companionAudio === "object" &&
        typeof res.companionAudio.objectUrl === "string" &&
        res.companionAudio.objectUrl
    );

    offscreenResources.set(tokenId, {
      objectUrl: res.objectUrl,
      mime: res.mime || "video/mp4",
      ext: finalExt,
      byteLength: Number(res.byteLength) || 0,
      opfsFileName
    });

    it.filename = hasCompanionAudio
      ? addSuffixBeforeExt(replaceTrailingExt(origFilename, finalExt), "_video")
      : replaceTrailingExt(origFilename, finalExt);
    it.initialExt = finalExt;
    it.needsMimeExt = false;
    it.splitTracks = hasCompanionAudio;
    it.offscreenTokenId = tokenId;
    it.offscreenObjectUrl = res.objectUrl;
    it.opfsFileName = opfsFileName;

    try {
      const downloadId = await startChromeDownload(
        {
          url: res.objectUrl,
          filename: it.filename,
          conflictAction: "uniquify",
          saveAs: false
        },
        {
          filename: it.filename,
          needsMimeExt: false,
          kind: it.kind || "video"
        }
      );
      it.downloadId = downloadId;
      it.status = "downloading";
      it.error = null;

      if (hasCompanionAudio) {
        const audioRes = res.companionAudio;
        const audioTokenId =
          typeof audioRes.tokenId === "string" && audioRes.tokenId
            ? audioRes.tokenId
            : "mse_aud_" + task.captureId;
        const audioExt = resolveMuxedExt(audioRes.ext, audioRes.mime, "m4a");
        const audioOpfs =
          typeof audioRes.opfsFileName === "string" && audioRes.opfsFileName
            ? audioRes.opfsFileName
            : null;

        offscreenResources.set(audioTokenId, {
          objectUrl: audioRes.objectUrl,
          mime: audioRes.mime || "audio/mp4",
          ext: audioExt,
          byteLength: Number(audioRes.byteLength) || 0,
          opfsFileName: audioOpfs
        });

        const companionItem = {
          id: String(it.id) + "_audio",
          seqNum: it.seqNum,
          url: OFFSCREEN_PREFIX + audioTokenId,
          baseName: (it.baseName || "media_item") + "_audio",
          initialExt: audioExt,
          needsMimeExt: false,
          kind: "audio",
          filename: addSuffixBeforeExt(replaceTrailingExt(origFilename, audioExt), "_audio"),
          status: "pending",
          downloadId: null,
          error: null,
          tabId: it.tabId,
          frameId: it.frameId,
          localId: null,
          mime: audioRes.mime || "audio/mp4",
          pageUrl: it.pageUrl || "",
          pageOrigin: it.pageOrigin || "",
          dnrRuleId: null,
          streamDnrRuleIds: [],
          offscreenTokenId: audioTokenId,
          offscreenObjectUrl: audioRes.objectUrl,
          opfsFileName: audioOpfs,
          streamType: null,
          variantUrl: null,
          audioUrl: null,
          downloadRawManifest: false,
          captureId: null,
          streamJobId: null,
          streamInFlight: false,
          mseInFlight: false,
          streamProgress: null,
          splitTracks: true,
          isCompanionAudio: true,
          fallbackAttempted: true,
          fallbackInFlight: false,
          fallbackRecovered: false,
          fallbackSwRetried: false,
          prevError: null
        };

        const insertIdx = q.items.indexOf(it);
        if (insertIdx !== -1) {
          q.items.splice(insertIdx + 1, 0, companionItem);
        } else {
          q.items.push(companionItem);
        }
        q.status = "running";
        ensureWatchdogAlarm();
        shouldKickPump = true;
      }
    } catch (err) {
      orphanTokenId = tokenId;
      orphanObjectUrl = res.objectUrl;
      orphanOpfs = opfsFileName;
      if (hasCompanionAudio) {
        captureOrphanCompanion();
      }
      it.offscreenTokenId = null;
      it.offscreenObjectUrl = null;
      it.opfsFileName = null;
      it.splitTracks = false;
      it.status = "error";
      it.error = errMsg(err) || "download-failed";
    }

    q.updatedAt = Date.now();
    recountQueue(q);
    if (q.pending === 0 && q.downloading === 0) {
      q.status = "completed";
      await writeQueueToStorage(q);
      await clearWatchdogAlarm();
    } else {
      await writeQueueToStorage(q);
    }
  });

  if (orphanTokenId || orphanObjectUrl || orphanOpfs) {
    await revokeOffscreenEntry(orphanTokenId, orphanObjectUrl, orphanOpfs);
  }
  if (orphanAudioTokenId || orphanAudioObjectUrl || orphanAudioOpfs) {
    await revokeOffscreenEntry(orphanAudioTokenId, orphanAudioObjectUrl, orphanAudioOpfs);
  }
  if (shouldKickPump) {
    kickPump(true);
  }
}

function kickPump(delayFirst) {
  if (isPumping) {
    pumpPendingRestart = true;
    if (delayFirst) {
      pumpPendingDelayFirst = true;
    }
    return;
  }
  isPumping = true;
  pumpQueue(Boolean(delayFirst))
    .catch(() => {})
    .finally(() => {
      isPumping = false;
      if (pumpPendingRestart) {
        const nextDelayFirst = pumpPendingDelayFirst;
        pumpPendingRestart = false;
        pumpPendingDelayFirst = false;
        kickPump(nextDelayFirst);
      }
    });
}

function resolveDeterminingFilename(entry, downloadItemOrMime) {
  let finalFilename = entry.filename;
  if (entry.needsMimeExt) {
    const isObj = downloadItemOrMime && typeof downloadItemOrMime === "object";
    const rawMime = isObj ? downloadItemOrMime.mime : downloadItemOrMime;
    const redirectUrl = isObj ? downloadItemOrMime.finalUrl || downloadItemOrMime.url : "";
    const suggestedLeaf =
      isObj && typeof downloadItemOrMime.filename === "string" ? downloadItemOrMime.filename : "";
    const leafExtMatch = suggestedLeaf.match(/\.([a-zA-Z0-9]{1,8})$/);
    const leafExtCandidate = leafExtMatch ? leafExtMatch[1].toLowerCase() : "";
    const filenameExt =
      leafExtCandidate && leafExtCandidate !== "bin" && ALLOWED_EXTS.has(leafExtCandidate)
        ? leafExtCandidate
        : "";

    const chosenExt =
      extFromMime(rawMime) ||
      extFromUrlPathname(redirectUrl) ||
      filenameExt ||
      KIND_FALLBACK_EXT[entry.kind] ||
      "bin";
    finalFilename = replaceTrailingExt(finalFilename, chosenExt);
  }
  return finalFilename;
}

function buildSafeFallbackFilename(downloadItem) {
  const raw = downloadItem && typeof downloadItem.filename === "string" ? downloadItem.filename : "";
  const leafRaw = raw.split(/[\\/]/).pop() || "";
  const extMatch = leafRaw.match(/\.([a-zA-Z0-9]{1,8})$/);
  const stemRaw = extMatch ? leafRaw.slice(0, -extMatch[0].length) : leafRaw;
  const safeStem = sanitizeSegment(stemRaw, 80, "media_item");
  const mimeExt = extFromMime(downloadItem && downloadItem.mime);
  const redirectExt = extFromUrlPathname(
    downloadItem && (downloadItem.finalUrl || downloadItem.url)
  );
  const candidateExt = extMatch ? extMatch[1].toLowerCase() : "";
  const ext =
    mimeExt ||
    redirectExt ||
    (candidateExt && candidateExt !== "bin" && ALLOWED_EXTS.has(candidateExt) ? candidateExt : "bin");
  return "media_sieve/" + safeStem + "." + ext;
}

async function recoverQueueState(isStartup) {
  let shouldPump = false;
  const fallbackTasksToSchedule = [];
  const retainedRuleIds = new Set();
  const keepOpfsFiles = [];

  await enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || !Array.isArray(q.items) || q.items.length === 0) {
      if (q && q.status === "running") {
        q.status = "completed";
        q.updatedAt = Date.now();
        await writeQueueToStorage(q);
      }
      await sweepOrphanDnrRules(retainedRuleIds);
      await revokeAllOffscreenEntries();
      if (isStartup && hasOffscreenSupport()) {
        await ensureOffscreenDocument();
      }
      await sweepOrphanOpfsFiles([]);
      await clearWatchdogAlarm();
      return;
    }

    if (q.mode === "zip") {
      if (q.status === "running") {
        if (q.zipPhase === "packing") {
          const offscreenActive = await hasActiveOffscreenDocument();
          const statusRes = offscreenActive
            ? await sendToOffscreen({ type: "OFFSCREEN_ZIP_STATUS", jobId: q.jobId })
            : { ok: false };
          if (
            statusRes &&
            statusRes.ok &&
            statusRes.phase === "ready" &&
            statusRes.completedResult
          ) {
            await finalizeZipJobResult(q, statusRes.completedResult);
            if (q.status === "running" && q.zipPhase === "saving") {
              if (q.zipOpfsFileName) keepOpfsFiles.push(q.zipOpfsFileName);
              if (q.jobId) keepOpfsFiles.push("ms_zip_" + q.jobId + ".zip");
            }
          } else if (statusRes && statusRes.ok && statusRes.active) {
            if (Array.isArray(q.zipDnrRuleIds)) {
              for (let j = 0; j < q.zipDnrRuleIds.length; j += 1) {
                retainedRuleIds.add(q.zipDnrRuleIds[j]);
              }
            }
            if (q.jobId) {
              keepOpfsFiles.push("ms_zip_" + q.jobId + ".part");
              keepOpfsFiles.push("ms_zip_" + q.jobId + ".zip");
            }
            for (let i = 0; i < q.items.length; i += 1) {
              const it = q.items[i];
              if (it && it.opfsFileName) keepOpfsFiles.push(it.opfsFileName);
            }
            ensureWatchdogAlarm();
          } else {
            if (Array.isArray(q.zipDnrRuleIds) && q.zipDnrRuleIds.length > 0) {
              await removeDnrSessionRules(q.zipDnrRuleIds);
              q.zipDnrRuleIds = [];
            }
            for (let i = 0; i < q.items.length; i += 1) {
              const it = q.items[i];
              if (!it) continue;
              if (it.status !== "done" && it.status !== "error") {
                it.status = "error";
                it.error = "transient-expired";
              }
              it.offscreenTokenId = null;
              it.offscreenObjectUrl = null;
              it.opfsFileName = null;
              it.dnrRuleId = null;
            }
            q.zipPhase = "error";
            q.status = "completed";
            q.updatedAt = Date.now();
            recountQueue(q);
            await writeQueueToStorage(q);
            await clearWatchdogAlarm();
          }
        } else if (q.zipPhase === "saving") {
          let dl = null;
          if (typeof q.zipDownloadId === "number" && Number.isFinite(q.zipDownloadId)) {
            try {
              const results = await callChrome(
                chrome.downloads.search.bind(chrome.downloads),
                { id: q.zipDownloadId }
              );
              if (Array.isArray(results) && results.length > 0) {
                dl = results[0];
              }
            } catch (_) {
              dl = null;
            }
          }
          const offscreenActive = await hasActiveOffscreenDocument();
          const statusRes = offscreenActive
            ? await sendToOffscreen({
                type: "OFFSCREEN_ZIP_STATUS",
                jobId: q.jobId,
                tokenId: q.zipOffscreenTokenId || undefined
              })
            : { ok: false, hasBlob: false };
          const hasBlob = Boolean(statusRes && statusRes.ok && statusRes.hasBlob);

          if (dl && dl.state === "complete") {
            await revokeOffscreenEntry(
              q.zipOffscreenTokenId,
              q.zipOffscreenObjectUrl,
              q.zipOpfsFileName
            );
            q.zipOffscreenTokenId = null;
            q.zipOffscreenObjectUrl = null;
            q.zipOpfsFileName = null;
            if (Array.isArray(q.zipDnrRuleIds) && q.zipDnrRuleIds.length > 0) {
              await removeDnrSessionRules(q.zipDnrRuleIds);
              q.zipDnrRuleIds = [];
            }
            q.zipPhase = "done";
            q.status = "completed";
            q.updatedAt = Date.now();
            recountQueue(q);
            await writeQueueToStorage(q);
            await clearWatchdogAlarm();
          } else if (dl && dl.state === "in_progress" && hasBlob) {
            if (q.zipOffscreenTokenId && q.zipOffscreenObjectUrl) {
              offscreenResources.set(q.zipOffscreenTokenId, {
                objectUrl: q.zipOffscreenObjectUrl,
                mime: "application/zip",
                ext: "zip",
                byteLength: Number(q.zipBytesWritten) || 0,
                opfsFileName: q.zipOpfsFileName || null
              });
            }
            if (q.zipOpfsFileName) keepOpfsFiles.push(q.zipOpfsFileName);
            if (q.jobId) keepOpfsFiles.push("ms_zip_" + q.jobId + ".zip");
            ensureWatchdogAlarm();
          } else {
            const errCode =
              dl && dl.state === "interrupted"
                ? dl.error || "interrupted"
                : dl && dl.state === "in_progress" && !hasBlob
                  ? "transient-expired"
                  : "missing-download";
            await revokeOffscreenEntry(
              q.zipOffscreenTokenId,
              q.zipOffscreenObjectUrl,
              q.zipOpfsFileName
            );
            q.zipOffscreenTokenId = null;
            q.zipOffscreenObjectUrl = null;
            q.zipOpfsFileName = null;
            if (Array.isArray(q.zipDnrRuleIds) && q.zipDnrRuleIds.length > 0) {
              await removeDnrSessionRules(q.zipDnrRuleIds);
              q.zipDnrRuleIds = [];
            }
            for (let i = 0; i < q.items.length; i += 1) {
              const it = q.items[i];
              if (!it) continue;
              if (errCode === "USER_CANCELED") {
                it.status = "error";
                it.error = "USER_CANCELED";
              } else if (it.status !== "done" && it.status !== "error") {
                it.status = "error";
                it.error = errCode;
              }
            }
            q.zipPhase = "error";
            q.status = "completed";
            q.updatedAt = Date.now();
            recountQueue(q);
            await writeQueueToStorage(q);
            await clearWatchdogAlarm();
          }
        }
      } else {
        await clearWatchdogAlarm();
      }

      await sweepOrphanDnrRules(retainedRuleIds);
      if (q.status !== "running") {
        await revokeAllOffscreenEntries();
      }
      if (isStartup && hasOffscreenSupport()) {
        await ensureOffscreenDocument();
      }
      await sweepOrphanOpfsFiles(keepOpfsFiles);
      return;
    }

    let modified = false;
    for (let i = 0; i < q.items.length; i += 1) {
      const it = q.items[i];
      if (!it) continue;

      if (
        it.status === "pending" &&
        typeof it.url === "string" &&
        it.url.startsWith(OFFSCREEN_PREFIX)
      ) {
        const tokenId = it.url.slice(OFFSCREEN_PREFIX.length);
        if (!offscreenResources.has(tokenId)) {
          it.status = "error";
          it.error = "transient-expired";
          it.offscreenTokenId = null;
          it.offscreenObjectUrl = null;
          it.opfsFileName = null;
          it.dnrRuleId = null;
          modified = true;
        } else if (it.opfsFileName) {
          keepOpfsFiles.push(it.opfsFileName);
        }
        continue;
      }

      if (it.status !== "downloading") continue;

      if (it.streamInFlight === true || it.mseInFlight === true) {
        const streamKey = makeFallbackTaskKey(q.jobId, it.seqNum, it.id);
        if (inMemoryStreamKeys.has(streamKey)) {
          if (Array.isArray(it.streamDnrRuleIds)) {
            for (let j = 0; j < it.streamDnrRuleIds.length; j += 1) {
              retainedRuleIds.add(it.streamDnrRuleIds[j]);
            }
          }
          if (it.opfsFileName) keepOpfsFiles.push(it.opfsFileName);
          if (it.streamJobId) keepOpfsFiles.push("ms_stream_" + it.streamJobId + ".part");
          if (it.captureId) {
            keepOpfsFiles.push("ms_mse_" + it.captureId + ".part");
            keepOpfsFiles.push("ms_mse_" + it.captureId + "_audio.part");
          }
          continue;
        }
        it.streamInFlight = false;
        it.mseInFlight = false;
        it.streamDnrRuleIds = [];
        it.status = "error";
        it.error = "transient-expired";
        it.offscreenTokenId = null;
        it.offscreenObjectUrl = null;
        it.opfsFileName = null;
        it.dnrRuleId = null;
        modified = true;
        continue;
      }

      if (it.fallbackInFlight === true) {
        const key = makeFallbackTaskKey(q.jobId, it.seqNum, it.id);
        if (inMemoryFallbackKeys.has(key)) {
          if (typeof it.dnrRuleId === "number") retainedRuleIds.add(it.dnrRuleId);
          continue;
        }
        const canRetryInSw =
          !it.fallbackSwRetried &&
          typeof it.url === "string" &&
          /^https?:\/\//i.test(it.url);
        const tabId =
          typeof it.tabId === "number" && Number.isFinite(it.tabId)
            ? it.tabId
            : typeof q.sourceTabId === "number" && Number.isFinite(q.sourceTabId)
              ? q.sourceTabId
              : null;
        const pageUrl = normalizeHttpUrl(it.pageUrl) || normalizeHttpUrl(q.pageUrl);
        const pageOrigin = extractHttpOrigin(pageUrl, it.pageOrigin || q.pageOrigin);
        if (canRetryInSw && (tabId !== null || (Boolean(pageUrl) && hasOffscreenSupport()))) {
          it.fallbackSwRetried = true;
          modified = true;
          if (typeof it.dnrRuleId === "number") retainedRuleIds.add(it.dnrRuleId);
          const frameId =
            typeof it.frameId === "number" && Number.isFinite(it.frameId) ? it.frameId : 0;
          fallbackTasksToSchedule.push(
            createFallbackTaskDescriptor(
              q,
              it,
              { tabId, frameId, url: it.url, pageUrl, pageOrigin },
              it.prevError || "SERVER_FORBIDDEN"
            )
          );
        } else {
          it.fallbackInFlight = false;
          it.status = "error";
          it.error = it.prevError || "SERVER_FORBIDDEN";
          it.dnrRuleId = null;
          modified = true;
        }
        continue;
      }

      const isOrphanedOffscreenItem =
        (typeof it.url === "string" &&
          (it.url.startsWith(OFFSCREEN_PREFIX) || it.url.startsWith("blob:chrome-extension://"))) ||
        Boolean(it.offscreenTokenId);
      const hasLiveOffscreen =
        Boolean(it.offscreenTokenId) && offscreenResources.has(it.offscreenTokenId);

      if (typeof it.downloadId !== "number" || !Number.isFinite(it.downloadId)) {
        it.status = "error";
        it.error = isOrphanedOffscreenItem ? "transient-expired" : "missing-download-id";
        it.offscreenTokenId = null;
        it.offscreenObjectUrl = null;
        it.opfsFileName = null;
        it.dnrRuleId = null;
        modified = true;
        continue;
      }

      try {
        const results = await callChrome(
          chrome.downloads.search.bind(chrome.downloads),
          { id: it.downloadId }
        );
        if (!Array.isArray(results) || results.length === 0) {
          it.status = "error";
          it.error =
            isOrphanedOffscreenItem && !hasLiveOffscreen
              ? "transient-expired"
              : "missing-download";
          it.offscreenTokenId = null;
          it.offscreenObjectUrl = null;
          it.opfsFileName = null;
          it.dnrRuleId = null;
          modified = true;
        } else {
          const dl = results[0];
          if (dl.state === "complete") {
            it.status = "done";
            it.error = null;
            it.dnrRuleId = null;
            if (it.offscreenTokenId || it.offscreenObjectUrl || it.opfsFileName) {
              await revokeOffscreenEntry(
                it.offscreenTokenId,
                it.offscreenObjectUrl,
                it.opfsFileName
              );
              it.offscreenTokenId = null;
              it.offscreenObjectUrl = null;
              it.opfsFileName = null;
            }
            modified = true;
          } else if (dl.state === "interrupted") {
            const errCode = dl.error || "interrupted";
            const target = q.status === "running" ? canAttemptFrameFallback(it, q) : null;
            if (target && isForbiddenOrHotlinkError(errCode)) {
              if (typeof it.dnrRuleId === "number") retainedRuleIds.add(it.dnrRuleId);
              fallbackTasksToSchedule.push(claimItemForFallback(q, it, target, errCode));
              modified = true;
            } else {
              it.status = "error";
              it.error =
                isOrphanedOffscreenItem && !hasLiveOffscreen ? "transient-expired" : errCode;
              it.dnrRuleId = null;
              if (it.offscreenTokenId || it.offscreenObjectUrl || it.opfsFileName) {
                await revokeOffscreenEntry(
                  it.offscreenTokenId,
                  it.offscreenObjectUrl,
                  it.opfsFileName
                );
                it.offscreenTokenId = null;
                it.offscreenObjectUrl = null;
                it.opfsFileName = null;
              }
              modified = true;
            }
          } else {
            if (isOrphanedOffscreenItem && !hasLiveOffscreen) {
              it.status = "error";
              it.error = "transient-expired";
              it.offscreenTokenId = null;
              it.offscreenObjectUrl = null;
              it.opfsFileName = null;
              it.dnrRuleId = null;
              modified = true;
            } else {
              if (typeof it.dnrRuleId === "number") {
                retainedRuleIds.add(it.dnrRuleId);
              }
              if (it.opfsFileName) {
                keepOpfsFiles.push(it.opfsFileName);
              }
            }
          }
        }
      } catch (err) {
        it.status = "error";
        it.error =
          isOrphanedOffscreenItem && !hasLiveOffscreen
            ? "transient-expired"
            : errMsg(err) || "search-failed";
        it.offscreenTokenId = null;
        it.offscreenObjectUrl = null;
        it.opfsFileName = null;
        it.dnrRuleId = null;
        modified = true;
      }
    }

    await sweepOrphanDnrRules(retainedRuleIds);
    recountQueue(q);

    if (q.pending === 0 && q.downloading === 0) {
      if (q.status !== "completed" || modified) {
        q.status = "completed";
        q.updatedAt = Date.now();
        await writeQueueToStorage(q);
      }
      await revokeAllOffscreenEntries();
      if (isStartup && hasOffscreenSupport()) {
        await ensureOffscreenDocument();
      }
      await sweepOrphanOpfsFiles(keepOpfsFiles);
      await clearWatchdogAlarm();
    } else {
      if (modified) {
        q.updatedAt = Date.now();
        await writeQueueToStorage(q);
      }
      if (isStartup && hasOffscreenSupport()) {
        await ensureOffscreenDocument();
      }
      await sweepOrphanOpfsFiles(keepOpfsFiles);
      if (q.status === "running") {
        ensureWatchdogAlarm();
        if (q.pending > 0) {
          shouldPump = true;
        }
      }
    }
  });

  await reconcileMseRegisteredScripts(Boolean(isStartup)).catch(() => {});

  if (fallbackTasksToSchedule.length > 0) {
    scheduleFrameFallbackTasks(fallbackTasksToSchedule);
  }
  if (shouldPump) {
    kickPump();
  }
}

function ensureQueueRecovery(isStartup) {
  return recoverQueueState(Boolean(isStartup)).catch(() => {});
}

async function handleDownloadChanged(delta) {
  if (!delta || typeof delta.id !== "number" || !delta.state) {
    return;
  }
  const nextState = delta.state.current;
  if (nextState !== "complete" && nextState !== "interrupted") {
    return;
  }

  let shouldKickPump = false;
  let claimedFallbackTask = null;

  await enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || !Array.isArray(q.items)) {
      return;
    }

    if (q.mode === "zip" && q.zipDownloadId === delta.id) {
      activeDownloadsById.delete(delta.id);
      await revokeOffscreenEntry(
        q.zipOffscreenTokenId,
        q.zipOffscreenObjectUrl,
        q.zipOpfsFileName
      );
      q.zipOffscreenTokenId = null;
      q.zipOffscreenObjectUrl = null;
      q.zipOpfsFileName = null;
      if (Array.isArray(q.zipDnrRuleIds) && q.zipDnrRuleIds.length > 0) {
        await removeDnrSessionRules(q.zipDnrRuleIds);
        q.zipDnrRuleIds = [];
      }
      if (nextState === "complete") {
        q.zipPhase = "done";
      } else {
        const errCode = (delta.error && delta.error.current) || "interrupted";
        q.zipPhase = "error";
        if (errCode === "USER_CANCELED") {
          for (let i = 0; i < q.items.length; i += 1) {
            const it = q.items[i];
            if (!it) continue;
            it.status = "error";
            it.error = "USER_CANCELED";
          }
        }
      }
      q.status = "completed";
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      await clearWatchdogAlarm();
      return;
    }

    const item = q.items.find((it) => it && it.downloadId === delta.id);
    if (!item) {
      return;
    }

    activeDownloadsById.delete(delta.id);

    if (nextState === "complete") {
      item.status = "done";
      item.error = null;
      if (typeof item.dnrRuleId === "number") {
        await removeDnrSessionRules([item.dnrRuleId]);
        item.dnrRuleId = null;
      }
      if (Array.isArray(item.streamDnrRuleIds) && item.streamDnrRuleIds.length > 0) {
        await removeDnrSessionRules(item.streamDnrRuleIds);
        item.streamDnrRuleIds = [];
      }
      if (item.offscreenTokenId || item.offscreenObjectUrl || item.opfsFileName) {
        await revokeOffscreenEntry(
          item.offscreenTokenId,
          item.offscreenObjectUrl,
          item.opfsFileName
        );
        item.offscreenTokenId = null;
        item.offscreenObjectUrl = null;
        item.opfsFileName = null;
      }
    } else {
      const errCode = (delta.error && delta.error.current) || "interrupted";
      const target = q.status === "running" ? canAttemptFrameFallback(item, q) : null;
      if (target && isForbiddenOrHotlinkError(errCode)) {
        claimedFallbackTask = claimItemForFallback(q, item, target, errCode);
      } else {
        if (typeof item.dnrRuleId === "number") {
          await removeDnrSessionRules([item.dnrRuleId]);
          item.dnrRuleId = null;
        }
        if (Array.isArray(item.streamDnrRuleIds) && item.streamDnrRuleIds.length > 0) {
          await removeDnrSessionRules(item.streamDnrRuleIds);
          item.streamDnrRuleIds = [];
        }
        if (item.offscreenTokenId || item.offscreenObjectUrl || item.opfsFileName) {
          await revokeOffscreenEntry(
            item.offscreenTokenId,
            item.offscreenObjectUrl,
            item.opfsFileName
          );
          item.offscreenTokenId = null;
          item.offscreenObjectUrl = null;
          item.opfsFileName = null;
        }
        item.status = "error";
        item.error = errCode;
      }
    }

    if (typeof item.url === "string" && item.url.startsWith("data:") && item.url.length > 512) {
      item.url = "";
    }

    q.updatedAt = Date.now();
    recountQueue(q);

    if (q.pending === 0 && q.downloading === 0) {
      q.status = "completed";
      await writeQueueToStorage(q);
      await clearWatchdogAlarm();
    } else {
      await writeQueueToStorage(q);
      if (claimedFallbackTask) {
        ensureWatchdogAlarm();
      }
      if (q.status === "running" && q.pending > 0) {
        shouldKickPump = true;
      }
    }
  });

  if (claimedFallbackTask) {
    scheduleFrameFallbackTasks([claimedFallbackTask]);
  }
  if (shouldKickPump) {
    kickPump();
  }
}

function parseContentDispositionFilename(headerVal) {
  if (typeof headerVal !== "string" || !headerVal) return "";
  const extMatch = headerVal.match(/filename\*\s*=\s*(?:UTF-8|utf-8)''([^;\r\n]+)/i);
  if (extMatch) {
    try {
      return decodeURIComponent(extMatch[1].trim().replace(/^["']|["']$/g, ""));
    } catch (_) {
      return extMatch[1].trim().replace(/^["']|["']$/g, "");
    }
  }
  const quotedMatch = headerVal.match(/filename\s*=\s*"([^"\r\n]+)"/i);
  if (quotedMatch) return quotedMatch[1].trim();
  const bareMatch = headerVal.match(/filename\s*=\s*([^;\r\n]+)/i);
  if (bareMatch) return bareMatch[1].trim().replace(/^["']|["']$/g, "");
  return "";
}

function extractRawUrlExt(rawUrl) {
  if (typeof rawUrl !== "string" || !rawUrl) return "";
  try {
    const parsed = new URL(rawUrl);
    const segments = parsed.pathname.split("/").filter(Boolean);
    if (segments.length === 0) return "";
    const last = segments[segments.length - 1];
    const match = last.match(/\.([a-zA-Z0-9]{1,8})$/);
    return match ? match[1].toLowerCase() : "";
  } catch (_) {
    return "";
  }
}

function classifySniffedResponse(details) {
  const headers = Array.isArray(details && details.responseHeaders) ? details.responseHeaders : [];
  let contentType = "";
  let contentLength = NaN;
  let contentDisposition = "";

  for (let i = 0; i < headers.length; i += 1) {
    const h = headers[i];
    if (!h || typeof h.name !== "string") continue;
    const name = h.name.toLowerCase();
    const val = typeof h.value === "string" ? h.value : "";
    if (name === "content-type" && val) {
      contentType = val.split(";")[0].trim().toLowerCase();
    } else if (name === "content-length" && val) {
      const parsedLen = parseInt(val.trim(), 10);
      if (Number.isFinite(parsedLen)) contentLength = parsedLen;
    } else if (name === "content-disposition" && val) {
      contentDisposition = val;
    }
  }

  const dispFilename = parseContentDispositionFilename(contentDisposition);
  const urlExt = extractRawUrlExt(details.url);
  const dispExtMatch = dispFilename.match(/\.([a-zA-Z0-9]{1,8})$/);
  const dispExt = dispExtMatch ? dispExtMatch[1].toLowerCase() : "";

  if (SEGMENT_EXTS.has(urlExt) || SEGMENT_EXTS.has(dispExt) || SEGMENT_MIMES.has(contentType)) {
    return null;
  }

  let kind = "";
  let ext = "";
  const tags = ["SNIFFED"];
  let reason = null;

  if (
    urlExt === "m3u8" ||
    dispExt === "m3u8" ||
    contentType === "application/vnd.apple.mpegurl" ||
    contentType === "application/x-mpegurl" ||
    contentType === "audio/mpegurl" ||
    contentType === "audio/x-mpegurl"
  ) {
    kind = "video";
    ext = "m3u8";
    tags.push("STREAM", "HLS");
    reason = "manifest-stream";
  } else if (urlExt === "mpd" || dispExt === "mpd" || contentType === "application/dash+xml") {
    kind = "video";
    ext = "mpd";
    tags.push("STREAM", "DASH");
    reason = "manifest-stream";
  } else if (contentType.startsWith("image/")) {
    if (Number.isFinite(contentLength) && contentLength > 0 && contentLength < 512) {
      return null;
    }
    kind = "image";
    ext =
      extFromMime(contentType) ||
      (IMAGE_EXTS.has(dispExt) ? dispExt : "") ||
      (IMAGE_EXTS.has(urlExt) ? urlExt : "");
  } else if (contentType.startsWith("video/")) {
    kind = "video";
    ext =
      extFromMime(contentType) ||
      (VIDEO_EXTS.has(dispExt) ? dispExt : "") ||
      (VIDEO_EXTS.has(urlExt) ? urlExt : "");
  } else if (contentType.startsWith("audio/")) {
    kind = "audio";
    ext =
      extFromMime(contentType) ||
      (AUDIO_EXTS.has(dispExt) ? dispExt : "") ||
      (AUDIO_EXTS.has(urlExt) ? urlExt : "");
  } else if (
    !contentType ||
    contentType === "application/octet-stream" ||
    contentType === "binary/octet-stream"
  ) {
    const candidateExt =
      (ALLOWED_EXTS.has(dispExt) ? dispExt : "") || (ALLOWED_EXTS.has(urlExt) ? urlExt : "");
    if (IMAGE_EXTS.has(candidateExt)) {
      if (Number.isFinite(contentLength) && contentLength > 0 && contentLength < 512) {
        return null;
      }
      kind = "image";
      ext = candidateExt;
    } else if (VIDEO_EXTS.has(candidateExt)) {
      kind = "video";
      ext = candidateExt;
    } else if (AUDIO_EXTS.has(candidateExt)) {
      kind = "audio";
      ext = candidateExt;
    } else {
      return null;
    }
  } else {
    return null;
  }

  const displayName =
    (dispFilename ? stripKnownTrailingExt(dispFilename) : "") ||
    extractNameFromUrl(details.url) ||
    "sniffed_media";

  return {
    localId: null,
    frameId: typeof details.frameId === "number" && details.frameId >= 0 ? details.frameId : 0,
    kind,
    sourceType: "sniffed",
    url: details.url,
    previewUrl: kind === "image" ? details.url : null,
    displayName,
    ext: ext || null,
    mime: contentType || null,
    byteLength: Number.isFinite(contentLength) && contentLength > 0 ? contentLength : null,
    width: null,
    height: null,
    tags,
    downloadable: true,
    reason,
    needsFrameExtract: false,
    dedupeKey: details.url
  };
}

function hasSessionStorage() {
  return (
    typeof chrome !== "undefined" &&
    chrome.storage &&
    chrome.storage.session &&
    typeof chrome.storage.session.get === "function" &&
    typeof chrome.storage.session.set === "function"
  );
}

async function ensureSniffHydrated() {
  if (sniffHydrated) return;
  sniffHydrated = true;
  if (!hasSessionStorage()) return;
  try {
    const data = await callChrome(
      chrome.storage.session.get.bind(chrome.storage.session),
      SNIFF_STORAGE_KEY
    );
    const saved = data && data[SNIFF_STORAGE_KEY];
    if (saved && typeof saved === "object") {
      const entries = Object.entries(saved)
        .map(([k, v]) => ({ tabId: Number(k), entry: v }))
        .filter((pair) => Number.isFinite(pair.tabId) && pair.entry && Array.isArray(pair.entry.items))
        .sort((a, b) => (Number(a.entry.updatedAt) || 0) - (Number(b.entry.updatedAt) || 0));

      for (let i = 0; i < entries.length; i += 1) {
        const pair = entries[i];
        sniffTabs.set(pair.tabId, {
          tabId: pair.tabId,
          updatedAt: Number(pair.entry.updatedAt) || 0,
          items: pair.entry.items.slice(-MAX_SNIFF_ITEMS_PER_TAB)
        });
      }
      while (sniffTabs.size > MAX_SNIFF_TABS) {
        const oldestKey = sniffTabs.keys().next().value;
        sniffTabs.delete(oldestKey);
      }
    }
  } catch (_) {
    // Ignore session hydration errors
  }
}

async function flushSniffToSession() {
  if (!hasSessionStorage()) return;
  const serialized = {};
  for (const [tabId, tabEntry] of sniffTabs.entries()) {
    serialized[String(tabId)] = {
      updatedAt: tabEntry.updatedAt,
      items: tabEntry.items
    };
  }
  try {
    await callChrome(chrome.storage.session.set.bind(chrome.storage.session), {
      [SNIFF_STORAGE_KEY]: serialized
    });
  } catch (_) {
    // Ignore session storage errors
  }
}

function enqueueSniff(fn) {
  sniffPendingOps += 1;
  const run = sniffQueue.then(async () => {
    await ensureSniffHydrated();
    return fn();
  });
  sniffQueue = run
    .catch(() => {})
    .finally(async () => {
      sniffPendingOps = Math.max(0, sniffPendingOps - 1);
      if (sniffPendingOps === 0 && sniffDirty) {
        sniffDirty = false;
        await flushSniffToSession();
      }
    });
  return run;
}

function handleWebRequestHeaders(details) {
  if (!details || typeof details.tabId !== "number" || details.tabId < 0) return;
  if (typeof details.url !== "string" || !/^https?:\/\//i.test(details.url)) return;
  if (typeof details.statusCode !== "number" || details.statusCode < 200 || details.statusCode > 399) {
    return;
  }

  const isMainFrame = details.type === "main_frame" && details.frameId === 0;
  const classified = classifySniffedResponse(details);
  if (!isMainFrame && !classified) {
    return;
  }

  enqueueSniff(() => {
    const tabId = details.tabId;
    if (isMainFrame) {
      sniffTabs.delete(tabId);
      sniffDirty = true;
    }
    if (!classified) return;

    let tabEntry = sniffTabs.get(tabId);
    if (!tabEntry) {
      tabEntry = { tabId, updatedAt: Date.now(), items: [] };
    } else {
      sniffTabs.delete(tabId);
      tabEntry.updatedAt = Date.now();
    }

    const existingIdx = tabEntry.items.findIndex((it) => it && it.url === classified.url);
    if (existingIdx !== -1) {
      tabEntry.items[existingIdx] = classified;
    } else {
      while (tabEntry.items.length >= MAX_SNIFF_ITEMS_PER_TAB) {
        tabEntry.items.shift();
      }
      tabEntry.items.push(classified);
    }

    sniffTabs.set(tabId, tabEntry);
    while (sniffTabs.size > MAX_SNIFF_TABS) {
      const oldestTabId = sniffTabs.keys().next().value;
      sniffTabs.delete(oldestTabId);
    }
    sniffDirty = true;
  }).catch(() => {});
}

function handleTabRemoved(tabId) {
  if (typeof tabId !== "number" || tabId < 0) return;
  enqueueSniff(() => {
    if (sniffTabs.delete(tabId)) {
      sniffDirty = true;
    }
  }).catch(() => {});
  enqueueMseTabOp(async () => {
    if (mseEnabledTabs.delete(tabId)) {
      await persistMseState();
    }
  }).catch(() => {});
}

function normalizeMseCodecMode(raw) {
  return raw === "mp4" ? "mp4" : "all";
}

function hashMseHostKey(str) {
  let h = 0x811c9dc5;
  for (let i = 0; i < str.length; i += 1) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 0x01000193);
  }
  return (h >>> 0).toString(16).padStart(8, "0");
}

function computeMseHostSpec(rawUrl) {
  const validUrl = normalizeHttpUrl(rawUrl);
  if (!validUrl) return null;
  let parsed;
  try {
    parsed = new URL(validUrl);
  } catch (_) {
    return null;
  }
  if (parsed.protocol !== "http:" && parsed.protocol !== "https:") {
    return null;
  }
  const host = (parsed.hostname || "").toLowerCase();
  if (!host) return null;

  let hostKey;
  let matches;
  if (host === "youtube.com" || host.endsWith(".youtube.com") || host === "youtu.be") {
    hostKey = "youtube.com";
    matches = ["*://*.youtube.com/*", "*://youtube.com/*"];
  } else {
    if (!parsed.origin || parsed.origin === "null") return null;
    hostKey = parsed.origin;
    matches = [parsed.origin + "/*"];
  }

  const baseSlug =
    hostKey
      .toLowerCase()
      .replace(/[^a-z0-9]+/g, "_")
      .replace(/^_+|_+$/g, "")
      .slice(0, 48) || "host";
  const slug = hostKey === "youtube.com" ? baseSlug : baseSlug + "_" + hashMseHostKey(hostKey);
  return {
    hostKey,
    matches,
    mainScriptId: MSE_SCRIPT_ID_PREFIX + "main_" + slug,
    isoScriptId: MSE_SCRIPT_ID_PREFIX + "iso_" + slug
  };
}

function hasDynamicContentScriptsApi() {
  return (
    typeof chrome !== "undefined" &&
    chrome.scripting &&
    typeof chrome.scripting.registerContentScripts === "function" &&
    typeof chrome.scripting.unregisterContentScripts === "function"
  );
}

async function resolveTabUrlBestEffort(tabId, explicitPageUrl, sender) {
  const direct = normalizeHttpUrl(explicitPageUrl);
  if (direct) return direct;
  const senderUrl = normalizeHttpUrl(
    (sender && sender.tab && sender.tab.url) || (sender && sender.url) || ""
  );
  if (senderUrl) return senderUrl;
  if (
    typeof tabId === "number" &&
    tabId >= 0 &&
    typeof chrome !== "undefined" &&
    chrome.tabs &&
    typeof chrome.tabs.get === "function"
  ) {
    try {
      const tab = await callChrome(chrome.tabs.get.bind(chrome.tabs), tabId);
      return normalizeHttpUrl(tab && tab.url);
    } catch (_) {
      return "";
    }
  }
  return "";
}

async function unregisterMseHostScripts(hostSpec) {
  if (!hostSpec || !hasDynamicContentScriptsApi()) return false;
  const ids = [hostSpec.mainScriptId, hostSpec.isoScriptId].filter(
    (id) => typeof id === "string" && id
  );
  if (ids.length === 0) return false;
  try {
    await callChrome(chrome.scripting.unregisterContentScripts.bind(chrome.scripting), { ids });
    return true;
  } catch (_) {
    return false;
  }
}

async function registerMseHostScripts(hostSpec) {
  if (!hostSpec || !hasDynamicContentScriptsApi()) return false;
  try {
    await callChrome(chrome.scripting.unregisterContentScripts.bind(chrome.scripting), {
      ids: [hostSpec.mainScriptId, hostSpec.isoScriptId]
    });
  } catch (_) {
    // Ignore if scripts were not previously registered
  }
  try {
    await callChrome(chrome.scripting.registerContentScripts.bind(chrome.scripting), [
      {
        id: hostSpec.mainScriptId,
        matches: hostSpec.matches.slice(),
        js: ["page_hook.js"],
        runAt: "document_start",
        world: "MAIN",
        allFrames: true,
        persistAcrossSessions: false
      },
      {
        id: hostSpec.isoScriptId,
        matches: hostSpec.matches.slice(),
        js: ["content.js"],
        runAt: "document_start",
        world: "ISOLATED",
        allFrames: true,
        persistAcrossSessions: false
      }
    ]);
    return true;
  } catch (_) {
    return false;
  }
}

async function pushCodecModeToTab(tabId, codecMode) {
  if (
    typeof tabId !== "number" ||
    tabId < 0 ||
    typeof chrome === "undefined" ||
    !chrome.tabs ||
    typeof chrome.tabs.sendMessage !== "function"
  ) {
    return;
  }
  try {
    await callChrome(
      chrome.tabs.sendMessage.bind(chrome.tabs),
      tabId,
      { type: "SET_MSE_CODEC_MODE", codecMode },
      {}
    );
  } catch (_) {
    // Tab may not have content script ready yet or may be closed
  }
}

async function ensureMseTabsHydrated() {
  if (mseTabsHydrated) return;
  mseTabsHydrated = true;
  if (!hasSessionStorage()) return;
  try {
    const data = await callChrome(
      chrome.storage.session.get.bind(chrome.storage.session),
      MSE_TABS_STORAGE_KEY
    );
    const saved = data && data[MSE_TABS_STORAGE_KEY];
    if (Array.isArray(saved)) {
      for (let i = 0; i < saved.length; i += 1) {
        const id = Number(saved[i]);
        if (Number.isFinite(id) && id >= 0) {
          mseEnabledTabs.add(id);
        }
      }
      while (mseEnabledTabs.size > MAX_MSE_ENABLED_TABS) {
        const oldest = mseEnabledTabs.values().next().value;
        mseEnabledTabs.delete(oldest);
      }
    }
  } catch (_) {
    // Ignore session storage hydration errors
  }
  try {
    const cfgData = await callChrome(
      chrome.storage.session.get.bind(chrome.storage.session),
      MSE_CONFIG_STORAGE_KEY
    );
    const cfg = cfgData && cfgData[MSE_CONFIG_STORAGE_KEY];
    if (cfg && typeof cfg === "object") {
      mseCodecMode = normalizeMseCodecMode(cfg.codecMode);
      const rawHosts = cfg.enabledHosts;
      if (rawHosts && typeof rawHosts === "object") {
        const hostList = Object.values(rawHosts)
          .filter(
            (entry) =>
              entry &&
              typeof entry.hostKey === "string" &&
              entry.hostKey &&
              Array.isArray(entry.matches) &&
              entry.matches.length > 0 &&
              typeof entry.mainScriptId === "string" &&
              entry.mainScriptId.startsWith(MSE_SCRIPT_ID_PREFIX) &&
              typeof entry.isoScriptId === "string" &&
              entry.isoScriptId.startsWith(MSE_SCRIPT_ID_PREFIX)
          )
          .sort((a, b) => (Number(a.updatedAt) || 0) - (Number(b.updatedAt) || 0))
          .slice(-MAX_MSE_ENABLED_HOSTS);
        mseEnabledHosts.clear();
        for (let i = 0; i < hostList.length; i += 1) {
          const entry = hostList[i];
          mseEnabledHosts.set(entry.hostKey, {
            hostKey: entry.hostKey,
            matches: entry.matches.slice(),
            mainScriptId: entry.mainScriptId,
            isoScriptId: entry.isoScriptId,
            updatedAt: Number(entry.updatedAt) || Date.now()
          });
        }
      }
    }
  } catch (_) {
    // Ignore session config hydration errors
  }
}

async function persistMseState() {
  if (!hasSessionStorage()) return;
  const enabledHostsObj = {};
  for (const [hostKey, entry] of mseEnabledHosts.entries()) {
    if (!entry) continue;
    enabledHostsObj[hostKey] = {
      hostKey: entry.hostKey,
      matches: Array.isArray(entry.matches) ? entry.matches.slice() : [],
      mainScriptId: entry.mainScriptId,
      isoScriptId: entry.isoScriptId,
      updatedAt: Number(entry.updatedAt) || Date.now()
    };
  }
  try {
    await callChrome(chrome.storage.session.set.bind(chrome.storage.session), {
      [MSE_TABS_STORAGE_KEY]: Array.from(mseEnabledTabs).slice(-MAX_MSE_ENABLED_TABS),
      [MSE_CONFIG_STORAGE_KEY]: {
        codecMode: mseCodecMode,
        enabledHosts: enabledHostsObj
      }
    });
  } catch (_) {
    // Ignore session storage errors
  }
}

function enqueueMseTabOp(fn) {
  const run = mseTabsQueue.then(async () => {
    await ensureMseTabsHydrated();
    return fn();
  });
  mseTabsQueue = run.catch(() => {});
  return run;
}

function reconcileMseRegisteredScripts(isStartup) {
  return enqueueMseTabOp(async () => {
    if (isStartup) {
      mseTabsHydrated = false;
      mseEnabledTabs.clear();
      mseEnabledHosts.clear();
      mseCodecMode = "all";
      await ensureMseTabsHydrated();
    }
    if (
      !hasDynamicContentScriptsApi() ||
      typeof chrome.scripting.getRegisteredContentScripts !== "function"
    ) {
      return;
    }

    let registered = [];
    try {
      const list = await callChrome(
        chrome.scripting.getRegisteredContentScripts.bind(chrome.scripting)
      );
      if (Array.isArray(list)) {
        registered = list;
      }
    } catch (_) {
      return;
    }

    const desiredIds = new Set();
    if (!isStartup || mseEnabledHosts.size > 0) {
      for (const entry of mseEnabledHosts.values()) {
        if (!entry) continue;
        desiredIds.add(entry.mainScriptId);
        desiredIds.add(entry.isoScriptId);
      }
    }

    const existingIds = new Set();
    const staleIds = [];
    for (let i = 0; i < registered.length; i += 1) {
      const script = registered[i];
      if (!script || typeof script.id !== "string") continue;
      if (!script.id.startsWith(MSE_SCRIPT_ID_PREFIX)) continue;
      existingIds.add(script.id);
      if (!desiredIds.has(script.id)) {
        staleIds.push(script.id);
      }
    }

    if (staleIds.length > 0) {
      try {
        await callChrome(chrome.scripting.unregisterContentScripts.bind(chrome.scripting), {
          ids: staleIds
        });
      } catch (_) {
        // Ignore stale script cleanup errors
      }
    }

    if (!isStartup) {
      for (const entry of mseEnabledHosts.values()) {
        if (!entry) continue;
        if (!existingIds.has(entry.mainScriptId) || !existingIds.has(entry.isoScriptId)) {
          await registerMseHostScripts(entry);
        }
      }
    }
  });
}

async function handleEnableMseCapture(msg, sender) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const tabId =
    data && typeof data.tabId === "number"
      ? data.tabId
      : sender && sender.tab && typeof sender.tab.id === "number"
        ? sender.tab.id
        : null;
  if (tabId === null || tabId < 0) {
    return { ok: false, error: "Invalid tabId" };
  }

  const wantEnabled = !(data && data.enabled === false);
  const pageUrl = await resolveTabUrlBestEffort(tabId, data ? data.pageUrl : "", sender);
  const hostSpec = computeMseHostSpec(pageUrl);

  if (!wantEnabled) {
    const result = await enqueueMseTabOp(async () => {
      mseEnabledTabs.delete(tabId);
      if (hostSpec) {
        const existingEntry = mseEnabledHosts.get(hostSpec.hostKey) || hostSpec;
        mseEnabledHosts.delete(hostSpec.hostKey);
        await unregisterMseHostScripts(existingEntry);
      }
      await persistMseState();
      return {
        ok: true,
        enabled: false,
        hostRegistered: false,
        codecMode: mseCodecMode
      };
    });
    return result;
  }

  if (
    typeof chrome === "undefined" ||
    !chrome.scripting ||
    typeof chrome.scripting.executeScript !== "function"
  ) {
    return { ok: false, error: "Scripting API unavailable" };
  }

  const state = await enqueueMseTabOp(async () => {
    if (data && (data.codecMode === "all" || data.codecMode === "mp4")) {
      mseCodecMode = normalizeMseCodecMode(data.codecMode);
    }

    let hostRegistered = false;
    if (hostSpec && hasDynamicContentScriptsApi()) {
      hostRegistered = await registerMseHostScripts(hostSpec);
      if (hostRegistered) {
        mseEnabledHosts.delete(hostSpec.hostKey);
        mseEnabledHosts.set(hostSpec.hostKey, {
          hostKey: hostSpec.hostKey,
          matches: hostSpec.matches.slice(),
          mainScriptId: hostSpec.mainScriptId,
          isoScriptId: hostSpec.isoScriptId,
          updatedAt: Date.now()
        });
        while (mseEnabledHosts.size > MAX_MSE_ENABLED_HOSTS) {
          const oldestKey = mseEnabledHosts.keys().next().value;
          const oldestEntry = mseEnabledHosts.get(oldestKey);
          mseEnabledHosts.delete(oldestKey);
          if (oldestEntry) {
            await unregisterMseHostScripts(oldestEntry);
          }
        }
      }
    }

    mseEnabledTabs.delete(tabId);
    mseEnabledTabs.add(tabId);
    while (mseEnabledTabs.size > MAX_MSE_ENABLED_TABS) {
      const oldest = mseEnabledTabs.values().next().value;
      mseEnabledTabs.delete(oldest);
    }
    await persistMseState();
    return {
      hostRegistered,
      codecMode: mseCodecMode
    };
  });

  try {
    await callChrome(chrome.scripting.executeScript.bind(chrome.scripting), {
      target: { tabId, allFrames: true },
      files: ["page_hook.js"],
      world: "MAIN"
    });
  } catch (err) {
    if (!state.hostRegistered) {
      throw err;
    }
  }

  await pushCodecModeToTab(tabId, state.codecMode);

  return {
    ok: true,
    enabled: true,
    hostRegistered: state.hostRegistered,
    codecMode: state.codecMode
  };
}

async function handleGetMseCaptureStatus(msg, sender) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const tabId =
    data && typeof data.tabId === "number"
      ? data.tabId
      : sender && sender.tab && typeof sender.tab.id === "number"
        ? sender.tab.id
        : null;
  const pageUrl = await resolveTabUrlBestEffort(tabId, data ? data.pageUrl : "", sender);
  const hostSpec = computeMseHostSpec(pageUrl);

  return enqueueMseTabOp(() => {
    const hostRegistered = Boolean(hostSpec && mseEnabledHosts.has(hostSpec.hostKey));
    const tabEnabled = tabId !== null && tabId >= 0 && mseEnabledTabs.has(tabId);
    return {
      ok: true,
      enabled: tabEnabled || hostRegistered,
      hostRegistered,
      codecMode: mseCodecMode
    };
  });
}

async function handleSetMseCodecMode(msg, sender) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const nextMode = normalizeMseCodecMode(data ? data.codecMode : undefined);
  const tabId =
    data && typeof data.tabId === "number"
      ? data.tabId
      : sender && sender.tab && typeof sender.tab.id === "number"
        ? sender.tab.id
        : null;

  await enqueueMseTabOp(async () => {
    mseCodecMode = nextMode;
    await persistMseState();
  });

  if (tabId !== null && tabId >= 0) {
    await pushCodecModeToTab(tabId, nextMode);
  }

  return { ok: true, codecMode: nextMode };
}

async function handleInspectStreamVariants(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const url = normalizeHttpUrl(data && data.url);
  if (!url) {
    return { ok: false, error: "INVALID_STREAM_URL", variants: [] };
  }
  const ready = await ensureOffscreenDocument();
  if (!ready) {
    return { ok: false, error: "OFFSCREEN_UNAVAILABLE", variants: [] };
  }

  const tempRuleIds = await allocateStreamDnrRules(
    url,
    null,
    null,
    data ? data.pageUrl : "",
    data ? data.pageOrigin : ""
  );
  try {
    const res = await sendToOffscreen({
      type: "OFFSCREEN_INSPECT_MANIFEST",
      url,
      streamType: data && typeof data.streamType === "string" ? data.streamType : undefined
    });
    return {
      ok: Boolean(res && res.ok),
      streamType: res && res.streamType ? res.streamType : undefined,
      drmProtected: Boolean(res && res.drmProtected),
      isMaster: Boolean(res && res.isMaster),
      variants: res && Array.isArray(res.variants) ? res.variants : [],
      error: res && typeof res.error === "string" ? res.error : undefined
    };
  } finally {
    if (tempRuleIds.length > 0) {
      await removeDnrSessionRules(tempRuleIds);
    }
  }
}

function handleStreamJobProgress(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const streamJobId =
    data && typeof data.streamJobId === "string" && data.streamJobId ? data.streamJobId : "";
  if (!streamJobId) {
    return Promise.resolve({ ok: false, error: "Missing streamJobId" });
  }

  latestProgressByJob.set(streamJobId, {
    percent: Number(data.percent) || 0,
    fetchedSegments: Number(data.fetchedSegments) || 0,
    totalSegments: Number(data.totalSegments) || 0,
    bytesWritten: Number(data.bytesWritten) || 0,
    phase: typeof data.phase === "string" ? data.phase : "downloading"
  });

  if (pendingProgressJobIds.has(streamJobId)) {
    return Promise.resolve({ ok: true });
  }
  pendingProgressJobIds.add(streamJobId);

  return enqueueOp(async () => {
    pendingProgressJobIds.delete(streamJobId);
    const progress = latestProgressByJob.get(streamJobId);
    latestProgressByJob.delete(streamJobId);
    if (!progress) return { ok: true };

    const q = await readQueueFromStorage();
    if (!q || !Array.isArray(q.items)) {
      return { ok: true };
    }
    const item = q.items.find((it) => it && it.streamJobId === streamJobId);
    if (!item || item.status !== "downloading") {
      return { ok: true };
    }
    item.streamProgress = progress;
    q.updatedAt = Date.now();
    recountQueue(q);
    await writeQueueToStorage(q);
    return { ok: true };
  });
}

function handleSealZipQueue(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const jobId = data && typeof data.jobId === "string" ? data.jobId : "";
  return enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || q.mode !== "zip" || (jobId && q.jobId !== jobId)) {
      return { ok: false, error: "No matching ZIP queue" };
    }
    if (!q.zipSealed) {
      q.zipSealed = true;
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      if (await hasActiveOffscreenDocument()) {
        await sendToOffscreen({ type: "OFFSCREEN_ZIP_SEAL", jobId: q.jobId });
      }
    }
    return { ok: true, queue: summarizeQueue(q) };
  });
}

async function handleZipNeedFallback(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const tabId =
    data && typeof data.tabId === "number" && Number.isFinite(data.tabId) ? data.tabId : null;
  const frameId =
    data && typeof data.frameId === "number" && Number.isFinite(data.frameId) ? data.frameId : 0;
  if (
    tabId === null ||
    typeof chrome === "undefined" ||
    !chrome.tabs ||
    typeof chrome.tabs.sendMessage !== "function"
  ) {
    return { ok: false, error: "SERVER_FORBIDDEN_CORS" };
  }
  try {
    const res = await callChrome(
      chrome.tabs.sendMessage.bind(chrome.tabs),
      tabId,
      {
        type: "FETCH_MEDIA_FALLBACK",
        url: data && typeof data.url === "string" ? data.url : "",
        localId: data && data.localId != null ? data.localId : null,
        mime: data && typeof data.mime === "string" ? data.mime : null,
        ext: data && typeof data.ext === "string" ? data.ext : null,
        kind: data && typeof data.kind === "string" ? data.kind : ""
      },
      { frameId }
    );
    return res && typeof res === "object" ? res : { ok: false, error: "SERVER_FORBIDDEN_CORS" };
  } catch (_) {
    return { ok: false, error: "SERVER_FORBIDDEN_CORS" };
  }
}

function handleZipJobProgress(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const jobId = data && typeof data.jobId === "string" && data.jobId ? data.jobId : "";
  if (!jobId) {
    return Promise.resolve({ ok: false, error: "Missing jobId" });
  }

  latestZipProgressByJob.set(jobId, {
    completed: Number(data.completedItems ?? data.completed) || 0,
    failed: Number(data.failedItems ?? data.failed) || 0,
    recovered: Number(data.recoveredItems ?? data.recovered) || 0,
    splitTracks: Number(data.splitTracksCount ?? data.splitTracks) || 0,
    totalItems: Number(data.totalItems ?? data.total) || 0,
    zipBytesWritten: Number(data.zipBytesWritten) || 0,
    activeStreamProgress:
      data.activeStreamProgress && typeof data.activeStreamProgress === "object"
        ? Object.assign({}, data.activeStreamProgress)
        : null,
    hasExplicitDownloading: typeof data.downloading === "number" && Number.isFinite(data.downloading),
    downloading: Number(data.downloading) || 0,
    hasExplicitPending: typeof data.pending === "number" && Number.isFinite(data.pending),
    pending: Number(data.pending) || 0
  });

  if (pendingZipProgressJobIds.has(jobId)) {
    return Promise.resolve({ ok: true });
  }
  pendingZipProgressJobIds.add(jobId);

  return enqueueOp(async () => {
    pendingZipProgressJobIds.delete(jobId);
    const progress = latestZipProgressByJob.get(jobId);
    latestZipProgressByJob.delete(jobId);
    if (!progress) return { ok: true };

    const q = await readQueueFromStorage();
    if (
      !q ||
      q.mode !== "zip" ||
      q.jobId !== jobId ||
      q.status !== "running" ||
      q.zipPhase !== "packing"
    ) {
      return { ok: true };
    }
    const totalRef = q.zipSealed
      ? q.items.length
      : Math.max(q.items.length, Number(q.total) || 0, progress.totalItems || 0);
    const remaining = Math.max(0, totalRef - progress.completed - progress.failed);
    const nextDownloading = progress.hasExplicitDownloading
      ? progress.downloading
      : remaining > 0
        ? 1
        : 0;
    const nextPending = progress.hasExplicitPending
      ? progress.pending
      : Math.max(0, remaining - nextDownloading);
    q.completed = progress.completed;
    q.failed = progress.failed;
    q.recovered = progress.recovered;
    q.splitTracks = progress.splitTracks;
    q.zipBytesWritten = progress.zipBytesWritten;
    q.activeStreamProgress = progress.activeStreamProgress;
    q.downloading = nextDownloading;
    q.pending = nextPending;
    q.updatedAt = Date.now();
    recountQueue(q);
    await writeQueueToStorage(q);
    return { ok: true };
  });
}

async function finalizeZipJobResult(q, data) {
  if (Array.isArray(q.zipDnrRuleIds) && q.zipDnrRuleIds.length > 0) {
    await removeDnrSessionRules(q.zipDnrRuleIds);
    q.zipDnrRuleIds = [];
  }

  const outcomes = data && data.itemOutcomes;
  if (Array.isArray(outcomes)) {
    const byId = new Map();
    const bySeq = new Map();
    for (let i = 0; i < outcomes.length; i += 1) {
      const o = outcomes[i];
      if (!o || typeof o !== "object") continue;
      if (o.id != null) byId.set(String(o.id), o);
      if (typeof o.seqNum === "number") bySeq.set(o.seqNum, o);
    }
    for (let i = 0; i < q.items.length; i += 1) {
      const it = q.items[i];
      if (!it) continue;
      const o =
        byId.get(String(it.id)) ||
        bySeq.get(it.seqNum) ||
        (outcomes.length === q.items.length ? outcomes[i] : null);
      if (o && typeof o === "object") {
        if (typeof o.status === "string") it.status = o.status;
        if (o.error !== undefined) it.error = o.error || null;
        if (typeof o.fallbackRecovered === "boolean") it.fallbackRecovered = o.fallbackRecovered;
        if (typeof o.splitTracks === "boolean") it.splitTracks = o.splitTracks;
      }
    }
  } else if (outcomes && typeof outcomes === "object") {
    for (let i = 0; i < q.items.length; i += 1) {
      const it = q.items[i];
      if (!it) continue;
      const o = outcomes[it.id] || outcomes[String(it.seqNum)];
      if (o && typeof o === "object") {
        if (typeof o.status === "string") it.status = o.status;
        if (o.error !== undefined) it.error = o.error || null;
        if (typeof o.fallbackRecovered === "boolean") it.fallbackRecovered = o.fallbackRecovered;
        if (typeof o.splitTracks === "boolean") it.splitTracks = o.splitTracks;
      }
    }
  }

  for (let i = 0; i < q.items.length; i += 1) {
    const it = q.items[i];
    if (!it) continue;
    let revokedTok = null;
    if (it.offscreenTokenId && it.offscreenTokenId !== (data && data.tokenId)) {
      revokedTok = it.offscreenTokenId;
      await revokeOffscreenEntry(it.offscreenTokenId, it.offscreenObjectUrl, it.opfsFileName);
      it.offscreenTokenId = null;
      it.offscreenObjectUrl = null;
      it.opfsFileName = null;
    }
    if (typeof it.url === "string" && it.url.startsWith(OFFSCREEN_PREFIX)) {
      const tok = it.url.slice(OFFSCREEN_PREFIX.length);
      if (tok && tok !== (data && data.tokenId)) {
        if (it.status !== "done" && tok !== revokedTok) {
          await revokeOffscreenEntry(tok);
        }
        offscreenResources.delete(tok);
      }
    }
    if (typeof it.url === "string" && it.url.startsWith("data:") && it.url.length > 512) {
      it.url = "";
    }
  }

  if (data && typeof data.zipBytesWritten === "number" && Number.isFinite(data.zipBytesWritten)) {
    q.zipBytesWritten = data.zipBytesWritten;
  } else if (data && typeof data.byteLength === "number" && Number.isFinite(data.byteLength)) {
    q.zipBytesWritten = data.byteLength;
  }

  let failErr = (data && data.error) || "ZIP creation failed";
  if (data && data.ok && typeof data.objectUrl === "string" && data.objectUrl) {
    const tokenId =
      typeof data.tokenId === "string" && data.tokenId ? data.tokenId : createTokenId();
    const opfsFileName =
      typeof data.opfsFileName === "string" && data.opfsFileName ? data.opfsFileName : null;

    offscreenResources.set(tokenId, {
      objectUrl: data.objectUrl,
      mime: "application/zip",
      ext: "zip",
      byteLength: Number(q.zipBytesWritten) || 0,
      opfsFileName
    });

    try {
      const downloadId = await startChromeDownload(
        {
          url: data.objectUrl,
          filename: q.zipFilename,
          conflictAction: "uniquify",
          saveAs: false
        },
        {
          filename: q.zipFilename,
          needsMimeExt: false,
          kind: "zip"
        }
      );
      q.zipDownloadId = downloadId;
      q.zipPhase = "saving";
      q.zipOffscreenTokenId = tokenId;
      q.zipOffscreenObjectUrl = data.objectUrl;
      q.zipOpfsFileName = opfsFileName;
      q.status = "running";
      q.updatedAt = Date.now();
      recountQueue(q);
      await writeQueueToStorage(q);
      ensureWatchdogAlarm();
      return { ok: true, queue: summarizeQueue(q) };
    } catch (err) {
      failErr = errMsg(err) || "Failed to start ZIP download";
    }
  }

  await revokeOffscreenEntry(
    (data && data.tokenId) || null,
    (data && data.objectUrl) || null,
    (data && data.opfsFileName) || null
  );
  for (let i = 0; i < q.items.length; i += 1) {
    const it = q.items[i];
    if (!it) continue;
    if (it.status !== "done" && it.status !== "error") {
      it.status = "error";
      it.error = failErr;
    }
  }
  q.zipPhase = "error";
  q.status = "completed";
  q.zipDownloadId = null;
  q.zipOffscreenTokenId = null;
  q.zipOffscreenObjectUrl = null;
  q.zipOpfsFileName = null;
  q.updatedAt = Date.now();
  recountQueue(q);
  await writeQueueToStorage(q);
  await clearWatchdogAlarm();
  return { ok: false, error: failErr, queue: summarizeQueue(q) };
}

function handleZipJobDone(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const jobId = data && typeof data.jobId === "string" ? data.jobId : "";
  return enqueueOp(async () => {
    const q = await readQueueFromStorage();
    if (!q || q.mode !== "zip" || (jobId && q.jobId !== jobId) || q.status !== "running") {
      await revokeOffscreenEntry(
        (data && data.tokenId) || null,
        (data && data.objectUrl) || null,
        (data && data.opfsFileName) || null
      );
      return { ok: true };
    }
    if (q.zipPhase !== "packing") {
      return { ok: true };
    }
    return finalizeZipJobResult(q, data);
  });
}

function handleMseCaptureEvent(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const event = data && typeof data.event === "string" ? data.event : "";
  if (!event) {
    return Promise.resolve({ ok: false, error: "Missing MSE event" });
  }

  const run = mseEventQueue.then(async () => {
    const captureId =
      data && typeof data.captureId === "string" && data.captureId ? data.captureId : "";

    if (event === "DRM_DETECTED") {
      if (captureId) {
        let cap = activeMseCaptures.get(captureId);
        if (!cap) {
          cap = { initialized: false, tracks: new Set(), blobUrl: null, ended: false, drmKeySystem: null };
          activeMseCaptures.set(captureId, cap);
        }
        cap.drmKeySystem = data.keySystem || "eme";
      }
      return { ok: true };
    }

    if (!captureId) {
      return { ok: false, error: "Missing captureId" };
    }

    let cap = activeMseCaptures.get(captureId);
    if (!cap) {
      cap = { initialized: false, tracks: new Set(), blobUrl: null, ended: false, drmKeySystem: null };
      activeMseCaptures.set(captureId, cap);
    }

    if (event === "BLOB_URL") {
      if (typeof data.blobUrl === "string" && data.blobUrl) {
        cap.blobUrl = data.blobUrl;
      }
      const ready = await ensureOffscreenDocument();
      if (ready && !cap.initialized) {
        const initRes = await sendToOffscreen({
          type: "OFFSCREEN_MSE_INIT",
          captureId,
          blobUrl: cap.blobUrl || undefined
        });
        if (initRes && initRes.ok) {
          cap.initialized = true;
        }
      }
      return { ok: true };
    }

    if (event === "APPEND") {
      const ready = await ensureOffscreenDocument();
      if (!ready) {
        return { ok: false, error: "Offscreen document unavailable" };
      }
      const trackId =
        data && typeof data.trackId === "string" && data.trackId ? data.trackId : "track_0";
      const mimeType =
        data && typeof data.mimeType === "string" && data.mimeType ? data.mimeType : "";
      if (!cap.initialized || !cap.tracks.has(trackId)) {
        const initRes = await sendToOffscreen({
          type: "OFFSCREEN_MSE_INIT",
          captureId,
          trackId,
          mimeType,
          blobUrl: cap.blobUrl || data.blobUrl || undefined
        });
        if (!initRes || !initRes.ok) {
          return {
            ok: false,
            error: (initRes && initRes.error) || "OFFSCREEN_MSE_INIT_FAILED"
          };
        }
        cap.initialized = true;
        cap.tracks.add(trackId);
      }

      const base64Chunk =
        (typeof data.base64Chunk === "string" && data.base64Chunk) ||
        (typeof data.base64 === "string" && data.base64) ||
        (typeof data.data === "string" && data.data) ||
        "";
      if (!base64Chunk) {
        return { ok: true };
      }
      return sendToOffscreen({
        type: "OFFSCREEN_MSE_APPEND",
        captureId,
        trackId,
        mimeType,
        base64Chunk,
        base64: base64Chunk,
        isInit: Boolean(data.isInit),
        reinit: Boolean(data.reinit),
        generation:
          typeof data.generation === "number" && Number.isFinite(data.generation)
            ? data.generation
            : 0
      });
    }

    if (event === "END_OF_STREAM") {
      cap.ended = true;
      return { ok: true };
    }

    return { ok: true };
  });

  mseEventQueue = run.catch(() => {});
  return run;
}

function handleGetSniffedMedia(msg) {
  const data = msg && typeof msg.payload === "object" && msg.payload !== null ? msg.payload : msg;
  const tabId = data && typeof data.tabId === "number" ? data.tabId : null;
  if (tabId === null || tabId < 0) {
    return Promise.resolve({ ok: true, items: [] });
  }
  return enqueueSniff(async () => {
    if (sniffDirty) {
      sniffDirty = false;
      await flushSniffToSession();
    }
    const entry = sniffTabs.get(tabId);
    return {
      ok: true,
      items: entry && Array.isArray(entry.items) ? entry.items.slice() : []
    };
  });
}

if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.onMessage) {
  chrome.runtime.onMessage.addListener((message, sender, sendResponse) => {
    if (message && message.target === "offscreen") {
      return false;
    }
    if (!message || typeof message.type !== "string") {
      return;
    }

    switch (message.type) {
      case "GET_QUEUE_STATUS": {
        handleGetQueueStatus()
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "GET_SNIFFED_MEDIA": {
        handleGetSniffedMedia(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err), items: [] }));
        return true;
      }
      case "INSPECT_STREAM_VARIANTS": {
        handleInspectStreamVariants(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err), variants: [] }));
        return true;
      }
      case "ENABLE_MSE_CAPTURE": {
        handleEnableMseCapture(message, sender)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "GET_MSE_CAPTURE_STATUS": {
        handleGetMseCaptureStatus(message, sender)
          .then((res) => sendResponse(res))
          .catch((err) =>
            sendResponse({
              ok: false,
              error: errMsg(err),
              enabled: false,
              hostRegistered: false,
              codecMode: mseCodecMode
            })
          );
        return true;
      }
      case "SET_MSE_CODEC_MODE": {
        handleSetMseCodecMode(message, sender)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "MSE_CAPTURE_EVENT": {
        handleMseCaptureEvent(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "STREAM_JOB_PROGRESS": {
        handleStreamJobProgress(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "STAGE_TRANSIENT_PAYLOAD": {
        sendResponse(handleStageTransientPayload(message));
        return false;
      }
      case "STAGE_OFFSCREEN_PAYLOAD": {
        handleStageOffscreenPayload(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "DOWNLOAD_SINGLE": {
        enqueueOp(() => handleDownloadSingle(message))
          .then((res) => {
            if (res && res.ok && res.queue && res.queue.mode !== "zip") kickPump();
            sendResponse(res);
          })
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "ENQUEUE_DOWNLOADS": {
        enqueueOp(() => handleEnqueueDownloads(message))
          .then((res) => {
            if (res && res.ok && res.queue && res.queue.mode !== "zip") kickPump();
            sendResponse(res);
          })
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "SEAL_ZIP_QUEUE": {
        handleSealZipQueue(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "ZIP_NEED_FALLBACK": {
        handleZipNeedFallback(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "ZIP_JOB_PROGRESS": {
        handleZipJobProgress(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "ZIP_JOB_DONE": {
        handleZipJobDone(message)
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      case "CANCEL_QUEUE": {
        enqueueOp(() => handleCancelQueue())
          .then((res) => sendResponse(res))
          .catch((err) => sendResponse({ ok: false, error: errMsg(err) }));
        return true;
      }
      default:
        return;
    }
  });
}

if (
  typeof chrome !== "undefined" &&
  chrome.webRequest &&
  chrome.webRequest.onHeadersReceived &&
  typeof chrome.webRequest.onHeadersReceived.addListener === "function"
) {
  chrome.webRequest.onHeadersReceived.addListener(
    (details) => {
      handleWebRequestHeaders(details);
    },
    { urls: ["http://*/*", "https://*/*"] },
    ["responseHeaders"]
  );
}

if (
  typeof chrome !== "undefined" &&
  chrome.tabs &&
  chrome.tabs.onRemoved &&
  typeof chrome.tabs.onRemoved.addListener === "function"
) {
  chrome.tabs.onRemoved.addListener((tabId) => {
    handleTabRemoved(tabId);
  });
}

if (
  typeof chrome !== "undefined" &&
  chrome.tabs &&
  chrome.tabs.onUpdated &&
  typeof chrome.tabs.onUpdated.addListener === "function"
) {
  chrome.tabs.onUpdated.addListener((tabId, changeInfo, tab) => {
    if (!changeInfo || changeInfo.status !== "loading") return;
    enqueueMseTabOp(async () => {
      const candidateUrl =
        normalizeHttpUrl(changeInfo.url) ||
        normalizeHttpUrl(tab && tab.url) ||
        (await resolveTabUrlBestEffort(tabId, "", null));
      const hostSpec = computeMseHostSpec(candidateUrl);
      const hostRegistered = Boolean(
        hasDynamicContentScriptsApi() && hostSpec && mseEnabledHosts.has(hostSpec.hostKey)
      );
      if (hostRegistered) {
        return;
      }
      if (!mseEnabledTabs.has(tabId)) return;
      if (
        typeof chrome !== "undefined" &&
        chrome.scripting &&
        typeof chrome.scripting.executeScript === "function"
      ) {
        await callChrome(chrome.scripting.executeScript.bind(chrome.scripting), {
          target: { tabId, allFrames: true },
          files: ["page_hook.js"],
          world: "MAIN"
        });
      }
    }).catch(() => {});
  });
}

if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.onStartup) {
  chrome.runtime.onStartup.addListener(() => {
    ensureQueueRecovery(true);
  });
}

if (typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.onInstalled) {
  chrome.runtime.onInstalled.addListener(() => {
    ensureQueueRecovery(false);
  });
}

if (typeof chrome !== "undefined" && chrome.alarms && chrome.alarms.onAlarm) {
  chrome.alarms.onAlarm.addListener((alarm) => {
    if (alarm && alarm.name === WATCHDOG_ALARM_NAME) {
      ensureQueueRecovery();
    }
  });
}

if (typeof chrome !== "undefined" && chrome.downloads && chrome.downloads.onChanged) {
  chrome.downloads.onChanged.addListener((delta) => {
    handleDownloadChanged(delta).catch(() => {});
  });
}

if (typeof chrome !== "undefined" && chrome.downloads && chrome.downloads.onDeterminingFilename) {
  chrome.downloads.onDeterminingFilename.addListener((downloadItem, suggest) => {
    if (!downloadItem || downloadItem.byExtensionId !== chrome.runtime.id) return;

    if (activeDownloadsById.has(downloadItem.id)) {
      const entry = activeDownloadsById.get(downloadItem.id);
      activeDownloadsById.delete(downloadItem.id);
      const resolvedFilename = resolveDeterminingFilename(entry, downloadItem);
      suggest({ filename: resolvedFilename, conflictAction: "uniquify" });
      return;
    }

    (async () => {
      let resolvedFilename = buildSafeFallbackFilename(downloadItem);
      try {
        const q = await readQueueFromStorage();
        if (q && q.mode === "zip" && q.zipDownloadId === downloadItem.id && q.zipFilename) {
          resolvedFilename = q.zipFilename;
        } else if (q && Array.isArray(q.items)) {
          const match = q.items.find((it) => it && it.downloadId === downloadItem.id);
          if (match && match.filename) {
            resolvedFilename = resolveDeterminingFilename(
              {
                filename: match.filename,
                needsMimeExt: Boolean(match.needsMimeExt),
                kind: match.kind || ""
              },
              downloadItem
            );
          }
        }
      } catch (_) {
        // Keep safe fallback filename
      } finally {
        try {
          suggest({ filename: resolvedFilename, conflictAction: "uniquify" });
        } catch (_) {
          // Ignore suggest errors if download already settled
        }
      }
    })();

    return true;
  });
}

if (typeof chrome !== "undefined" && chrome.storage && chrome.storage.local) {
  ensureQueueRecovery();
}
