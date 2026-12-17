// Media Sieve v2.0.0 — Popup UI Controller
(() => {
  "use strict";

  const CACHE_KEY = "ms_scan_cache";
  const QUEUE_STORAGE_KEY = "ms_download_queue";
  const MAX_CACHE_TABS = 5;
  const MAX_CACHE_DATA_URI_BYTES = 2048;
  const MAX_CACHE_ITEMS = 250;
  const MAX_TRANSIENT_BATCH = 16;
  const MAX_CHUNK_TRANSIENT_BYTES = 24 * 1024 * 1024;

  const GENERIC_DISPLAY_NAMES = new Set([
    "image",
    "background_image",
    "inline_svg",
    "video",
    "audio",
    "video_blob",
    "audio_blob",
    "media_item",
    "blob_media",
    "embedded_media"
  ]);

  const RESTRICTED_PREFIXES = [
    "chrome://",
    "edge://",
    "about:",
    "chrome-extension://",
    "moz-extension://",
    "devtools://",
    "view-source:",
    "chrome-search://"
  ];

  const RESTRICTED_STORE_PREFIXES = [
    "https://chrome.google.com/webstore",
    "https://chromewebstore.google.com",
    "https://microsoftedge.microsoft.com/addons"
  ];

  const STREAM_NOTICE_TEXT =
    "HLS/DASH stream \u2014 downloads & muxes video/audio segments to .mp4 (or choose Raw manifest)";

  const state = {
    tabId: null,
    tabUrl: "",
    pageTitle: "media_sieve",
    pageHostname: "",
    items: [],
    activeFilter: "all",
    activeHost: "",
    searchQuery: "",
    hideCssBg: false,
    largeOnly: false,
    mseCaptureEnabled: false,
    mseCodecMode: "all",
    selectedIds: new Set(),
    isScanning: false,
    isStaging: false,
    queueDismissedJobId: null,
    lastQueue: null,
    scanToken: 0,
    tokenCounter: 0
  };

  let dom = null;

  function queryDom() {
    return {
      pageContext: document.getElementById("pageContext"),
      mseCodecModeSelect: document.getElementById("mseCodecModeSelect"),
      mseCaptureBtn: document.getElementById("mseCaptureBtn"),
      rescanBtn: document.getElementById("rescanBtn"),
      queueBanner: document.getElementById("queueBanner"),
      queueFolder: document.getElementById("queueFolder"),
      queueStatusPill: document.getElementById("queueStatusPill"),
      queueCounts: document.getElementById("queueCounts"),
      cancelQueueBtn: document.getElementById("cancelQueueBtn"),
      dismissQueueBtn: document.getElementById("dismissQueueBtn"),
      queueProgress: document.getElementById("queueProgress"),
      queueSubtext: document.getElementById("queueSubtext"),
      filterAll: document.getElementById("filterAll"),
      filterImage: document.getElementById("filterImage"),
      filterVideo: document.getElementById("filterVideo"),
      filterAudio: document.getElementById("filterAudio"),
      countAll: document.getElementById("countAll"),
      countImage: document.getElementById("countImage"),
      countVideo: document.getElementById("countVideo"),
      countAudio: document.getElementById("countAudio"),
      hostFilterSelect: document.getElementById("hostFilterSelect"),
      searchFilterInput: document.getElementById("searchFilterInput"),
      clearSearchBtn: document.getElementById("clearSearchBtn"),
      selectAllCheckbox: document.getElementById("selectAllCheckbox"),
      hideCssBgBtn: document.getElementById("hideCssBgBtn"),
      largeOnlyBtn: document.getElementById("largeOnlyBtn"),
      selectionCount: document.getElementById("selectionCount"),
      streamBanner: document.getElementById("streamBanner"),
      streamBannerText: document.getElementById("streamBannerText"),
      actionNotice: document.getElementById("actionNotice"),
      actionNoticeText: document.getElementById("actionNoticeText"),
      dismissNoticeBtn: document.getElementById("dismissNoticeBtn"),
      stateLoading: document.getElementById("stateLoading"),
      stateEmpty: document.getElementById("stateEmpty"),
      emptyTitle: document.getElementById("emptyTitle"),
      emptyDesc: document.getElementById("emptyDesc"),
      emptyRescanBtn: document.getElementById("emptyRescanBtn"),
      stateError: document.getElementById("stateError"),
      errorTitle: document.getElementById("errorTitle"),
      errorDesc: document.getElementById("errorDesc"),
      errorRetryBtn: document.getElementById("errorRetryBtn"),
      mediaList: document.getElementById("mediaList"),
      footerMeta: document.getElementById("footerMeta"),
      downloadSelectedBtn: document.getElementById("downloadSelectedBtn"),
      downloadSelectedLabel: document.getElementById("downloadSelectedLabel")
    };
  }

  function invokeChromeAsync(target, methodName, ...args) {
    return new Promise((resolve, reject) => {
      const fn = target && target[methodName];
      if (typeof fn !== "function") {
        reject(new Error(`Missing chrome API: ${methodName}`));
        return;
      }
      let settled = false;
      const done = (result) => {
        if (settled) return;
        settled = true;
        const lastErr =
          typeof chrome !== "undefined" && chrome.runtime && chrome.runtime.lastError;
        if (lastErr) {
          reject(new Error(lastErr.message || String(lastErr)));
        } else {
          resolve(result);
        }
      };
      try {
        const ret = fn.call(target, ...args, done);
        if (ret && typeof ret.then === "function") {
          ret.then(
            (val) => {
              if (!settled) {
                settled = true;
                resolve(val);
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
        try {
          const retry = fn.call(target, ...args);
          if (retry && typeof retry.then === "function") {
            retry.then(resolve, reject);
          } else {
            resolve(retry);
          }
        } catch (err2) {
          reject(err2);
        }
      }
    });
  }

  function generateTokenId() {
    if (typeof crypto !== "undefined" && typeof crypto.randomUUID === "function") {
      return crypto.randomUUID();
    }
    state.tokenCounter += 1;
    return `tok_${Date.now().toString(36)}_${state.tokenCounter}_${Math.random()
      .toString(36)
      .slice(2, 10)}`;
  }

  function clearElement(el) {
    while (el && el.firstChild) {
      el.removeChild(el.firstChild);
    }
  }

  function createSvgElement(tag, attrs) {
    const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
    if (attrs) {
      for (const [key, val] of Object.entries(attrs)) {
        el.setAttribute(key, String(val));
      }
    }
    return el;
  }

  function createAuthoredIcon(kind, size = 18) {
    const svg = createSvgElement("svg", {
      width: size,
      height: size,
      viewBox: "0 0 24 24",
      fill: "none",
      stroke: "currentColor",
      "stroke-width": "1.75",
      "stroke-linecap": "round",
      "stroke-linejoin": "round",
      "aria-hidden": "true"
    });

    if (kind === "download") {
      svg.appendChild(
        createSvgElement("path", { d: "M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4" })
      );
      svg.appendChild(createSvgElement("polyline", { points: "7 10 12 15 17 10" }));
      svg.appendChild(createSvgElement("line", { x1: "12", y1: "15", x2: "12", y2: "3" }));
    } else if (kind === "video") {
      svg.appendChild(
        createSvgElement("rect", { x: "2", y: "6", width: "14", height: "12", rx: "2" })
      );
      svg.appendChild(createSvgElement("polygon", { points: "22 8 16 12 22 16 22 8" }));
    } else if (kind === "audio") {
      svg.appendChild(
        createSvgElement("path", { d: "M9 18V5l12-2v13" })
      );
      svg.appendChild(createSvgElement("circle", { cx: "6", cy: "18", r: "3" }));
      svg.appendChild(createSvgElement("circle", { cx: "18", cy: "16", r: "3" }));
    } else if (kind === "svg") {
      svg.appendChild(createSvgElement("polyline", { points: "16 18 22 12 16 6" }));
      svg.appendChild(createSvgElement("polyline", { points: "8 6 2 12 8 18" }));
    } else if (kind === "info") {
      svg.appendChild(createSvgElement("circle", { cx: "12", cy: "12", r: "9" }));
      svg.appendChild(createSvgElement("line", { x1: "12", y1: "8", x2: "12", y2: "12" }));
      svg.appendChild(createSvgElement("line", { x1: "12", y1: "16", x2: "12.01", y2: "16" }));
    } else if (kind === "blocked") {
      svg.appendChild(createSvgElement("circle", { cx: "12", cy: "12", r: "9" }));
      svg.appendChild(createSvgElement("line", { x1: "5.6", y1: "5.6", x2: "18.4", y2: "18.4" }));
    } else {
      svg.appendChild(
        createSvgElement("rect", { x: "3", y: "4", width: "18", height: "16", rx: "2" })
      );
      svg.appendChild(createSvgElement("circle", { cx: "8.5", cy: "9.5", r: "1.5" }));
      svg.appendChild(createSvgElement("path", { d: "M21 15l-5-5L5 20" }));
    }

    return svg;
  }

  function getRestrictedUrlError(url) {
    if (!url || typeof url !== "string") {
      return null;
    }
    const lower = url.toLowerCase();
    for (const prefix of RESTRICTED_PREFIXES) {
      if (lower.startsWith(prefix)) {
        return `Browser internal pages (${prefix}) restrict extension scripts and cannot be scanned.`;
      }
    }
    for (const storePrefix of RESTRICTED_STORE_PREFIXES) {
      if (lower.startsWith(storePrefix)) {
        return "Extension web store pages restrict content scripts and cannot be scanned.";
      }
    }
    return null;
  }

  function formatScanError(err, url) {
    const raw = (err && err.message ? err.message : String(err || "")).trim();
    const lower = raw.toLowerCase();
    if (lower.includes("cannot access contents of url") || lower.includes("extensions gallery")) {
      return "This page restricts extension scripting and cannot be scanned.";
    }
    if (url && url.toLowerCase().startsWith("file://")) {
      return "Local file access is blocked. Enable \"Allow access to file URLs\" in extension details to scan local HTML files.";
    }
    if (lower.includes("no tab with id") || lower.includes("frame")) {
      return "The active tab was closed or navigated during scanning. Click Retry Scan.";
    }
    return raw || "Unable to scan the active tab.";
  }

  function extractHostname(url) {
    if (!url || typeof url !== "string") return "";
    try {
      const parsed = new URL(url);
      return parsed.hostname || parsed.protocol.replace(":", "");
    } catch (_) {
      return "";
    }
  }

  function extractOrigin(url) {
    if (!url || typeof url !== "string") return "";
    try {
      const parsed = new URL(url);
      if (parsed.protocol === "http:" || parsed.protocol === "https:") {
        return parsed.origin;
      }
    } catch (_) {
      // Ignore unparseable URL
    }
    return "";
  }

  function inferExtFromUrl(url) {
    if (!url || typeof url !== "string") return null;
    if (url.startsWith("svg-inline://")) return "svg";
    if (url.startsWith("canvas-inline://")) return "png";
    if (url.startsWith("data:")) {
      const match = /^data:([^;,]+)/i.exec(url);
      if (match) {
        const mime = match[1].toLowerCase();
        if (mime === "image/svg+xml") return "svg";
        const sub = mime.split("/")[1];
        return sub ? sub.replace("jpeg", "jpg") : null;
      }
      return null;
    }
    try {
      const cleanPath = new URL(url).pathname;
      const lastSeg = cleanPath.split("/").pop() || "";
      const dotIdx = lastSeg.lastIndexOf(".");
      if (dotIdx > 0 && dotIdx < lastSeg.length - 1) {
        const ext = lastSeg.slice(dotIdx + 1).toLowerCase();
        if (/^[a-z0-9]{2,5}$/.test(ext)) return ext;
      }
    } catch (_) {
      // Ignore unparseable URL
    }
    return null;
  }

  function deriveDisplayName(url) {
    if (!url || typeof url !== "string") return "media_item";
    if (url.startsWith("svg-inline://")) return url.slice("svg-inline://".length) || "inline.svg";
    if (url.startsWith("canvas-inline://")) return url.slice("canvas-inline://".length) || "canvas.png";
    if (url.startsWith("data:")) return "embedded_media";
    if (url.startsWith("blob:")) return "blob_media";
    try {
      const parsed = new URL(url);
      const seg = parsed.pathname.split("/").filter(Boolean).pop();
      return seg ? decodeURIComponent(seg) : parsed.hostname || "media_item";
    } catch (_) {
      return "media_item";
    }
  }

  function uniqueStrings(list) {
    const out = [];
    const seen = new Set();
    for (const val of list) {
      if (typeof val !== "string") continue;
      const trimmed = val.trim();
      if (!trimmed) continue;
      const key = trimmed.toUpperCase();
      if (!seen.has(key)) {
        seen.add(key);
        out.push(trimmed);
      }
    }
    return out;
  }

  function scoreItem(item) {
    let score = 0;
    const hasValidExtractTuple =
      !item.needsFrameExtract || (Boolean(item.localId) && typeof item.frameId === "number");
    if (item.downloadable !== false && hasValidExtractTuple) score += 1000;
    if (item.width && item.height) score += 100 + Math.min(50, Math.floor((item.width * item.height) / 10000));
    if (item.previewUrl) score += 20;
    if (item.ext) score += 10;
    if (item.mime) score += 5;
    if (item.sourceType && item.sourceType !== "sniffed") score += 4;
    if (item.displayName) score += 3;
    if (item.frameId === 0) score += 2;
    return score;
  }

  function mergeDuplicateItems(existing, incoming) {
    const winner = scoreItem(incoming) > scoreItem(existing) ? incoming : existing;
    const loser = winner === existing ? incoming : existing;
    const winnerName = winner.displayName || "";
    const loserName = loser.displayName || "";
    const winnerIsGeneric = !winnerName || GENERIC_DISPLAY_NAMES.has(winnerName.toLowerCase());
    const loserIsSpecific = Boolean(loserName) && !GENERIC_DISPLAY_NAMES.has(loserName.toLowerCase());
    const displayName =
      winnerIsGeneric && loserIsSpecific ? loserName : winnerName || loserName || "media_item";

    return {
      ...winner,
      frameId: winner.frameId,
      localId: winner.localId,
      url: winner.url,
      needsFrameExtract: winner.needsFrameExtract,
      downloadable: winner.downloadable,
      reason: winner.reason,
      width: winner.width || loser.width || null,
      height: winner.height || loser.height || null,
      previewUrl: winner.previewUrl || loser.previewUrl || null,
      ext: winner.ext || loser.ext || null,
      mime: winner.mime || loser.mime || null,
      captureId: winner.captureId || loser.captureId || null,
      streamType: winner.streamType || loser.streamType || null,
      capturedBytes: Math.max(winner.capturedBytes || 0, loser.capturedBytes || 0) || null,
      hasVideoTrack:
        winner.hasVideoTrack === true || loser.hasVideoTrack === true
          ? true
          : winner.hasVideoTrack === false || loser.hasVideoTrack === false
          ? false
          : null,
      hasAudioTrack:
        winner.hasAudioTrack === true || loser.hasAudioTrack === true
          ? true
          : winner.hasAudioTrack === false || loser.hasAudioTrack === false
          ? false
          : null,
      videoCodec: winner.videoCodec || loser.videoCodec || null,
      audioCodec: winner.audioCodec || loser.audioCodec || null,
      containerMismatch: Boolean(winner.containerMismatch || loser.containerMismatch),
      isPlaying: Boolean(winner.isPlaying || loser.isPlaying),
      isActiveDomVideo:
        winner.isActiveDomVideo === true || loser.isActiveDomVideo === true
          ? true
          : winner.isActiveDomVideo === false || loser.isActiveDomVideo === false
          ? false
          : null,
      bufferedSeconds:
        typeof winner.bufferedSeconds === "number"
          ? winner.bufferedSeconds
          : typeof loser.bufferedSeconds === "number"
          ? loser.bufferedSeconds
          : null,
      mediaDuration:
        typeof winner.mediaDuration === "number"
          ? winner.mediaDuration
          : typeof loser.mediaDuration === "number"
          ? loser.mediaDuration
          : null,
      mseEnded: Boolean(winner.mseEnded || loser.mseEnded),
      displayName,
      tags: uniqueStrings([...(existing.tags || []), ...(incoming.tags || [])])
    };
  }

  function normalizeScanItem(raw, frameId, extraTags) {
    if (!raw || !raw.url) return null;
    const url = String(raw.url);
    const kind =
      raw.kind === "video" || raw.kind === "audio" || raw.kind === "image"
        ? raw.kind
        : "image";
    const sourceType = raw.sourceType || "";
    const reason = raw.reason || null;
    const tagList = Array.isArray(raw.tags) ? [...raw.tags] : [];
    if (extraTags && extraTags.length > 0) tagList.push(...extraTags);
    if (sourceType === "canvas") tagList.push("CANVAS");
    if (reason === "canvas-tainted") tagList.push("TAINTED");
    if (sourceType === "poster") tagList.push("POSTER");
    if (sourceType === "css-mask") tagList.push("CSS-MASK");
    if (sourceType === "mse-capture" || reason === "mse-captured") tagList.push("MSE-CAPTURED");
    if (reason === "drm-protected") tagList.push("DRM");

    const tags = uniqueStrings(tagList);
    const isDrm = reason === "drm-protected" || tags.includes("DRM");
    const downloadable = isDrm ? false : raw.downloadable !== false;

    const normalized = {
      localId: raw.localId || null,
      frameId,
      kind,
      sourceType,
      url,
      previewUrl: raw.previewUrl || null,
      displayName: raw.displayName ? String(raw.displayName) : deriveDisplayName(url),
      ext: raw.ext ? String(raw.ext).toLowerCase() : inferExtFromUrl(url),
      mime: raw.mime || null,
      width: typeof raw.width === "number" && raw.width > 0 ? Math.round(raw.width) : null,
      height: typeof raw.height === "number" && raw.height > 0 ? Math.round(raw.height) : null,
      tags,
      downloadable,
      reason: isDrm && !reason ? "drm-protected" : reason,
      needsFrameExtract: Boolean(raw.needsFrameExtract),
      captureId: raw.captureId || null,
      streamType: raw.streamType || null,
      capturedBytes:
        typeof raw.capturedBytes === "number" && Number.isFinite(raw.capturedBytes) && raw.capturedBytes >= 0
          ? raw.capturedBytes
          : null,
      hasVideoTrack: typeof raw.hasVideoTrack === "boolean" ? raw.hasVideoTrack : null,
      hasAudioTrack: typeof raw.hasAudioTrack === "boolean" ? raw.hasAudioTrack : null,
      videoCodec:
        typeof raw.videoCodec === "string" && raw.videoCodec.trim()
          ? raw.videoCodec.trim().toUpperCase()
          : null,
      audioCodec:
        typeof raw.audioCodec === "string" && raw.audioCodec.trim()
          ? raw.audioCodec.trim().toUpperCase()
          : null,
      containerMismatch: Boolean(raw.containerMismatch),
      isPlaying: Boolean(raw.isPlaying),
      isActiveDomVideo: typeof raw.isActiveDomVideo === "boolean" ? raw.isActiveDomVideo : null,
      bufferedSeconds:
        typeof raw.bufferedSeconds === "number" &&
        Number.isFinite(raw.bufferedSeconds) &&
        raw.bufferedSeconds >= 0
          ? raw.bufferedSeconds
          : null,
      mediaDuration:
        typeof raw.mediaDuration === "number" &&
        Number.isFinite(raw.mediaDuration) &&
        raw.mediaDuration > 0
          ? raw.mediaDuration
          : null,
      mseEnded: Boolean(raw.mseEnded),
      inspectedVariants: Array.isArray(raw.variants) ? raw.variants : null,
      selectedVariantIndex: null,
      selectedVariantUrl: null,
      selectedAudioUrl: null,
      downloadRawManifest: false,
      isInspecting: false
    };

    const isFrameInlineUrl =
      url.startsWith("svg-inline://") || url.startsWith("canvas-inline://");
    const dedupeKey = raw.dedupeKey
      ? String(raw.dedupeKey)
      : isFrameInlineUrl
      ? `${frameId}::${url}`
      : url;

    return { dedupeKey, normalized };
  }

  function mergeFrameResults(injectionResults, tabFallback, sniffedItems = []) {
    const results = Array.isArray(injectionResults) ? injectionResults : [];
    let topResult = null;
    for (const entry of results) {
      if (entry && entry.frameId === 0 && entry.result) {
        topResult = entry.result;
        break;
      }
    }
    if (!topResult) {
      for (const entry of results) {
        if (entry && entry.result) {
          topResult = entry.result;
          break;
        }
      }
    }

    const tabTitle = tabFallback && tabFallback.title ? tabFallback.title : "";
    const tabUrl = tabFallback && tabFallback.url ? tabFallback.url : "";
    const pageTitle =
      (topResult && topResult.pageTitle) || tabTitle || extractHostname(tabUrl) || "media_sieve";
    const pageUrl = (topResult && topResult.pageUrl) || tabUrl || "";
    const pageHostname = extractHostname(pageUrl) || extractHostname(tabUrl) || pageTitle;

    const deduped = new Map();
    for (const entry of results) {
      if (!entry || !entry.result || !Array.isArray(entry.result.items)) continue;
      const frameId = typeof entry.frameId === "number" ? entry.frameId : 0;

      for (const raw of entry.result.items) {
        const parsed = normalizeScanItem(raw, frameId, null);
        if (!parsed) continue;
        if (deduped.has(parsed.dedupeKey)) {
          deduped.set(
            parsed.dedupeKey,
            mergeDuplicateItems(deduped.get(parsed.dedupeKey), parsed.normalized)
          );
        } else {
          deduped.set(parsed.dedupeKey, parsed.normalized);
        }
      }
    }

    const sniffList = Array.isArray(sniffedItems) ? sniffedItems : [];
    for (const rawSniff of sniffList) {
      const sniffFrameId =
        rawSniff && typeof rawSniff.frameId === "number" ? rawSniff.frameId : 0;
      const sniffInput = rawSniff
        ? { ...rawSniff, sourceType: rawSniff.sourceType || "sniffed" }
        : rawSniff;
      const parsed = normalizeScanItem(sniffInput, sniffFrameId, ["SNIFFED"]);
      if (!parsed) continue;
      if (deduped.has(parsed.dedupeKey)) {
        deduped.set(
          parsed.dedupeKey,
          mergeDuplicateItems(deduped.get(parsed.dedupeKey), parsed.normalized)
        );
      } else {
        deduped.set(parsed.dedupeKey, parsed.normalized);
      }
    }

    const rawMerged = Array.from(deduped.values());
    const mseSlotIndices = [];
    const mseEntries = [];
    for (let i = 0; i < rawMerged.length; i += 1) {
      if (rawMerged[i].sourceType === "mse-capture") {
        mseSlotIndices.push(i);
        mseEntries.push(rawMerged[i]);
      }
    }
    if (mseEntries.length > 1) {
      const msePriority = (it) => {
        if (it.isPlaying && it.isActiveDomVideo) return 3;
        if (it.isPlaying) return 2;
        if (it.isActiveDomVideo) return 1;
        return 0;
      };
      mseEntries.sort((a, b) => {
        const diff = msePriority(b) - msePriority(a);
        if (diff !== 0) return diff;
        return (b.capturedBytes || 0) - (a.capturedBytes || 0);
      });
      for (let k = 0; k < mseSlotIndices.length; k += 1) {
        rawMerged[mseSlotIndices[k]] = mseEntries[k];
      }
    }

    const items = [];
    let idx = 0;
    for (const item of rawMerged) {
      idx += 1;
      items.push({
        ...item,
        id: `ms_${idx}`
      });
    }

    return { pageTitle, pageHostname, pageUrl, items };
  }

  function getStreamType(item) {
    if (!item) return null;
    if (item.streamType === "hls" || item.streamType === "dash") return item.streamType;
    const ext = (item.ext || "").toLowerCase();
    if (ext === "m3u8") return "hls";
    if (ext === "mpd") return "dash";
    const tags = Array.isArray(item.tags) ? item.tags.map((t) => String(t).toUpperCase()) : [];
    if (tags.includes("HLS")) return "hls";
    if (tags.includes("DASH")) return "dash";
    const cleanUrl = String(item.url || "").toLowerCase().split(/[?#]/)[0];
    if (cleanUrl.endsWith(".m3u8")) return "hls";
    if (cleanUrl.endsWith(".mpd")) return "dash";
    return null;
  }

  function isManifestStreamItem(item) {
    if (!item) return false;
    if (item.reason === "manifest-stream") return true;
    return Boolean(getStreamType(item));
  }

  function isMseCapturedItem(item) {
    if (!item) return false;
    return (
      item.sourceType === "mse-capture" ||
      item.reason === "mse-captured" ||
      (Array.isArray(item.tags) && item.tags.includes("MSE-CAPTURED"))
    );
  }

  function isDrmProtectedItem(item) {
    if (!item) return false;
    return (
      item.reason === "drm-protected" ||
      (Array.isArray(item.tags) && item.tags.includes("DRM"))
    );
  }

  function getItemNoticeInfo(item) {
    if (isDrmProtectedItem(item)) {
      return {
        tone: "unavailable",
        text: "DRM-encrypted stream (EME / Widevine / PlayReady / FairPlay) \u2014 browser decryption is not supported"
      };
    }
    if (isMseCapturedItem(item)) {
      if (item.containerMismatch) {
        return {
          tone: "stream",
          text: "Mixed WebM/MP4 tracks \u2014 will save as separate video + audio files (or choose Prefer MP4 & reload)"
        };
      }
      if (item.hasVideoTrack === true && item.hasAudioTrack === false) {
        return {
          tone: "stream",
          text: "Video-only track captured so far \u2014 unmute/play video and click Rescan to capture audio"
        };
      }
      const isPartialBuffer =
        (typeof item.mediaDuration === "number" &&
          item.mediaDuration > 8 &&
          typeof item.bufferedSeconds === "number" &&
          item.bufferedSeconds < Math.min(5, item.mediaDuration * 0.25)) ||
        (typeof item.capturedBytes === "number" &&
          item.capturedBytes > 0 &&
          item.capturedBytes < 128 * 1024 &&
          !item.mseEnded);
      if (isPartialBuffer) {
        return {
          tone: "stream",
          text: "Partial MSE buffer captured \u2014 play or seek the video so the full stream buffers, then Rescan"
        };
      }
      return {
        tone: "ready",
        text: "Captured MSE stream \u2014 ready to mux & save via Offscreen/OPFS"
      };
    }
    if (isManifestStreamItem(item)) {
      return { tone: "stream", text: STREAM_NOTICE_TEXT };
    }
    if (item.reason === "canvas-tainted") {
      return {
        tone: "unavailable",
        text: "Tainted canvas (cross-origin pixels) \u2014 direct export blocked by browser"
      };
    }
    if (item.reason === "mse-blob") {
      return { tone: "unavailable", text: "MSE stream \u2014 direct download unavailable" };
    }
    if (item.reason === "blob-too-large") {
      return { tone: "unavailable", text: "Blob exceeds 15 MB extraction limit" };
    }
    if (item.reason === "svg-too-large") {
      return { tone: "unavailable", text: "Inline SVG exceeds 512 KB extraction limit" };
    }
    if (item.downloadable === false) {
      return { tone: "unavailable", text: item.reason || "Direct download unavailable" };
    }
    return null;
  }

  function formatSubtitle(item) {
    const url = item.url || "";
    if (url.startsWith("svg-inline://")) {
      return `Inline SVG (frame ${item.frameId})`;
    }
    if (url.startsWith("canvas-inline://")) {
      return `Canvas element (frame ${item.frameId})`;
    }
    if (url.startsWith("blob:")) {
      const originHost = extractHostname(url.slice(5)) || state.pageHostname || "page";
      return `Blob resource on ${originHost}`;
    }
    if (url.startsWith("data:")) {
      return `Embedded data URI (${item.mime || "media"})`;
    }
    try {
      const parsed = new URL(url);
      const path = parsed.pathname && parsed.pathname !== "/" ? parsed.pathname : "";
      return `${parsed.hostname}${path}`;
    } catch (_) {
      return url;
    }
  }

  function buildLightweightCacheItem(item) {
    let safePreview = item.previewUrl || null;
    if (
      typeof safePreview === "string" &&
      safePreview.startsWith("data:") &&
      safePreview.length > MAX_CACHE_DATA_URI_BYTES
    ) {
      safePreview = null;
    }
    const hasOversizedDataUrl =
      typeof item.url === "string" &&
      item.url.startsWith("data:") &&
      item.url.length > MAX_CACHE_DATA_URI_BYTES;

    return {
      id: item.id,
      frameId: item.frameId,
      kind: item.kind,
      sourceType: item.sourceType,
      url: hasOversizedDataUrl ? "" : item.url,
      previewUrl: safePreview,
      displayName: item.displayName,
      ext: item.ext,
      mime: item.mime,
      width: item.width,
      height: item.height,
      tags: item.tags,
      downloadable: hasOversizedDataUrl ? false : item.downloadable,
      reason: item.reason,
      needsFrameExtract: item.needsFrameExtract
    };
  }

  async function writeSessionScanCache(tabId, tabUrl, merged) {
    if (
      typeof chrome === "undefined" ||
      !chrome.storage ||
      !chrome.storage.session
    ) {
      return;
    }
    try {
      const existingWrap = await invokeChromeAsync(chrome.storage.session, "get", CACHE_KEY);
      const rawMap =
        existingWrap && existingWrap[CACHE_KEY] && typeof existingWrap[CACHE_KEY] === "object"
          ? { ...existingWrap[CACHE_KEY] }
          : {};

      rawMap[String(tabId)] = {
        tabId,
        url: tabUrl,
        pageTitle: merged.pageTitle,
        pageHostname: merged.pageHostname,
        updatedAt: Date.now(),
        items: merged.items.slice(0, MAX_CACHE_ITEMS).map(buildLightweightCacheItem)
      };

      const sortedEntries = Object.entries(rawMap)
        .filter(([, val]) => val && typeof val.updatedAt === "number")
        .sort((a, b) => b[1].updatedAt - a[1].updatedAt)
        .slice(0, MAX_CACHE_TABS);

      const boundedMap = {};
      for (const [k, v] of sortedEntries) {
        boundedMap[k] = v;
      }

      await invokeChromeAsync(chrome.storage.session, "set", { [CACHE_KEY]: boundedMap });
    } catch (_) {
      // Cache is strictly optional; never fail scan UI on session cache issues
    }
  }

  function showActionNotice(message, tone = "danger") {
    if (!message) {
      dom.actionNotice.hidden = true;
      dom.actionNoticeText.textContent = "";
      return;
    }
    dom.actionNotice.classList.remove("notice-danger", "notice-info");
    dom.actionNotice.classList.add(tone === "info" ? "notice-info" : "notice-danger");
    dom.actionNoticeText.textContent = message;
    dom.actionNotice.hidden = false;
  }

  function setViewportState(mode, errorMessage, allowRetry = false) {
    dom.stateLoading.hidden = mode !== "loading";
    dom.stateEmpty.hidden = mode !== "empty";
    dom.stateError.hidden = mode !== "error";
    dom.mediaList.hidden = mode !== "list";

    if (mode === "error") {
      dom.errorDesc.textContent = errorMessage || "Unable to scan this tab.";
      dom.errorRetryBtn.hidden = !allowRetry;
    }
  }

  function extractFilterHost(item) {
    if (!item) return "inline / embedded";
    const url = typeof item.url === "string" ? item.url.trim() : "";
    if (!url || item.sourceType === "svg" || item.sourceType === "canvas") {
      return "inline / embedded";
    }
    const lower = url.toLowerCase();
    if (
      lower.startsWith("svg-inline://") ||
      lower.startsWith("canvas-inline://") ||
      lower.startsWith("mse-capture://") ||
      lower.startsWith("data:")
    ) {
      return "inline / embedded";
    }
    if (lower.startsWith("blob:")) {
      const inner = url.slice(5);
      try {
        const parsed = new URL(inner);
        return parsed.hostname ? parsed.hostname.toLowerCase() : "blob";
      } catch (_) {
        return "blob";
      }
    }
    if (lower.startsWith("http://") || lower.startsWith("https://")) {
      try {
        const parsed = new URL(url);
        return parsed.hostname ? parsed.hostname.toLowerCase() : "unknown";
      } catch (_) {
        return "unknown";
      }
    }
    return "inline / embedded";
  }

  function updateHostFilterOptions() {
    const hostCounts = new Map();
    for (const item of state.items) {
      const host = extractFilterHost(item);
      hostCounts.set(host, (hostCounts.get(host) || 0) + 1);
    }

    if (!state.isScanning && state.activeHost && !hostCounts.has(state.activeHost)) {
      state.activeHost = "";
    }

    if (!dom.hostFilterSelect) return;

    const sortedHosts = Array.from(hostCounts.entries()).sort((a, b) => {
      if (b[1] !== a[1]) return b[1] - a[1];
      return a[0].localeCompare(b[0]);
    });

    clearElement(dom.hostFilterSelect);

    const allOpt = document.createElement("option");
    allOpt.value = "";
    allOpt.textContent = `All hosts (${state.items.length})`;
    allOpt.selected = state.activeHost === "";
    dom.hostFilterSelect.appendChild(allOpt);

    for (const [host, count] of sortedHosts) {
      const opt = document.createElement("option");
      opt.value = host;
      opt.textContent = `${host} (${count})`;
      opt.selected = host === state.activeHost;
      dom.hostFilterSelect.appendChild(opt);
    }

    dom.hostFilterSelect.value = state.activeHost;
    dom.hostFilterSelect.disabled =
      state.isScanning || state.isStaging || state.items.length === 0;
    dom.hostFilterSelect.classList.toggle("is-active", Boolean(state.activeHost));
  }

  function updateSearchFilterUI() {
    const hasQuery = state.searchQuery.trim().length > 0;
    if (dom.searchFilterInput) {
      dom.searchFilterInput.disabled = state.isScanning || state.isStaging;
      dom.searchFilterInput.classList.toggle("is-active", hasQuery);
    }
    if (dom.clearSearchBtn) {
      dom.clearSearchBtn.hidden = state.searchQuery.length === 0;
      dom.clearSearchBtn.disabled = state.isScanning || state.isStaging;
    }
  }

  function hasActiveRefinementFilters() {
    return Boolean(
      state.hideCssBg || state.largeOnly || state.activeHost || state.searchQuery.trim()
    );
  }

  function itemMatchesSearchQuery(item, q) {
    if (!q) return true;
    const needle = q.toLowerCase();
    const ext = item.ext ? String(item.ext).toLowerCase() : "";
    const fields = [
      item.displayName,
      item.url,
      ext,
      ext ? `.${ext}` : "",
      item.mime,
      item.sourceType
    ];
    for (const val of fields) {
      if (typeof val === "string" && val.toLowerCase().includes(needle)) {
        return true;
      }
    }
    if (Array.isArray(item.tags)) {
      for (const tag of item.tags) {
        if (typeof tag === "string" && tag.toLowerCase().includes(needle)) {
          return true;
        }
      }
    }
    return false;
  }

  function isLargeOrKeptItem(item) {
    if (!item) return false;
    if (item.kind === "audio") return true;
    const w = typeof item.width === "number" ? item.width : 0;
    const h = typeof item.height === "number" ? item.height : 0;
    if (item.kind === "video" && w === 0 && h === 0) return true;
    return Math.max(w, h) >= 300;
  }

  function itemMatchesQuickToggles(item) {
    if (!item) return false;
    if (state.hideCssBg) {
      if (
        item.sourceType === "css-bg" ||
        (Array.isArray(item.tags) && item.tags.includes("CSS-BG"))
      ) {
        return false;
      }
    }
    if (state.largeOnly && !isLargeOrKeptItem(item)) {
      return false;
    }
    if (state.activeHost && extractFilterHost(item) !== state.activeHost) {
      return false;
    }
    const trimmedQuery = state.searchQuery.trim();
    if (trimmedQuery && !itemMatchesSearchQuery(item, trimmedQuery)) {
      return false;
    }
    return true;
  }

  function getFilteredItems() {
    let list =
      state.activeFilter === "all"
        ? state.items
        : state.items.filter((item) => item.kind === state.activeFilter);
    if (hasActiveRefinementFilters()) {
      list = list.filter(itemMatchesQuickToggles);
    }
    return list;
  }

  function pruneHiddenSelections() {
    if (!hasActiveRefinementFilters()) return;
    const byId = new Map();
    for (const item of state.items) {
      byId.set(item.id, item);
    }
    for (const selectedId of Array.from(state.selectedIds)) {
      const item = byId.get(selectedId);
      if (!item || !itemMatchesQuickToggles(item)) {
        state.selectedIds.delete(selectedId);
      }
    }
  }

  function updateMseCaptureButton() {
    if (dom.mseCaptureBtn) {
      dom.mseCaptureBtn.setAttribute(
        "aria-pressed",
        state.mseCaptureEnabled ? "true" : "false"
      );
      dom.mseCaptureBtn.classList.toggle("is-active", state.mseCaptureEnabled);
    }
    if (dom.mseCodecModeSelect) {
      dom.mseCodecModeSelect.hidden = !state.mseCaptureEnabled;
      dom.mseCodecModeSelect.value = state.mseCodecMode;
      dom.mseCodecModeSelect.disabled = state.isScanning || state.isStaging;
    }
  }

  function updateQuickToggleButtons() {
    if (dom.hideCssBgBtn) {
      dom.hideCssBgBtn.classList.toggle("is-active", state.hideCssBg);
      dom.hideCssBgBtn.setAttribute("aria-pressed", state.hideCssBg ? "true" : "false");
    }
    if (dom.largeOnlyBtn) {
      dom.largeOnlyBtn.classList.toggle("is-active", state.largeOnly);
      dom.largeOnlyBtn.setAttribute("aria-pressed", state.largeOnly ? "true" : "false");
    }
  }

  function getDownloadableItems(items) {
    return items.filter((item) => item.downloadable !== false);
  }

  function updateCategoryCounts() {
    let imgCount = 0;
    let vidCount = 0;
    let audCount = 0;
    for (const item of state.items) {
      if (item.kind === "image") imgCount += 1;
      else if (item.kind === "video") vidCount += 1;
      else if (item.kind === "audio") audCount += 1;
    }
    dom.countAll.textContent = String(state.items.length);
    dom.countImage.textContent = String(imgCount);
    dom.countVideo.textContent = String(vidCount);
    dom.countAudio.textContent = String(audCount);
  }

  function updateFilterTabButtons() {
    const tabs = [
      { el: dom.filterAll, key: "all" },
      { el: dom.filterImage, key: "image" },
      { el: dom.filterVideo, key: "video" },
      { el: dom.filterAudio, key: "audio" }
    ];
    for (const tab of tabs) {
      const active = state.activeFilter === tab.key;
      tab.el.classList.toggle("is-active", active);
      tab.el.setAttribute("aria-selected", active ? "true" : "false");
      tab.el.setAttribute("tabindex", active ? "0" : "-1");
    }
  }

  function syncStreamBanner(visibleItems) {
    const selectedItems = state.items.filter((item) => state.selectedIds.has(item.id));
    const hasStream =
      visibleItems.some((it) => isManifestStreamItem(it) && !isDrmProtectedItem(it)) ||
      selectedItems.some((it) => isManifestStreamItem(it) && !isDrmProtectedItem(it));
    dom.streamBannerText.textContent = STREAM_NOTICE_TEXT;
    dom.streamBanner.hidden = !hasStream;
  }

  function syncSelectionUI(visibleItems) {
    const filtered = visibleItems || getFilteredItems();
    const totalDownloadable = getDownloadableItems(state.items).length;
    const selectedCount = state.selectedIds.size;

    dom.selectionCount.textContent = `Selected: ${selectedCount} / ${totalDownloadable}`;

    const visibleDownloadable = getDownloadableItems(filtered);
    let visibleSelectedCount = 0;
    for (const item of visibleDownloadable) {
      if (state.selectedIds.has(item.id)) visibleSelectedCount += 1;
    }

    dom.selectAllCheckbox.disabled = state.isScanning || state.isStaging || visibleDownloadable.length === 0;
    dom.selectAllCheckbox.checked =
      visibleDownloadable.length > 0 && visibleSelectedCount === visibleDownloadable.length;
    dom.selectAllCheckbox.indeterminate =
      visibleSelectedCount > 0 && visibleSelectedCount < visibleDownloadable.length;

    dom.downloadSelectedBtn.disabled =
      state.isScanning || state.isStaging || selectedCount === 0;

    if (dom.hostFilterSelect) {
      dom.hostFilterSelect.disabled =
        state.isScanning || state.isStaging || state.items.length === 0;
    }
    updateSearchFilterUI();
    updateMseCaptureButton();

    if (!state.isStaging) {
      if (selectedCount >= 2) {
        dom.downloadSelectedLabel.textContent = `Download ZIP (${selectedCount})`;
      } else if (selectedCount === 1) {
        dom.downloadSelectedLabel.textContent = "Download Selected (1)";
      } else {
        dom.downloadSelectedLabel.textContent = "Download Selected";
      }
    }

    const nonDownloadableCount = filtered.length - visibleDownloadable.length;
    if (state.isScanning) {
      dom.footerMeta.textContent = "Scanning tab...";
    } else if (state.items.length === 0) {
      dom.footerMeta.textContent = "0 items";
    } else if (nonDownloadableCount > 0) {
      dom.footerMeta.textContent = `Showing ${filtered.length} (${nonDownloadableCount} unavailable)`;
    } else {
      dom.footerMeta.textContent = `Showing ${filtered.length} of ${state.items.length}`;
    }

    syncStreamBanner(filtered);
  }

  function formatByteSize(bytes) {
    if (typeof bytes !== "number" || !Number.isFinite(bytes) || bytes <= 0) return "";
    if (bytes < 1024) return `${Math.round(bytes)} B`;
    if (bytes < 1024 * 1024) return `${(bytes / 1024).toFixed(bytes < 10 * 1024 ? 1 : 0)} KB`;
    if (bytes < 1024 * 1024 * 1024) return `${(bytes / (1024 * 1024)).toFixed(1)} MB`;
    return `${(bytes / (1024 * 1024 * 1024)).toFixed(2)} GB`;
  }

  function createBadge(text, extraClass) {
    const span = document.createElement("span");
    span.className = extraClass ? `badge ${extraClass}` : "badge";
    span.textContent = text;
    return span;
  }

  function createThumbnailBox(item) {
    const box = document.createElement("div");
    box.className = "thumb-box";

    const candidateSrc = item.previewUrl || item.url || "";
    const isUnsafeScheme =
      candidateSrc.startsWith("svg-inline://") ||
      candidateSrc.startsWith("canvas-inline://") ||
      candidateSrc.startsWith("blob:");
    const canShowImg =
      Boolean(candidateSrc) &&
      !isUnsafeScheme &&
      (item.kind === "image" || (item.kind === "video" && Boolean(item.previewUrl)));

    if (canShowImg) {
      const img = document.createElement("img");
      img.className = "thumb-img";
      img.setAttribute("loading", "lazy");
      img.alt = "";
      img.src = candidateSrc;
      img.addEventListener("error", () => {
        clearElement(box);
        const fallbackKind =
          item.kind === "video" ? "video" : item.ext === "svg" ? "svg" : "image";
        box.appendChild(createAuthoredIcon(fallbackKind, 20));
      });
      box.appendChild(img);
    } else {
      const iconKind =
        item.kind === "video"
          ? "video"
          : item.kind === "audio"
          ? "audio"
          : item.ext === "svg"
          ? "svg"
          : "image";
      box.appendChild(createAuthoredIcon(iconKind, 20));
    }

    return box;
  }

  function buildMediaRow(item) {
    const li = document.createElement("li");
    const isDownloadable = item.downloadable !== false;
    const isSelected = isDownloadable && state.selectedIds.has(item.id);
    const noticeInfo = getItemNoticeInfo(item);

    li.className = "media-row";
    if (!isDownloadable) li.classList.add("is-disabled");
    if (isSelected) li.classList.add("is-selected");

    const checkbox = document.createElement("input");
    checkbox.type = "checkbox";
    checkbox.className = "ms-checkbox";
    checkbox.checked = isSelected;
    checkbox.disabled = !isDownloadable || state.isStaging;
    checkbox.setAttribute(
      "aria-label",
      isDownloadable
        ? `Select ${item.displayName}`
        : `${item.displayName} (${noticeInfo ? noticeInfo.text : "unavailable"})`
    );
    if (!isDownloadable && noticeInfo) {
      checkbox.title = noticeInfo.text;
    }

    checkbox.addEventListener("change", () => {
      if (!isDownloadable) {
        checkbox.checked = false;
        return;
      }
      if (checkbox.checked) {
        state.selectedIds.add(item.id);
      } else {
        state.selectedIds.delete(item.id);
      }
      li.classList.toggle("is-selected", checkbox.checked);
      syncSelectionUI();
    });

    const thumbBox = createThumbnailBox(item);

    const mainCol = document.createElement("div");
    mainCol.className = "item-main";

    const nameEl = document.createElement("div");
    nameEl.className = "item-name";
    nameEl.textContent = item.displayName;
    nameEl.title = item.displayName;
    mainCol.appendChild(nameEl);

    const subEl = document.createElement("div");
    subEl.className = "item-subtitle";
    const subtitle = formatSubtitle(item);
    subEl.textContent = subtitle;
    subEl.title = item.url;
    mainCol.appendChild(subEl);

    const badgesEl = document.createElement("div");
    badgesEl.className = "item-badges";

    const kindBadgeText =
      item.ext === "svg" || (item.tags && item.tags.includes("SVG"))
        ? "SVG"
        : item.kind.toUpperCase();
    badgesEl.appendChild(createBadge(kindBadgeText));

    if (item.ext) {
      badgesEl.appendChild(createBadge(`.${item.ext.toUpperCase()}`));
    } else if (item.mime) {
      badgesEl.appendChild(createBadge(item.mime.toUpperCase()));
    }

    if (item.width && item.height) {
      badgesEl.appendChild(createBadge(`${item.width}x${item.height}`, "badge-dim"));
    }

    const shownTags = new Set([kindBadgeText]);
    if (item.ext) shownTags.add(item.ext.toUpperCase());
    for (const tag of item.tags || []) {
      const upper = tag.toUpperCase();
      if (shownTags.has(upper)) continue;
      shownTags.add(upper);
      const extraCls =
        upper === "STREAM" || upper === "HLS" || upper === "DASH"
          ? "badge-stream"
          : upper === "MSE" || upper === "TAINTED" || upper === "DRM"
          ? "badge-disabled"
          : "";
      badgesEl.appendChild(createBadge(upper, extraCls));
    }

    if (isMseCapturedItem(item)) {
      if (item.hasVideoTrack === true && item.hasAudioTrack === true) {
        badgesEl.appendChild(createBadge("VIDEO+AUDIO", "badge-ready"));
      } else if (item.hasVideoTrack === true && item.hasAudioTrack === false) {
        badgesEl.appendChild(createBadge("VIDEO-ONLY", "badge-stream"));
      } else if (item.hasVideoTrack === false && item.hasAudioTrack === true) {
        badgesEl.appendChild(createBadge("AUDIO-ONLY"));
      }

      if (item.videoCodec && item.audioCodec) {
        badgesEl.appendChild(createBadge(`${item.videoCodec}+${item.audioCodec}`));
      } else if (item.videoCodec) {
        badgesEl.appendChild(createBadge(item.videoCodec));
      } else if (item.audioCodec) {
        badgesEl.appendChild(createBadge(item.audioCodec));
      }

      const sizeText = formatByteSize(item.capturedBytes);
      if (sizeText) {
        badgesEl.appendChild(createBadge(sizeText, "badge-dim"));
      }

      if (item.isPlaying) {
        badgesEl.appendChild(createBadge("PLAYING", "badge-stream"));
      } else if (item.isActiveDomVideo === false) {
        badgesEl.appendChild(createBadge("PRELOAD", "badge-disabled"));
      }
    }

    mainCol.appendChild(badgesEl);

    if (noticeInfo) {
      const noticeEl = document.createElement("div");
      const noticeClass =
        noticeInfo.tone === "stream"
          ? "is-stream"
          : noticeInfo.tone === "ready"
          ? "is-ready"
          : "is-unavailable";
      noticeEl.className = `item-notice ${noticeClass}`;
      noticeEl.appendChild(
        createAuthoredIcon(noticeInfo.tone === "unavailable" ? "blocked" : "info", 13)
      );
      const noticeSpan = document.createElement("span");
      noticeSpan.textContent = noticeInfo.text;
      noticeEl.appendChild(noticeSpan);
      mainCol.appendChild(noticeEl);
    }

    if (isDownloadable && isManifestStreamItem(item) && !isDrmProtectedItem(item)) {
      mainCol.appendChild(buildStreamControls(item));
    }

    li.appendChild(checkbox);
    li.appendChild(thumbBox);
    li.appendChild(mainCol);

    if (isDownloadable) {
      const actionsCol = document.createElement("div");
      actionsCol.className = "item-actions";

      const quickBtn = document.createElement("button");
      quickBtn.type = "button";
      quickBtn.className = "btn-quick-dl";
      quickBtn.title = `Download ${item.displayName}`;
      quickBtn.setAttribute("aria-label", `Download ${item.displayName}`);
      quickBtn.appendChild(createAuthoredIcon("download", 15));
      quickBtn.addEventListener("click", () => {
        handleSingleDownload(item, quickBtn);
      });

      actionsCol.appendChild(quickBtn);
      li.appendChild(actionsCol);
    }

    return li;
  }

  function renderMediaList() {
    updateCategoryCounts();
    updateFilterTabButtons();
    updateHostFilterOptions();
    updateSearchFilterUI();
    updateQuickToggleButtons();

    const filtered = getFilteredItems();
    clearElement(dom.mediaList);

    if (state.items.length === 0) {
      dom.emptyTitle.textContent = "No media items found";
      dom.emptyDesc.textContent =
        "Images smaller than 32x32 px and 1x1 tracking pixels are filtered out by default. Scroll lazy pages or rescan.";
      setViewportState("empty");
      syncSelectionUI(filtered);
      return;
    }

    if (filtered.length === 0) {
      const hasRefinements = hasActiveRefinementFilters();
      dom.emptyTitle.textContent = hasRefinements
        ? "No media matches current filters"
        : `No ${state.activeFilter} items found`;
      dom.emptyDesc.textContent = hasRefinements
        ? "No items matched the selected host, search filter, or quick toggles. Clear filters or switch back to All hosts."
        : "No media matched this category filter. Switch back to All or rescan the page.";
      setViewportState("empty");
      syncSelectionUI(filtered);
      return;
    }

    for (const item of filtered) {
      dom.mediaList.appendChild(buildMediaRow(item));
    }

    setViewportState("list");
    syncSelectionUI(filtered);
  }

  function formatVariantLabel(variant, idx) {
    if (!variant || typeof variant !== "object") return `Variant ${idx + 1}`;
    const parts = [];
    if (variant.resolution) {
      parts.push(String(variant.resolution));
    } else if (typeof variant.height === "number" && variant.height > 0) {
      parts.push(`${variant.height}p`);
    } else if (variant.label) {
      parts.push(String(variant.label));
    }
    if (typeof variant.bandwidth === "number" && variant.bandwidth > 0) {
      const mbps = (variant.bandwidth / 1000000).toFixed(1);
      parts.push(`${mbps} Mbps`);
    }
    if (variant.codecs && parts.length === 0) {
      parts.push(String(variant.codecs));
    }
    return parts.length > 0 ? parts.join(" \u2022 ") : `Variant ${idx + 1}`;
  }

  function buildStreamControls(item) {
    const wrap = document.createElement("div");
    wrap.className = "stream-controls";

    const select = document.createElement("select");
    select.className = "variant-select";
    select.setAttribute("aria-label", `Quality or format for ${item.displayName}`);
    select.disabled = state.isStaging || Boolean(item.isInspecting);

    const autoOpt = document.createElement("option");
    autoOpt.value = "__auto__";
    autoOpt.textContent = "Best quality (Auto -> .mp4)";
    select.appendChild(autoOpt);

    const variants = Array.isArray(item.inspectedVariants) ? item.inspectedVariants : [];
    for (let i = 0; i < variants.length; i += 1) {
      const opt = document.createElement("option");
      opt.value = String(i);
      opt.textContent = formatVariantLabel(variants[i], i);
      select.appendChild(opt);
    }

    const rawOpt = document.createElement("option");
    rawOpt.value = "__raw__";
    rawOpt.textContent = "Raw manifest (.m3u8/.mpd)";
    select.appendChild(rawOpt);

    if (item.downloadRawManifest) {
      select.value = "__raw__";
    } else if (
      typeof item.selectedVariantIndex === "number" &&
      item.selectedVariantIndex >= 0 &&
      item.selectedVariantIndex < variants.length
    ) {
      select.value = String(item.selectedVariantIndex);
    } else {
      select.value = "__auto__";
    }

    select.addEventListener("change", () => {
      if (select.value === "__raw__") {
        item.downloadRawManifest = true;
        item.selectedVariantIndex = null;
        item.selectedVariantUrl = null;
        item.selectedAudioUrl = null;
      } else if (select.value === "__auto__") {
        item.downloadRawManifest = false;
        item.selectedVariantIndex = null;
        item.selectedVariantUrl = null;
        item.selectedAudioUrl = null;
      } else {
        const idx = Number(select.value);
        const chosen = variants[idx];
        item.downloadRawManifest = false;
        item.selectedVariantIndex = Number.isFinite(idx) ? idx : null;
        item.selectedVariantUrl = chosen ? chosen.url || chosen.variantUrl || null : null;
        item.selectedAudioUrl = chosen ? chosen.audioUrl || null : null;
      }
    });

    const inspectBtn = document.createElement("button");
    inspectBtn.type = "button";
    inspectBtn.className = "btn btn-secondary btn-xs btn-inspect";
    inspectBtn.disabled = state.isStaging || Boolean(item.isInspecting);
    inspectBtn.textContent = item.isInspecting
      ? "Checking..."
      : Array.isArray(item.inspectedVariants)
      ? "Refresh"
      : "Qualities";
    inspectBtn.addEventListener("click", () => {
      inspectStreamVariants(item);
    });

    wrap.appendChild(select);
    wrap.appendChild(inspectBtn);
    return wrap;
  }

  async function inspectStreamVariants(item) {
    if (!item || item.isInspecting) return;
    item.isInspecting = true;
    showActionNotice("");
    renderMediaList();

    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "INSPECT_STREAM_VARIANTS",
        url: item.url,
        streamType: getStreamType(item),
        pageUrl: state.tabUrl,
        pageOrigin: extractOrigin(state.tabUrl)
      });

      item.isInspecting = false;

      if (res && res.drmProtected) {
        item.tags = ["STREAM", "DRM"];
        item.downloadable = false;
        item.reason = "drm-protected";
        state.selectedIds.delete(item.id);
        renderMediaList();
        return;
      }

      if (!res || !res.ok) {
        throw new Error((res && res.error) || "Could not inspect stream qualities.");
      }

      item.inspectedVariants = Array.isArray(res.variants) ? res.variants : [];
      if (res.streamType) {
        item.streamType = res.streamType;
      }
      if (item.inspectedVariants.length === 0) {
        showActionNotice("Single playlist stream — Auto mode will mux directly to .mp4.", "info");
      }
      renderMediaList();
    } catch (err) {
      item.isInspecting = false;
      showActionNotice(
        err && err.message ? err.message : "Failed to inspect stream variants.",
        "danger"
      );
      renderMediaList();
    }
  }

  function createEmptyErrorSummary() {
    return {
      forbidden: 0,
      corsBlocked: 0,
      drm: 0,
      expired: 0,
      cancelled: 0,
      tooLarge: 0,
      other: 0
    };
  }

  function classifyQueueError(errCode, summary) {
    const err = typeof errCode === "string" ? errCode : "";
    if (err === "cancelled" || err === "USER_CANCELED") {
      summary.cancelled += 1;
    } else if (err === "DRM_PROTECTED" || /\bDRM\b/i.test(err)) {
      summary.drm += 1;
    } else if (err === "transient-expired") {
      summary.expired += 1;
    } else if (err === "FALLBACK_TOO_LARGE") {
      summary.tooLarge += 1;
    } else if (err === "SERVER_FORBIDDEN_CORS") {
      summary.corsBlocked += 1;
      summary.forbidden += 1;
    } else if (/FORBIDDEN|403|401|UNAUTHORIZED|HOTLINK|REFERER/i.test(err)) {
      summary.forbidden += 1;
    } else {
      summary.other += 1;
    }
  }

  function normalizeErrorSummary(rawSummary, failedFallbackCount) {
    const out = createEmptyErrorSummary();
    if (rawSummary && typeof rawSummary === "object") {
      out.forbidden = typeof rawSummary.forbidden === "number" ? rawSummary.forbidden : 0;
      out.corsBlocked = typeof rawSummary.corsBlocked === "number" ? rawSummary.corsBlocked : 0;
      out.drm = typeof rawSummary.drm === "number" ? rawSummary.drm : 0;
      out.expired = typeof rawSummary.expired === "number" ? rawSummary.expired : 0;
      out.cancelled = typeof rawSummary.cancelled === "number" ? rawSummary.cancelled : 0;
      out.tooLarge = typeof rawSummary.tooLarge === "number" ? rawSummary.tooLarge : 0;
      out.other = typeof rawSummary.other === "number" ? rawSummary.other : 0;
      return out;
    }
    if (failedFallbackCount > 0) {
      out.other = failedFallbackCount;
    }
    return out;
  }

  function normalizeStreamProgress(rawProgress) {
    if (!rawProgress || typeof rawProgress !== "object") return null;
    const percent =
      typeof rawProgress.percent === "number" && Number.isFinite(rawProgress.percent)
        ? Math.max(0, Math.min(100, Math.round(rawProgress.percent)))
        : 0;
    const fetchedSegments =
      typeof rawProgress.fetchedSegments === "number" ? rawProgress.fetchedSegments : 0;
    const totalSegments =
      typeof rawProgress.totalSegments === "number" ? rawProgress.totalSegments : 0;
    return {
      percent,
      fetchedSegments,
      totalSegments,
      phase: typeof rawProgress.phase === "string" ? rawProgress.phase : ""
    };
  }

  function normalizeQueueSummary(raw) {
    if (!raw || typeof raw !== "object") return null;

    let itemSummary = null;
    let itemRecovered = 0;
    let itemSplitTracks = 0;
    let itemStreamProgress = null;
    if (Array.isArray(raw.items)) {
      itemSummary = createEmptyErrorSummary();
      for (const entry of raw.items) {
        if (!entry) continue;
        if (entry.splitTracks === true) {
          itemSplitTracks += 1;
        }
        if (entry.status === "done" && entry.fallbackRecovered === true) {
          itemRecovered += 1;
        } else if (entry.status === "error") {
          classifyQueueError(entry.error, itemSummary);
        } else if (entry.status === "downloading" && !itemStreamProgress && entry.streamProgress) {
          itemStreamProgress = normalizeStreamProgress(entry.streamProgress);
        }
      }
    }

    const activeStreamProgress = raw.activeStreamProgress
      ? normalizeStreamProgress(raw.activeStreamProgress)
      : itemStreamProgress;

    if (typeof raw.total === "number" && typeof raw.completed === "number") {
      const failed = typeof raw.failed === "number" ? raw.failed : 0;
      return {
        jobId: raw.jobId || null,
        folder: raw.folder || "media_sieve",
        mode: raw.mode || null,
        zipFilename: raw.zipFilename || null,
        zipPhase: raw.zipPhase || null,
        zipBytesWritten: typeof raw.zipBytesWritten === "number" ? raw.zipBytesWritten : 0,
        status: raw.status || "idle",
        total: raw.total,
        completed: raw.completed,
        failed,
        pending: typeof raw.pending === "number" ? raw.pending : 0,
        downloading: typeof raw.downloading === "number" ? raw.downloading : 0,
        recovered: typeof raw.recovered === "number" ? raw.recovered : itemRecovered,
        splitTracks: typeof raw.splitTracks === "number" ? raw.splitTracks : itemSplitTracks,
        activeStreamProgress,
        errorSummary: raw.errorSummary
          ? normalizeErrorSummary(raw.errorSummary, failed)
          : itemSummary || normalizeErrorSummary(null, failed)
      };
    }

    if (Array.isArray(raw.items)) {
      let completed = 0;
      let failed = 0;
      let pending = 0;
      let downloading = 0;
      for (const entry of raw.items) {
        if (!entry) continue;
        if (entry.status === "done") completed += 1;
        else if (entry.status === "error") failed += 1;
        else if (entry.status === "downloading") downloading += 1;
        else pending += 1;
      }
      return {
        jobId: raw.jobId || null,
        folder: raw.folder || "media_sieve",
        mode: raw.mode || null,
        zipFilename: raw.zipFilename || null,
        zipPhase: raw.zipPhase || null,
        zipBytesWritten: typeof raw.zipBytesWritten === "number" ? raw.zipBytesWritten : 0,
        status: raw.status || (pending + downloading > 0 ? "running" : "completed"),
        total: raw.items.length,
        completed,
        failed,
        pending,
        downloading,
        recovered: typeof raw.recovered === "number" ? raw.recovered : itemRecovered,
        splitTracks: typeof raw.splitTracks === "number" ? raw.splitTracks : itemSplitTracks,
        activeStreamProgress,
        errorSummary: raw.errorSummary
          ? normalizeErrorSummary(raw.errorSummary, failed)
          : itemSummary || createEmptyErrorSummary()
      };
    }
    return null;
  }

  function formatQueueDiagnosticSubtext(q) {
    if (q.status === "running") {
      const sp = q.activeStreamProgress;
      if (q.mode === "zip") {
        if (q.zipPhase === "saving") {
          return ["Saving .zip...", formatByteSize(q.zipBytesWritten)]
            .filter(Boolean)
            .join(" \u2022 ");
        }
        return [
          `Packed ${q.completed} / ${q.total}`,
          formatByteSize(q.zipBytesWritten),
          sp ? `Stream ${sp.percent}% (${sp.fetchedSegments}/${sp.totalSegments})` : "",
          q.recovered > 0 ? `${q.recovered} rescued` : ""
        ]
          .filter(Boolean)
          .join(" \u2022 ");
      }
      const streamPart = sp
        ? `Streaming ${sp.percent}% (${sp.fetchedSegments}/${sp.totalSegments} segments)`
        : "";
      const base = `Active: ${q.downloading} \u2022 Queued: ${q.pending}`;
      const rescuedPart = q.recovered > 0 ? `${q.recovered} rescued via page` : "";
      return [streamPart, base, rescuedPart].filter(Boolean).join(" \u2022 ");
    }

    if (q.failed > 0) {
      const es = q.errorSummary || createEmptyErrorSummary();
      if (es.cancelled === q.failed) {
        return `${es.cancelled} item(s) cancelled.`;
      }

      const extras = [];
      const directForbidden = Math.max(0, es.forbidden - es.corsBlocked);

      if (es.drm > 0) {
        if (es.corsBlocked > 0) extras.push(`${es.corsBlocked} CORS`);
        if (directForbidden > 0) extras.push(`${directForbidden} HTTP 403`);
        if (es.tooLarge > 0) extras.push(`${es.tooLarge} >24MB limit`);
        if (es.expired > 0) extras.push(`${es.expired} expired`);
        if (es.cancelled > 0) extras.push(`${es.cancelled} cancelled`);
        if (es.other > 0) extras.push(`${es.other} other`);
        const suffix = extras.length > 0 ? ` (${extras.join(", ")})` : "";
        return `${es.drm} stream(s) protected by DRM (EME/Widevine/FairPlay/SAMPLE-AES) \u2014 browser decryption is unsupported${suffix}.`;
      }

      if (es.corsBlocked > 0) {
        if (directForbidden > 0) extras.push(`${directForbidden} HTTP 403`);
        if (es.tooLarge > 0) extras.push(`${es.tooLarge} >24MB limit`);
        if (es.expired > 0) extras.push(`${es.expired} expired`);
        if (es.cancelled > 0) extras.push(`${es.cancelled} cancelled`);
        if (es.other > 0) extras.push(`${es.other} other`);
        const suffix = extras.length > 0 ? ` (${extras.join(", ")})` : "";
        return `CDN blocked direct download (SERVER_FORBIDDEN / hotlink) and cross-origin page fetch (CORS) for ${es.corsBlocked} item(s)${suffix}.`;
      }

      if (es.forbidden > 0) {
        if (es.tooLarge > 0) extras.push(`${es.tooLarge} >24MB limit`);
        if (es.expired > 0) extras.push(`${es.expired} expired`);
        if (es.cancelled > 0) extras.push(`${es.cancelled} cancelled`);
        if (es.other > 0) extras.push(`${es.other} other`);
        const suffix = extras.length > 0 ? ` (${extras.join(", ")})` : "";
        return `Server/CDN rejected ${es.forbidden} item(s) (SERVER_FORBIDDEN / hotlink protection)${suffix}.`;
      }

      const parts = [];
      if (es.tooLarge > 0) parts.push(`${es.tooLarge} item(s) exceeded 24 MB fallback limit`);
      if (es.expired > 0) parts.push(`${es.expired} staged payload(s) expired after Service Worker sleep`);
      if (es.cancelled > 0) parts.push(`${es.cancelled} item(s) cancelled`);
      if (es.other > 0) parts.push(`${es.other} item(s) failed`);
      if (parts.length > 0) {
        return `${parts.join("; ")}.`;
      }
      return `${q.failed} item(s) could not be downloaded or were cancelled.`;
    }

    if (q.splitTracks > 0) {
      return q.mode === "zip"
        ? "Mixed codecs packed as separate video + audio files in ZIP."
        : "Mixed codecs saved as separate video + audio files.";
    }

    if (q.recovered > 0) {
      return `Saved ${q.recovered} hotlink-protected item(s) via page-context fallback.`;
    }

    return "";
  }

  function renderQueueBanner(rawQueue) {
    const q = normalizeQueueSummary(rawQueue);
    state.lastQueue = q;

    if (!q || q.total === 0) {
      dom.queueBanner.hidden = true;
      return;
    }

    if (q.status !== "running" && state.queueDismissedJobId && state.queueDismissedJobId === q.jobId) {
      dom.queueBanner.hidden = true;
      return;
    }

    dom.queueBanner.hidden = false;
    dom.queueFolder.textContent =
      q.mode === "zip" ? q.zipFilename || `${q.folder}.zip` : `${q.folder}/`;
    dom.queueFolder.title = dom.queueFolder.textContent;
    dom.queueCounts.textContent = `${q.completed} / ${q.total}${
      q.failed > 0 ? ` (${q.failed} failed)` : ""
    }`;

    if (q.status === "running" && q.mode === "zip") {
      if (q.zipPhase === "saving") {
        dom.queueProgress.max = 100;
        dom.queueProgress.value = 100;
      } else {
        const totalUnits = Math.max(1, q.total) * 100;
        const completedUnits = (q.completed + q.failed) * 100;
        dom.queueProgress.max = totalUnits;
        dom.queueProgress.value = Math.min(
          totalUnits,
          completedUnits + (q.activeStreamProgress ? q.activeStreamProgress.percent : 0)
        );
      }
    } else if (q.status === "running" && q.activeStreamProgress) {
      const sp = q.activeStreamProgress;
      const totalUnits = Math.max(1, q.total) * 100;
      const completedUnits = (q.completed + q.failed) * 100;
      dom.queueProgress.max = totalUnits;
      dom.queueProgress.value = Math.min(totalUnits, completedUnits + sp.percent);
    } else {
      dom.queueProgress.max = Math.max(1, q.total);
      dom.queueProgress.value = Math.min(q.total, q.completed + q.failed);
    }

    const es = q.errorSummary || createEmptyErrorSummary();
    dom.queueStatusPill.classList.remove("is-active", "is-done", "is-error");
    if (q.status === "running") {
      if (q.mode === "zip") {
        dom.queueStatusPill.textContent = q.zipPhase === "saving" ? "Saving ZIP" : "Packing ZIP";
      } else {
        dom.queueStatusPill.textContent = "Downloading";
      }
      dom.queueStatusPill.classList.add("is-active");
      dom.cancelQueueBtn.hidden = false;
      dom.cancelQueueBtn.disabled = false;
      dom.dismissQueueBtn.hidden = true;
    } else if (q.failed > 0) {
      dom.queueStatusPill.textContent =
        es.cancelled === q.failed && q.completed === 0 ? "Cancelled" : "Completed with errors";
      dom.queueStatusPill.classList.add("is-error");
      dom.cancelQueueBtn.hidden = true;
      dom.dismissQueueBtn.hidden = false;
    } else {
      dom.queueStatusPill.textContent = "Completed";
      dom.queueStatusPill.classList.add("is-done");
      dom.cancelQueueBtn.hidden = true;
      dom.dismissQueueBtn.hidden = false;
    }

    const diagnosticText = formatQueueDiagnosticSubtext(q);
    if (diagnosticText) {
      dom.queueSubtext.textContent = diagnosticText;
      dom.queueSubtext.hidden = false;
    } else {
      dom.queueSubtext.hidden = true;
      dom.queueSubtext.textContent = "";
    }
  }

  async function hydrateQueueStatus() {
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "GET_QUEUE_STATUS"
      });
      if (res && res.ok) {
        renderQueueBanner(res.queue || null);
      }
    } catch (_) {
      // Background may not have active queue yet; ignore safely
    }
  }

  function isTransientStagingItem(item) {
    if (!item) return false;
    if (item.needsFrameExtract === true) return true;
    return (
      typeof item.url === "string" &&
      item.url.startsWith("data:") &&
      item.url.length > MAX_CACHE_DATA_URI_BYTES
    );
  }

  async function stagePayloadWithFallback({ base64, textUtf8, dataUrl, mime, ext }) {
    const tokenId = generateTokenId();
    const offscreenPayload = {
      tokenId,
      mime: mime || null,
      ext: ext || null
    };
    if (typeof base64 === "string" && base64.length > 0) {
      offscreenPayload.base64 = base64;
    }
    if (typeof textUtf8 === "string" && textUtf8.length > 0) {
      offscreenPayload.textUtf8 = textUtf8;
    }
    if (
      typeof dataUrl === "string" &&
      dataUrl.length > 0 &&
      (!offscreenPayload.base64 || offscreenPayload.base64.length <= 8 * 1024 * 1024)
    ) {
      offscreenPayload.dataUrl = dataUrl;
    }

    try {
      const offscreenRes = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "STAGE_OFFSCREEN_PAYLOAD",
        payload: offscreenPayload
      });
      if (offscreenRes && offscreenRes.ok && offscreenRes.transientUrl) {
        return offscreenRes.transientUrl;
      }
    } catch (_) {
      // Fallback cleanly to legacy STAGE_TRANSIENT_PAYLOAD
    }

    if (!dataUrl || typeof dataUrl !== "string") {
      throw new Error("Failed to stage extracted payload");
    }

    const stageRes = await invokeChromeAsync(chrome.runtime, "sendMessage", {
      type: "STAGE_TRANSIENT_PAYLOAD",
      payload: {
        tokenId,
        dataUrl,
        mime: mime || null,
        ext: ext || null
      }
    });

    if (!stageRes || !stageRes.ok || !stageRes.transientUrl) {
      throw new Error((stageRes && stageRes.error) || "Failed to stage payload");
    }
    return stageRes.transientUrl;
  }

  function buildQueueInputItem(item, url, extOverride, mimeOverride) {
    return {
      id: item.id,
      url,
      displayName: item.displayName,
      ext: extOverride !== undefined ? extOverride : item.ext || null,
      mime: mimeOverride !== undefined ? mimeOverride : item.mime || null,
      kind: item.kind,
      tabId: state.tabId,
      frameId: typeof item.frameId === "number" ? item.frameId : 0,
      localId: item.localId || null,
      pageUrl: state.tabUrl,
      pageOrigin: extractOrigin(state.tabUrl),
      streamType: getStreamType(item),
      variantUrl: item.selectedVariantUrl || null,
      audioUrl: item.selectedAudioUrl || null,
      downloadRawManifest: Boolean(item.downloadRawManifest),
      captureId: item.captureId || null
    };
  }

  async function prepareQueueItem(item) {
    if (item.needsFrameExtract === true) {
      const extractRes = await invokeChromeAsync(
        chrome.tabs,
        "sendMessage",
        state.tabId,
        { type: "EXTRACT_FRAME_PAYLOAD", localId: item.localId },
        { frameId: typeof item.frameId === "number" ? item.frameId : 0 }
      );

      if (
        !extractRes ||
        !extractRes.ok ||
        (!extractRes.dataUrl && !extractRes.base64 && !extractRes.textUtf8)
      ) {
        throw new Error(
          (extractRes && extractRes.error) || `Could not extract ${item.displayName}`
        );
      }

      const mime = extractRes.mime || item.mime || null;
      const ext = extractRes.ext || item.ext || null;
      const stagedUrl = await stagePayloadWithFallback({
        base64: extractRes.base64,
        textUtf8: extractRes.textUtf8,
        dataUrl: extractRes.dataUrl,
        mime,
        ext
      });

      const byteLength =
        typeof extractRes.byteLength === "number"
          ? extractRes.byteLength
          : extractRes.dataUrl
          ? extractRes.dataUrl.length
          : extractRes.base64
          ? extractRes.base64.length
          : extractRes.textUtf8.length;

      return {
        queueItem: buildQueueInputItem(item, stagedUrl, ext, mime),
        byteLength
      };
    }

    if (
      typeof item.url === "string" &&
      item.url.startsWith("data:") &&
      item.url.length > MAX_CACHE_DATA_URI_BYTES
    ) {
      const stagedUrl = await stagePayloadWithFallback({
        dataUrl: item.url,
        mime: item.mime,
        ext: item.ext
      });
      return {
        queueItem: buildQueueInputItem(item, stagedUrl),
        byteLength: item.url.length
      };
    }

    return {
      queueItem: buildQueueInputItem(item, item.url),
      byteLength: 0
    };
  }

  async function handleSingleDownload(item, triggerBtn) {
    if (!item || item.downloadable === false) return;
    showActionNotice("");
    if (triggerBtn) triggerBtn.disabled = true;

    try {
      const { queueItem } = await prepareQueueItem(item);
      state.queueDismissedJobId = null;
      const singlePayload = {
        tabId: state.tabId,
        pageTitle: state.pageTitle,
        pageHostname: state.pageHostname,
        pageUrl: state.tabUrl,
        pageOrigin: extractOrigin(state.tabUrl),
        item: queueItem
      };
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "DOWNLOAD_SINGLE",
        ...singlePayload,
        payload: singlePayload
      });
      if (!res || !res.ok) {
        throw new Error((res && res.error) || "Download request failed");
      }
      if (res.queue) {
        renderQueueBanner(res.queue);
      }
    } catch (err) {
      showActionNotice(err && err.message ? err.message : "Failed to queue download.");
    } finally {
      if (triggerBtn) triggerBtn.disabled = false;
    }
  }

  async function waitForTransientHeadroom(neededSlots = 1, neededBytes = 0) {
    for (let attempt = 0; attempt < 120; attempt += 1) {
      try {
        const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
          type: "GET_QUEUE_STATUS"
        });
        if (res && res.transient && typeof res.transient.count === "number") {
          const t = res.transient;
          const maxSlots = typeof t.max === "number" ? t.max : 128;
          const curBytes = typeof t.bytes === "number" ? t.bytes : 0;
          const maxBytes = typeof t.maxBytes === "number" ? t.maxBytes : 48 * 1024 * 1024;
          const effectiveSlots = Math.min(neededSlots, maxSlots);
          const effectiveBytes = Math.min(neededBytes, maxBytes);
          if (t.count + effectiveSlots <= maxSlots && curBytes + effectiveBytes <= maxBytes) {
            return;
          }
        } else {
          const q = res && res.queue ? normalizeQueueSummary(res.queue) : null;
          if (!q || q.status !== "running" || q.pending <= 16) {
            return;
          }
        }
      } catch (_) {
        return;
      }
      await new Promise((r) => setTimeout(r, 250));
    }
  }

  async function handleBatchDownload() {
    if (state.isScanning || state.isStaging) return;
    const selectedItems = state.items.filter(
      (item) => state.selectedIds.has(item.id) && item.downloadable !== false
    );
    if (selectedItems.length === 0) return;

    showActionNotice("");
    state.isStaging = true;
    state.queueDismissedJobId = null;
    syncSelectionUI();

    const failedItems = [];
    const extractTotal = selectedItems.filter(isTransientStagingItem).length;
    let stagedDone = 0;
    let activeBatchJobId = null;
    let batchSealed = false;
    let preparedChunk = [];
    let chunkTransientCount = 0;
    let chunkTransientBytes = 0;

    async function flushPreparedChunk(isFinalChunk = false) {
      if (preparedChunk.length === 0) return;
      const itemsToSend = preparedChunk;
      preparedChunk = [];
      chunkTransientCount = 0;
      chunkTransientBytes = 0;

      dom.downloadSelectedLabel.textContent = "Queueing...";
      const batchPayload = {
        tabId: state.tabId,
        pageTitle: state.pageTitle,
        pageHostname: state.pageHostname,
        pageUrl: state.tabUrl,
        pageOrigin: extractOrigin(state.tabUrl),
        items: itemsToSend,
        expectedTotal: selectedItems.length,
        appendToJobId: activeBatchJobId,
        isFinalChunk: Boolean(isFinalChunk)
      };
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "ENQUEUE_DOWNLOADS",
        ...batchPayload,
        payload: batchPayload
      });
      if (!res || !res.ok) {
        throw new Error((res && res.error) || "Failed to enqueue downloads");
      }
      if (!activeBatchJobId && res.queue && res.queue.jobId) {
        activeBatchJobId = res.queue.jobId;
      }
      if (isFinalChunk) {
        batchSealed = true;
      }
      if (res.queue) {
        renderQueueBanner(res.queue);
      }
    }

    try {
      for (let i = 0; i < selectedItems.length; i += 1) {
        const item = selectedItems[i];

        if (!isTransientStagingItem(item)) {
          preparedChunk.push(buildQueueInputItem(item, item.url));
          continue;
        }

        if (
          chunkTransientCount >= MAX_TRANSIENT_BATCH ||
          (chunkTransientCount > 0 && chunkTransientBytes >= MAX_CHUNK_TRANSIENT_BYTES)
        ) {
          await flushPreparedChunk(false);
        }

        if (activeBatchJobId && chunkTransientCount === 0) {
          let upcomingExtract = 0;
          for (let j = i; j < selectedItems.length && upcomingExtract < MAX_TRANSIENT_BATCH; j += 1) {
            if (isTransientStagingItem(selectedItems[j])) {
              upcomingExtract += 1;
            }
          }
          const initialBytes =
            typeof item.url === "string" && item.url.startsWith("data:") ? item.url.length : 0;
          await waitForTransientHeadroom(Math.max(1, upcomingExtract), initialBytes);
        }

        stagedDone += 1;
        dom.downloadSelectedLabel.textContent = `Staging ${stagedDone} / ${extractTotal}...`;
        try {
          const { queueItem, byteLength } = await prepareQueueItem(item);
          preparedChunk.push(queueItem);
          chunkTransientCount += 1;
          chunkTransientBytes += byteLength;
        } catch (err) {
          failedItems.push({
            name: item.displayName,
            error: err && err.message ? err.message : "Extraction failed"
          });
        }
      }

      if (preparedChunk.length > 0) {
        await flushPreparedChunk(true);
      } else if (activeBatchJobId) {
        const sealRes = await invokeChromeAsync(chrome.runtime, "sendMessage", {
          type: "SEAL_ZIP_QUEUE",
          jobId: activeBatchJobId
        });
        if (!sealRes || !sealRes.ok) {
          throw new Error((sealRes && sealRes.error) || "Failed to seal ZIP queue");
        }
        batchSealed = true;
        if (sealRes.queue) {
          renderQueueBanner(sealRes.queue);
        }
      }

      if (failedItems.length > 0) {
        showActionNotice(
          `${failedItems.length} item(s) could not be extracted (${failedItems[0].name}: ${failedItems[0].error}).`
        );
      }
    } catch (err) {
      if (activeBatchJobId && !batchSealed) {
        try {
          const sealRes = await invokeChromeAsync(chrome.runtime, "sendMessage", {
            type: "SEAL_ZIP_QUEUE",
            jobId: activeBatchJobId
          });
          if (sealRes && sealRes.ok) {
            batchSealed = true;
            if (sealRes.queue) {
              renderQueueBanner(sealRes.queue);
            }
          }
        } catch (_) {
          // Best-effort seal so background never hangs
        }
      }
      showActionNotice(err && err.message ? err.message : "Failed to enqueue selected downloads.");
    } finally {
      state.isStaging = false;
      syncSelectionUI();
    }
  }

  async function handleCancelQueue() {
    dom.cancelQueueBtn.disabled = true;
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "CANCEL_QUEUE"
      });
      if (res && res.queue) {
        renderQueueBanner(res.queue);
      }
    } catch (err) {
      showActionNotice(err && err.message ? err.message : "Failed to cancel active queue.");
      dom.cancelQueueBtn.disabled = false;
    }
  }

  async function fetchSniffedMedia(tabId) {
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "GET_SNIFFED_MEDIA",
        tabId
      });
      if (res && res.ok && Array.isArray(res.items)) {
        return res.items;
      }
    } catch (_) {
      // Environments without GET_SNIFFED_MEDIA remain compatible
    }
    return [];
  }

  async function hydrateMseCaptureStatus(tabId) {
    if (!dom.mseCaptureBtn || typeof tabId !== "number") return;
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "GET_MSE_CAPTURE_STATUS",
        tabId,
        pageUrl: state.tabUrl
      });
      state.mseCaptureEnabled = Boolean(res && res.ok && res.enabled);
      if (res && res.ok && (res.codecMode === "mp4" || res.codecMode === "all")) {
        state.mseCodecMode = res.codecMode;
      }
    } catch (_) {
      state.mseCaptureEnabled = false;
    }
    updateMseCaptureButton();
  }

  async function handleEnableMseCapture() {
    if (!dom.mseCaptureBtn || typeof state.tabId !== "number") return;
    const nextEnabled = !state.mseCaptureEnabled;
    dom.mseCaptureBtn.disabled = true;
    if (dom.mseCodecModeSelect) dom.mseCodecModeSelect.disabled = true;
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "ENABLE_MSE_CAPTURE",
        tabId: state.tabId,
        pageUrl: state.tabUrl,
        enabled: nextEnabled,
        codecMode: state.mseCodecMode
      });
      if (!res || !res.ok) {
        throw new Error(
          (res && res.error) ||
            (nextEnabled
              ? "Could not enable MSE capture on this tab."
              : "Could not disable MSE capture on this tab.")
        );
      }
      state.mseCaptureEnabled = typeof res.enabled === "boolean" ? res.enabled : nextEnabled;
      if (res.codecMode === "mp4" || res.codecMode === "all") {
        state.mseCodecMode = res.codecMode;
      }
      updateMseCaptureButton();
      if (state.mseCaptureEnabled) {
        showActionNotice(
          "MSE capture enabled (document_start) \u2014 play/reload video then click Rescan.",
          "info"
        );
      } else {
        showActionNotice("MSE capture disabled for this site.", "info");
      }
    } catch (err) {
      showActionNotice(
        err && err.message ? err.message : "Failed to update MSE capture.",
        "danger"
      );
    } finally {
      dom.mseCaptureBtn.disabled = false;
      updateMseCaptureButton();
    }
  }

  async function handleMseCodecModeChange() {
    if (!dom.mseCodecModeSelect) return;
    const codecMode = dom.mseCodecModeSelect.value === "mp4" ? "mp4" : "all";
    state.mseCodecMode = codecMode;
    updateMseCaptureButton();
    try {
      const res = await invokeChromeAsync(chrome.runtime, "sendMessage", {
        type: "SET_MSE_CODEC_MODE",
        tabId: state.tabId,
        pageUrl: state.tabUrl,
        codecMode
      });
      if (!res || !res.ok) {
        throw new Error((res && res.error) || "Could not update MSE codec preference.");
      }
      if (res.codecMode === "mp4" || res.codecMode === "all") {
        state.mseCodecMode = res.codecMode;
        updateMseCaptureButton();
      }
      showActionNotice(
        codecMode === "mp4"
          ? "MSE codec preference set to Prefer MP4 \u2014 reload the tab if the player already loaded WebM."
          : "MSE codec preference set to All Codecs \u2014 reload the tab if needed for the player to switch containers.",
        "info"
      );
    } catch (err) {
      showActionNotice(
        err && err.message ? err.message : "Failed to update MSE codec preference.",
        "danger"
      );
    }
  }

  async function scanActiveTab() {
    state.scanToken += 1;
    const myToken = state.scanToken;

    state.isScanning = true;
    state.items = [];
    state.selectedIds.clear();
    dom.rescanBtn.disabled = true;
    if (dom.mseCaptureBtn) dom.mseCaptureBtn.disabled = true;
    showActionNotice("");
    dom.streamBanner.hidden = true;
    setViewportState("loading");
    updateCategoryCounts();
    updateHostFilterOptions();
    updateSearchFilterUI();
    syncSelectionUI([]);

    try {
      const tabs = await invokeChromeAsync(chrome.tabs, "query", {
        active: true,
        currentWindow: true
      });
      if (myToken !== state.scanToken) return;

      const tab = Array.isArray(tabs) ? tabs[0] : null;
      if (!tab || typeof tab.id !== "number") {
        dom.pageContext.textContent = "No active tab";
        setViewportState("error", "Could not detect an active browser tab.", true);
        return;
      }

      const prevTabUrl = state.tabUrl;
      state.tabId = tab.id;
      state.tabUrl = tab.url || tab.pendingUrl || "";
      if (prevTabUrl && state.tabUrl !== prevTabUrl) {
        state.activeHost = "";
        state.searchQuery = "";
        if (dom.searchFilterInput) {
          dom.searchFilterInput.value = "";
        }
      }
      state.pageTitle = tab.title || extractHostname(state.tabUrl) || "media_sieve";
      state.pageHostname = extractHostname(state.tabUrl) || state.pageTitle;
      dom.pageContext.textContent = state.pageHostname || state.pageTitle;

      const restrictedMsg = getRestrictedUrlError(state.tabUrl);
      if (restrictedMsg) {
        state.mseCaptureEnabled = false;
        updateMseCaptureButton();
        setViewportState("error", restrictedMsg, false);
        return;
      }

      const [injectionResults, sniffedItems] = await Promise.all([
        invokeChromeAsync(chrome.scripting, "executeScript", {
          target: { tabId: tab.id, allFrames: true },
          files: ["content.js"]
        }),
        fetchSniffedMedia(tab.id),
        hydrateMseCaptureStatus(tab.id)
      ]);

      if (myToken !== state.scanToken) return;

      const merged = mergeFrameResults(injectionResults, tab, sniffedItems);
      state.pageTitle = merged.pageTitle;
      state.pageHostname = merged.pageHostname;
      state.items = merged.items;
      if (
        state.activeHost &&
        !state.items.some((item) => extractFilterHost(item) === state.activeHost)
      ) {
        state.activeHost = "";
      }
      pruneHiddenSelections();
      dom.pageContext.textContent = merged.pageHostname || merged.pageTitle;

      await writeSessionScanCache(tab.id, state.tabUrl, merged);
      if (myToken !== state.scanToken) return;

      renderMediaList();
    } catch (err) {
      if (myToken !== state.scanToken) return;
      setViewportState("error", formatScanError(err, state.tabUrl), true);
    } finally {
      if (myToken === state.scanToken) {
        state.isScanning = false;
        dom.rescanBtn.disabled = false;
        if (dom.mseCaptureBtn && !getRestrictedUrlError(state.tabUrl)) {
          dom.mseCaptureBtn.disabled = false;
        }
        updateHostFilterOptions();
        updateSearchFilterUI();
        syncSelectionUI();
      }
    }
  }

  function bindEvents() {
    if (dom.mseCaptureBtn) {
      dom.mseCaptureBtn.addEventListener("click", () => {
        handleEnableMseCapture();
      });
    }
    if (dom.mseCodecModeSelect) {
      dom.mseCodecModeSelect.addEventListener("change", () => {
        handleMseCodecModeChange();
      });
    }
    dom.rescanBtn.addEventListener("click", () => {
      scanActiveTab();
    });
    dom.emptyRescanBtn.addEventListener("click", () => {
      scanActiveTab();
    });
    dom.errorRetryBtn.addEventListener("click", () => {
      scanActiveTab();
    });

    const filterButtons = [
      dom.filterAll,
      dom.filterImage,
      dom.filterVideo,
      dom.filterAudio
    ];
    for (let idx = 0; idx < filterButtons.length; idx += 1) {
      const btn = filterButtons[idx];
      btn.addEventListener("click", () => {
        const nextFilter = btn.getAttribute("data-filter") || "all";
        if (nextFilter === state.activeFilter) return;
        state.activeFilter = nextFilter;
        renderMediaList();
      });
      btn.addEventListener("keydown", (evt) => {
        if (!evt || !evt.key) return;
        let nextIdx = -1;
        if (evt.key === "ArrowRight") nextIdx = (idx + 1) % filterButtons.length;
        else if (evt.key === "ArrowLeft") nextIdx = (idx - 1 + filterButtons.length) % filterButtons.length;
        else if (evt.key === "Home") nextIdx = 0;
        else if (evt.key === "End") nextIdx = filterButtons.length - 1;
        if (nextIdx < 0) return;

        if (typeof evt.preventDefault === "function") evt.preventDefault();
        const targetBtn = filterButtons[nextIdx];
        if (!targetBtn) return;
        const nextFilter = targetBtn.getAttribute("data-filter") || "all";
        state.activeFilter = nextFilter;
        renderMediaList();
        if (typeof targetBtn.focus === "function") {
          targetBtn.focus();
        }
      });
    }

    dom.selectAllCheckbox.addEventListener("change", () => {
      const visibleDownloadable = getDownloadableItems(getFilteredItems());
      if (visibleDownloadable.length === 0) return;

      const allSelected = visibleDownloadable.every((it) => state.selectedIds.has(it.id));
      if (allSelected) {
        for (const it of visibleDownloadable) {
          state.selectedIds.delete(it.id);
        }
      } else {
        for (const it of visibleDownloadable) {
          state.selectedIds.add(it.id);
        }
      }
      renderMediaList();
    });

    if (dom.hostFilterSelect) {
      dom.hostFilterSelect.addEventListener("change", () => {
        state.activeHost = dom.hostFilterSelect.value || "";
        pruneHiddenSelections();
        renderMediaList();
      });
    }

    if (dom.searchFilterInput) {
      const onSearchInput = () => {
        state.searchQuery = dom.searchFilterInput.value || "";
        updateSearchFilterUI();
        pruneHiddenSelections();
        renderMediaList();
      };
      dom.searchFilterInput.addEventListener("input", onSearchInput);
      dom.searchFilterInput.addEventListener("search", onSearchInput);
      dom.searchFilterInput.addEventListener("keydown", (evt) => {
        if (evt && evt.key === "Escape" && state.searchQuery.length > 0) {
          if (typeof evt.preventDefault === "function") evt.preventDefault();
          if (typeof evt.stopPropagation === "function") evt.stopPropagation();
          state.searchQuery = "";
          dom.searchFilterInput.value = "";
          updateSearchFilterUI();
          pruneHiddenSelections();
          renderMediaList();
        }
      });
    }

    if (dom.clearSearchBtn) {
      dom.clearSearchBtn.addEventListener("click", () => {
        state.searchQuery = "";
        if (dom.searchFilterInput) {
          dom.searchFilterInput.value = "";
          if (typeof dom.searchFilterInput.focus === "function") {
            dom.searchFilterInput.focus();
          }
        }
        updateSearchFilterUI();
        pruneHiddenSelections();
        renderMediaList();
      });
    }

    if (dom.hideCssBgBtn) {
      dom.hideCssBgBtn.addEventListener("click", () => {
        state.hideCssBg = !state.hideCssBg;
        if (state.hideCssBg) pruneHiddenSelections();
        renderMediaList();
      });
    }

    if (dom.largeOnlyBtn) {
      dom.largeOnlyBtn.addEventListener("click", () => {
        state.largeOnly = !state.largeOnly;
        if (state.largeOnly) pruneHiddenSelections();
        renderMediaList();
      });
    }

    dom.downloadSelectedBtn.addEventListener("click", () => {
      handleBatchDownload();
    });

    dom.cancelQueueBtn.addEventListener("click", () => {
      handleCancelQueue();
    });

    dom.dismissQueueBtn.addEventListener("click", () => {
      if (state.lastQueue && state.lastQueue.jobId) {
        state.queueDismissedJobId = state.lastQueue.jobId;
      }
      dom.queueBanner.hidden = true;
    });

    dom.dismissNoticeBtn.addEventListener("click", () => {
      showActionNotice("");
    });

    if (
      typeof chrome !== "undefined" &&
      chrome.storage &&
      chrome.storage.onChanged &&
      typeof chrome.storage.onChanged.addListener === "function"
    ) {
      chrome.storage.onChanged.addListener((changes, areaName) => {
        if (areaName === "local" && changes && changes[QUEUE_STORAGE_KEY]) {
          renderQueueBanner(changes[QUEUE_STORAGE_KEY].newValue || null);
        }
      });
    }
  }

  function initPopup() {
    dom = queryDom();
    if (dom.searchFilterInput) {
      dom.searchFilterInput.value = state.searchQuery;
    }
    bindEvents();
    updateFilterTabButtons();
    updateQuickToggleButtons();
    updateSearchFilterUI();
    hydrateQueueStatus();
    scanActiveTab();
  }

  document.addEventListener("DOMContentLoaded", initPopup);
})();
