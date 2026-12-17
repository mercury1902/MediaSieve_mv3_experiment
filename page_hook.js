// Media Sieve v2.0.0 — MAIN World Opt-In MSE Capture Hook
(() => {
  "use strict";

  const win = typeof window !== "undefined" ? window : globalThis;
  if (win.__mediaSieveMseHookInstalled) return;
  try {
    Object.defineProperty(win, "__mediaSieveMseHookInstalled", {
      value: true,
      writable: true,
      enumerable: false,
      configurable: true
    });
  } catch (_) {
    win.__mediaSieveMseHookInstalled = true;
  }

  const MAX_MSE_CAPTURE_BYTES = 1024 * 1024 * 1024;
  const MAX_EARLY_REPLAY_BYTES = 4 * 1024 * 1024;
  const EARLY_REPLAY_TTL_MS = 5000;

  const proxyToOrig = new WeakMap();
  const mediaSourceMeta = new WeakMap();
  const sourceBufferMeta = new WeakMap();
  const objectUrlToCapture = new Map();

  let captureSeq = 0;
  let codecMode = "all";
  let bridgeConnected = false;
  let eventSeq = 0;
  const earlyReplayQueue = [];
  let earlyReplayBytes = 0;
  let earlyReplayTimer = null;

  const origToString = Function.prototype.toString;
  const toStringDesc = Object.getOwnPropertyDescriptor(Function.prototype, "toString");
  if (typeof origToString === "function" && (!toStringDesc || toStringDesc.configurable !== false || toStringDesc.writable !== false)) {
    const toStringProxy = new Proxy(origToString, {
      apply(target, thisArg, args) {
        const isLookupTarget = typeof thisArg === "function" || (thisArg !== null && typeof thisArg === "object");
        const orig = isLookupTarget ? proxyToOrig.get(thisArg) : undefined;
        return Reflect.apply(target, orig !== undefined ? orig : thisArg, args);
      }
    });
    proxyToOrig.set(toStringProxy, origToString);
    try {
      Object.defineProperty(Function.prototype, "toString", {
        value: toStringProxy,
        writable: toStringDesc ? toStringDesc.writable : true,
        enumerable: toStringDesc ? toStringDesc.enumerable : false,
        configurable: toStringDesc ? toStringDesc.configurable : true
      });
    } catch (_) {}
  }

  function wrapMethod(targetObj, methodName, invokeHandler) {
    if (!targetObj || (typeof targetObj !== "object" && typeof targetObj !== "function")) return false;
    const desc = Object.getOwnPropertyDescriptor(targetObj, methodName);
    if (!desc || typeof desc.value !== "function" || !desc.configurable) return false;

    const origFn = desc.value;
    const proxyFn = new Proxy(origFn, {
      apply(target, thisArg, args) {
        return invokeHandler(target, thisArg, args);
      }
    });
    proxyToOrig.set(proxyFn, origFn);
    try {
      Object.defineProperty(targetObj, methodName, {
        value: proxyFn,
        writable: desc.writable,
        enumerable: desc.enumerable,
        configurable: desc.configurable
      });
      return true;
    } catch (_) {
      return false;
    }
  }

  function nextCaptureId() {
    captureSeq += 1;
    return "mse_" + captureSeq + "_" + Date.now().toString(36);
  }

  function getOrCreateMediaSourceMeta(ms) {
    let meta = mediaSourceMeta.get(ms);
    if (!meta) {
      meta = {
        captureId: nextCaptureId(),
        blobUrl: null,
        totalBytes: 0,
        trackSeq: 0
      };
      mediaSourceMeta.set(ms, meta);
    }
    return meta;
  }

  function isMediaSourceInstance(obj) {
    if (!obj || typeof obj !== "object") return false;
    if (mediaSourceMeta.has(obj)) return true;
    if (typeof win.MediaSource === "function" && obj instanceof win.MediaSource) return true;
    if (typeof win.ManagedMediaSource === "function" && obj instanceof win.ManagedMediaSource) return true;
    return false;
  }

  function copyToArrayBuffer(data) {
    if (!data || typeof data !== "object") return null;
    if (ArrayBuffer.isView(data)) {
      const view = new Uint8Array(data.buffer, data.byteOffset, data.byteLength);
      const copy = new Uint8Array(view.byteLength);
      copy.set(view);
      return copy.buffer;
    }
    const tag = Object.prototype.toString.call(data);
    if (data instanceof ArrayBuffer || tag === "[object ArrayBuffer]" ||
        (typeof SharedArrayBuffer === "function" && data instanceof SharedArrayBuffer) || tag === "[object SharedArrayBuffer]") {
      const view = new Uint8Array(data);
      const copy = new Uint8Array(view.byteLength);
      copy.set(view);
      return copy.buffer;
    }
    return null;
  }

  function matchFourCC(u8, offset, c0, c1, c2, c3) {
    return (
      offset + 4 <= u8.length &&
      u8[offset] === c0 &&
      u8[offset + 1] === c1 &&
      u8[offset + 2] === c2 &&
      u8[offset + 3] === c3
    );
  }

  function isInitSegmentBytes(u8) {
    if (!u8 || u8.length < 4) return false;
    // WebM EBML header: 0x1A 0x45 0xDF 0xA3
    if (u8[0] === 0x1a && u8[1] === 0x45 && u8[2] === 0xdf && u8[3] === 0xa3) {
      return true;
    }
    if (u8.length < 8) return false;
    // ISO BMFF ftyp (0x66747970) or moov (0x6d6f6f76) at box header offset 4
    if (matchFourCC(u8, 4, 0x66, 0x74, 0x79, 0x70) || matchFourCC(u8, 4, 0x6d, 0x6f, 0x6f, 0x76)) {
      return true;
    }
    // styp (0x73747970) followed by moov within first 4096 bytes
    if (matchFourCC(u8, 4, 0x73, 0x74, 0x79, 0x70)) {
      const limit = Math.min(u8.length, 4096);
      let off = 0;
      while (off + 8 <= limit) {
        if (off > 0 && (matchFourCC(u8, off + 4, 0x6d, 0x6f, 0x6f, 0x76) || matchFourCC(u8, off + 4, 0x66, 0x74, 0x79, 0x70))) {
          return true;
        }
        let boxSize = ((u8[off] << 24) | (u8[off + 1] << 16) | (u8[off + 2] << 8) | u8[off + 3]) >>> 0;
        if (boxSize === 1 && off + 16 <= limit) {
          const hi = ((u8[off + 8] << 24) | (u8[off + 9] << 16) | (u8[off + 10] << 8) | u8[off + 11]) >>> 0;
          const lo = ((u8[off + 12] << 24) | (u8[off + 13] << 16) | (u8[off + 14] << 8) | u8[off + 15]) >>> 0;
          boxSize = hi * 4294967296 + lo;
        }
        if (boxSize < 8) break;
        off += boxSize;
      }
    }
    return false;
  }

  function safePostBridge(payload, transferables) {
    if (typeof win.postMessage !== "function") return;
    try {
      if (transferables && transferables.length > 0) {
        win.postMessage(payload, "*", transferables);
      } else {
        win.postMessage(payload, "*");
      }
    } catch (_) {
      try {
        win.postMessage(payload, "*");
      } catch (__) {}
    }
  }

  function clearEarlyReplayQueue() {
    earlyReplayQueue.length = 0;
    earlyReplayBytes = 0;
    if (earlyReplayTimer !== null) {
      if (typeof win.clearTimeout === "function") {
        win.clearTimeout(earlyReplayTimer);
      } else if (typeof clearTimeout === "function") {
        clearTimeout(earlyReplayTimer);
      }
      earlyReplayTimer = null;
    }
  }

  function flushEarlyReplayQueue() {
    if (earlyReplayQueue.length === 0) {
      clearEarlyReplayQueue();
      return;
    }
    const pending = earlyReplayQueue.splice(0, earlyReplayQueue.length);
    clearEarlyReplayQueue();
    for (let i = 0; i < pending.length; i++) {
      const msg = pending[i];
      if (msg && msg.data) {
        safePostBridge(msg, [msg.data]);
      } else if (msg) {
        safePostBridge(msg);
      }
    }
  }

  function emitBridgeEvent(payload, transferables) {
    payload.seq = ++eventSeq;
    if (!bridgeConnected) {
      const byteLen = payload.data && typeof payload.data.byteLength === "number" ? payload.data.byteLength : 0;
      if (earlyReplayBytes + byteLen <= MAX_EARLY_REPLAY_BYTES) {
        const clone = Object.assign({}, payload);
        if (payload.data) {
          clone.data = copyToArrayBuffer(payload.data);
        }
        earlyReplayQueue.push(clone);
        earlyReplayBytes += byteLen;
        if (earlyReplayTimer === null && typeof win.setTimeout === "function") {
          earlyReplayTimer = win.setTimeout(clearEarlyReplayQueue, EARLY_REPLAY_TTL_MS);
          if (earlyReplayTimer && typeof earlyReplayTimer.unref === "function") {
            earlyReplayTimer.unref();
          }
        }
      }
    }
    safePostBridge(payload, transferables);
  }

  if (typeof win.addEventListener === "function") {
    win.addEventListener("message", (event) => {
      if (!event || (event.source !== win && event.source !== undefined)) return;
      const data = event.data;
      if (!data || data.__msMseControl !== true) return;
      if (data.codecMode === "mp4" || data.codecMode === "all") {
        codecMode = data.codecMode;
      }
      if (data.action === "SYNC_CONFIG" || data.action === "BRIDGE_READY") {
        bridgeConnected = true;
        flushEarlyReplayQueue();
      }
    });
  }

  function installMediaSourceHooks(MsCtor) {
    if (typeof MsCtor !== "function") return;

    wrapMethod(MsCtor, "isTypeSupported", (target, thisArg, args) => {
      if (codecMode === "mp4" && args && typeof args[0] === "string" &&
          /\b(?:webm|vp8|vp9|vp09|av01|opus|vorbis)\b/i.test(args[0])) {
        return false;
      }
      return Reflect.apply(target, thisArg, args);
    });

    if (!MsCtor.prototype) return;

    wrapMethod(MsCtor.prototype, "addSourceBuffer", (target, thisArg, args) => {
      const sb = Reflect.apply(target, thisArg, args);
      if (sb && typeof sb === "object" && thisArg && typeof thisArg === "object") {
        const msInfo = getOrCreateMediaSourceMeta(thisArg);
        msInfo.trackSeq += 1;
        const trackId = "t_" + msInfo.trackSeq;
        const mimeType = typeof args[0] === "string" ? args[0] : "";
        sourceBufferMeta.set(sb, {
          ms: thisArg,
          captureId: msInfo.captureId,
          trackId,
          mimeType,
          mediaUrl: msInfo.blobUrl || null,
          hasInit: false,
          hasMediaAfterInit: false,
          generation: 0
        });
      }
      return sb;
    });

    wrapMethod(MsCtor.prototype, "endOfStream", (target, thisArg, args) => {
      const ret = Reflect.apply(target, thisArg, args);
      if (thisArg && typeof thisArg === "object") {
        const msInfo = mediaSourceMeta.get(thisArg);
        if (msInfo) {
          emitBridgeEvent({
            __msMseBridge: true,
            event: "END_OF_STREAM",
            captureId: msInfo.captureId,
            blobUrl: msInfo.blobUrl || null
          });
        }
      }
      return ret;
    });
  }

  function installSourceBufferHooks(SbCtor) {
    if (typeof SbCtor !== "function" || !SbCtor.prototype) return;

    wrapMethod(SbCtor.prototype, "changeType", (target, thisArg, args) => {
      const ret = Reflect.apply(target, thisArg, args);
      if (thisArg && typeof thisArg === "object" && args && typeof args[0] === "string") {
        const sbInfo = sourceBufferMeta.get(thisArg);
        if (sbInfo) {
          sbInfo.mimeType = args[0];
        }
      }
      return ret;
    });

    wrapMethod(SbCtor.prototype, "appendBuffer", (target, thisArg, args) => {
      let copyBuf = null;
      let sbInfo = null;
      let msInfo = null;

      if (thisArg && typeof thisArg === "object") {
        sbInfo = sourceBufferMeta.get(thisArg) || null;
        msInfo = sbInfo ? (mediaSourceMeta.get(sbInfo.ms) || null) : null;
        if (sbInfo && msInfo && args.length > 0) {
          const candidate = copyToArrayBuffer(args[0]);
          if (candidate && candidate.byteLength > 0 && msInfo.totalBytes + candidate.byteLength <= MAX_MSE_CAPTURE_BYTES) {
            copyBuf = candidate;
          }
        }
      }

      const ret = Reflect.apply(target, thisArg, args);

      if (copyBuf && sbInfo && msInfo) {
        const u8 = new Uint8Array(copyBuf);
        const isInit = isInitSegmentBytes(u8);
        let reinit = false;
        if (isInit && !sbInfo.hasInit) {
          sbInfo.hasInit = true;
          sbInfo.hasMediaAfterInit = false;
          reinit = false;
        } else if (isInit && sbInfo.hasInit) {
          reinit = true;
          sbInfo.generation += 1;
          sbInfo.hasMediaAfterInit = false;
        } else {
          sbInfo.hasMediaAfterInit = true;
          reinit = false;
        }

        msInfo.totalBytes += copyBuf.byteLength;
        emitBridgeEvent({
          __msMseBridge: true,
          event: "APPEND",
          captureId: sbInfo.captureId,
          trackId: sbInfo.trackId,
          mimeType: sbInfo.mimeType,
          mediaUrl: msInfo.blobUrl || sbInfo.mediaUrl || null,
          isInit: Boolean(isInit),
          reinit: Boolean(reinit),
          generation: sbInfo.generation,
          data: copyBuf
        }, [copyBuf]);
      }

      return ret;
    });
  }

  installMediaSourceHooks(win.MediaSource);
  if (typeof win.ManagedMediaSource === "function") {
    installMediaSourceHooks(win.ManagedMediaSource);
  }

  installSourceBufferHooks(win.SourceBuffer);
  if (typeof win.ManagedSourceBuffer === "function") {
    installSourceBufferHooks(win.ManagedSourceBuffer);
  }

  if (win.URL && (typeof win.URL === "function" || typeof win.URL === "object")) {
    wrapMethod(win.URL, "createObjectURL", (target, thisArg, args) => {
      const blobUrl = Reflect.apply(target, thisArg, args);
      if (typeof blobUrl === "string" && args.length > 0 && isMediaSourceInstance(args[0])) {
        const msInfo = getOrCreateMediaSourceMeta(args[0]);
        msInfo.blobUrl = blobUrl;
        objectUrlToCapture.set(blobUrl, msInfo.captureId);
        emitBridgeEvent({
          __msMseBridge: true,
          event: "BLOB_URL",
          captureId: msInfo.captureId,
          blobUrl
        });
      }
      return blobUrl;
    });
  }

  function handleRequestMediaKeySystemAccess(target, thisArg, args) {
    const keySystem = args && typeof args[0] === "string" ? args[0] : "";
    emitBridgeEvent({
      __msMseBridge: true,
      event: "DRM_DETECTED",
      keySystem
    });
    return Reflect.apply(target, thisArg, args);
  }

  if (typeof win.Navigator === "function" && win.Navigator.prototype &&
      Object.getOwnPropertyDescriptor(win.Navigator.prototype, "requestMediaKeySystemAccess")) {
    wrapMethod(win.Navigator.prototype, "requestMediaKeySystemAccess", handleRequestMediaKeySystemAccess);
  } else if (win.navigator && Object.getOwnPropertyDescriptor(win.navigator, "requestMediaKeySystemAccess")) {
    wrapMethod(win.navigator, "requestMediaKeySystemAccess", handleRequestMediaKeySystemAccess);
  }

  safePostBridge({
    __msMseBridge: true,
    event: "HOOK_READY",
    seq: ++eventSeq
  });
})();
