---
name: mv3-extension
description: >-
  Architect, audit, and debug Chrome Extension Manifest V3 service workers,
  offscreen documents, Web Workers, OPFS SyncAccessHandle streaming,
  declarativeNetRequest session rules, and cross-context RPC pipelines. Use
  whenever modifying background.js, offscreen.js, stream_worker.js,
  content.js, page_hook.js, popup.js, or manifest.json.
---

# MV3 Extension Architecture & Invariants

Runbook for Chrome Extension Manifest V3 pipelines spanning ephemeral Service Workers (`background.js`), Offscreen Documents (`offscreen.js`), Dedicated Web Workers (`stream_worker.js`), Content/Page scripts (`content.js`, `page_hook.js`), and Popup UI (`popup.js`).

## 1. Ephemeral Service Worker Discipline

- **Top-level listeners only**: Register `chrome.runtime.onMessage`, `chrome.runtime.onInstalled`, `chrome.downloads.onChanged`, `chrome.tabs.onRemoved`, and `chrome.alarms.onAlarm` synchronously at module top level. Never register listeners inside async callbacks or conditional branches.
- **Persistent state + reconciliation**: Never rely on in-memory globals surviving SW suspension. Persist active job/download state in `chrome.storage.local` / `chrome.storage.session`, and reconcile on wake/startup via `OFFSCREEN_*_STATUS` queries.
- **Idempotent finalizers**: `recoverQueueState` and `*_DONE` handlers can race or fire twice after SW restart. Guard finalization with an atomic state transition (e.g., check-and-set `finalized` / `status` before triggering `chrome.downloads.download`) so recovery + `*_DONE` never double-download or revoke an active saving `ObjectURL`.

## 2. Non-Blocking Cross-Context Messaging

- **Immediate acks on control RPCs**: `start`, `append`, and `seal` messages between `background.js` and `offscreen.js` (or `stream_worker.js`) must validate and acknowledge immediately (`sendResponse({ ok: true })` / `return true` only for fast acks) rather than holding a `MessageChannel` open for the duration of a stream or zip build.
- **Pushed progress & completion events**: Emit progress, error, and completion as fire-and-forget pushed messages (`*_PROGRESS`, `*_DONE`, `*_ERROR`) instead of awaiting long-lived RPC responses.
- **Zero-copy Transferables**: On `Offscreen <-> Worker` (`postMessage`) RPCs, transfer `ArrayBuffer` instances (`postMessage(msg, [buf])`) rather than cloning large media/zip chunks.

## 3. OPFS `SyncAccessHandle` Streaming & Orphan Sweeping

- **Truncate rollback on failure**: When writing via `FileSystemSyncAccessHandle` in `stream_worker.js`, track the committed byte offset and call `handle.truncate(lastGoodOffset)` + `handle.flush()` on write/append errors before closing, preventing corrupt partial entries.
- **Orphan sweep protection**: `OFFSCREEN_SWEEP_ORPHANS` must **never** delete files belonging to active jobs:
  - Protect `ms_zip_<jobId>.*` for active/recovering zip jobs.
  - Protect `ms_stream_zip_<jobId>_*` for active streaming zip jobs.
  - Protect active `ms_mse_*` files for in-flight MSE/HLS/DASH captures.
- **ObjectURL lifetime with `chrome.downloads`**: When downloading a Blob/File `ObjectURL` from an offscreen document, pass `noAutoRevoke: true` (or defer `URL.revokeObjectURL`) until `chrome.downloads.onChanged` reports `state: "complete"` or `"interrupted"` (with `error`). Never revoke immediately after `chrome.downloads.download()` resolves.

## 4. `declarativeNetRequest` Session Rules & MV3 CSP

- **Scoped DNR session rules**:
  - Allocate dynamic session rule IDs strictly in the reserved range **`400000–499999`**.
  - Scope rules with `initiatorDomains: [chrome.runtime.id]` so extension-initiated fetches don't leak header/redirect mutations to unrelated tabs.
  - Sweep orphaned session rules on SW startup/recovery and on job completion/cancellation (`chrome.declarativeNetRequest.updateSessionRules({ removeRuleIds })`).
- **Strict MV3 CSP**:
  - No `eval()`, `new Function()`, string-based `setTimeout`/`setInterval`, or inline `<script>` / `javascript:` URLs / inline event handlers (`onclick=`) in `popup.html`, `offscreen.html`, or extension scripts.
  - Keep `page_hook.js` (MAIN world) strictly isolated from extension APIs; communicate with `content.js` via structured `window.postMessage` with explicit origin/source validation.
