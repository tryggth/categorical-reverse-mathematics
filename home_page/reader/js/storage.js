/* storage.js — localStorage / sessionStorage wrapper for the CRM Reader.
 * Progress, telemetry and settings live entirely on the reader's device. */

const KEYS = {
  progress: 'crmReader.progress.v1',
  telemetry: 'crmReader.telemetry.v1',
  settings: 'crmReader.settings.v1',
  apikey: 'crmReader.apikey.v1',
};
const TELEMETRY_CAP = 2000;

function safeStore(name) {
  const mem = new Map();
  let real = null;
  try {
    real = window[name];
    const probe = '__crm_probe__';
    real.setItem(probe, '1');
    real.removeItem(probe);
  } catch (_) {
    real = null;
  }
  return {
    getItem(k) { return real ? real.getItem(k) : (mem.has(k) ? mem.get(k) : null); },
    setItem(k, v) { if (real) { try { real.setItem(k, v); return; } catch (_) { /* quota */ } } mem.set(k, v); },
    removeItem(k) { if (real) { try { real.removeItem(k); } catch (_) { /* ignore */ } } mem.delete(k); },
  };
}

const ls = safeStore('localStorage');
const ss = safeStore('sessionStorage');

function readJSON(store, key, fallback) {
  try {
    const raw = store.getItem(key);
    return raw ? JSON.parse(raw) : fallback;
  } catch (_) {
    return fallback;
  }
}

export function loadProgress() {
  return readJSON(ls, KEYS.progress, {});
}

export function getDeckRec(deckId) {
  return loadProgress()[deckId] || null;
}

export function saveDeckRec(deckId, rec) {
  const all = loadProgress();
  all[deckId] = rec;
  ls.setItem(KEYS.progress, JSON.stringify(all));
}

export function loadTelemetry() {
  return readJSON(ls, KEYS.telemetry, []);
}

export function logEvent(ev) {
  const all = loadTelemetry();
  all.push(Object.assign({ ts: new Date().toISOString() }, ev));
  while (all.length > TELEMETRY_CAP) all.shift();
  ls.setItem(KEYS.telemetry, JSON.stringify(all));
}

export function resetProgress() {
  ls.removeItem(KEYS.progress);
  ls.removeItem(KEYS.telemetry);
}

const DEFAULT_SETTINGS = { theme: 'light', fontScale: 1, model: 'gemini-3.8-flash', rememberKey: false };

export function loadSettings() {
  return Object.assign({}, DEFAULT_SETTINGS, readJSON(ls, KEYS.settings, {}));
}

export function saveSettings(s) {
  ls.setItem(KEYS.settings, JSON.stringify(s));
}

export function getApiKey() {
  return ss.getItem(KEYS.apikey) || ls.getItem(KEYS.apikey) || '';
}

export function setApiKey(key, remember) {
  ss.removeItem(KEYS.apikey);
  ls.removeItem(KEYS.apikey);
  if (!key) return;
  (remember ? ls : ss).setItem(KEYS.apikey, key);
}

export function clearApiKey() {
  ss.removeItem(KEYS.apikey);
  ls.removeItem(KEYS.apikey);
}

export function exportData(versionInfo) {
  return {
    reader_version: versionInfo.reader_version,
    git_sha: versionInfo.git_sha,
    bundle_hash: versionInfo.bundle_hash,
    exported_utc: new Date().toISOString(),
    progress: loadProgress(),
    telemetry: loadTelemetry(),
  };
}

export function downloadJSON(filename, obj) {
  const blob = new Blob([JSON.stringify(obj, null, 2) + '\n'], { type: 'application/json' });
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 0);
}
