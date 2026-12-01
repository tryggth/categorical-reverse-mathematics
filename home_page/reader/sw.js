/* sw.js — CRM Reader service worker (classic script, no imports).
 *
 * Auto-update contract: on every load the page asks the worker to re-read data/version.json
 * (cache: "no-store"). The cache name is derived from the bundle_hash; when a new deployment lands
 * the worker pre-caches the whole asset manifest, drops the old cache and tells every open page to
 * reload, so clients never see stale JS or MCQ banks. Runtime fetches are network-first. */
'use strict';

const PREFIX = 'crm-reader-';
const NO_STORE = ['data/version.json', 'data/asset_manifest.json'];
let syncing = null;

function abs(p) { return new URL(p, self.registration.scope).href; }

async function fetchJSON(p) {
  const r = await fetch(abs(p), { cache: 'no-store' });
  if (!r.ok) throw new Error(p + ' → HTTP ' + r.status);
  return r.json();
}

async function sync() {
  if (syncing) return syncing;
  syncing = (async () => {
    try {
      const v = await fetchJSON('data/version.json');
      const name = PREFIX + v.bundle_hash;
      const keys = (await caches.keys()).filter((k) => k.startsWith(PREFIX));
      if (keys.includes(name)) {
        await Promise.all(keys.filter((k) => k !== name).map((k) => caches.delete(k)));
        return { updated: false };
      }
      const man = await fetchJSON('data/asset_manifest.json');
      const cache = await caches.open(name);
      await cache.addAll(man.files.map((f) => new Request(abs(f), { cache: 'reload' })));
      const hadOld = keys.length > 0;
      await Promise.all(keys.map((k) => caches.delete(k)));
      if (hadOld) {
        const clients = await self.clients.matchAll({ includeUncontrolled: true });
        clients.forEach((c) => c.postMessage({ type: 'CRM_READER_UPDATED', version: v }));
      }
      return { updated: hadOld };
    } catch (err) {
      return { error: String(err) };
    } finally {
      syncing = null;
    }
  })();
  return syncing;
}

async function currentCache() {
  const keys = (await caches.keys()).filter((k) => k.startsWith(PREFIX)).sort();
  return keys.length ? caches.open(keys[keys.length - 1]) : null;
}

self.addEventListener('install', (event) => {
  self.skipWaiting();
  event.waitUntil(sync());
});

self.addEventListener('activate', (event) => {
  event.waitUntil((async () => {
    await self.clients.claim();
    await sync();
  })());
});

self.addEventListener('message', (event) => {
  if (event.data && event.data.type === 'CHECK_FOR_UPDATE') event.waitUntil(sync());
});

self.addEventListener('fetch', (event) => {
  const req = event.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;
  const scope = self.registration.scope;
  if (!url.href.startsWith(scope)) return;
  const rel = url.href.slice(scope.length).split('?')[0].split('#')[0];

  if (NO_STORE.includes(rel)) {
    event.respondWith(fetch(req, { cache: 'no-store' }).catch(() => caches.match(req, { ignoreSearch: true })));
    return;
  }

  event.respondWith((async () => {
    try {
      const res = await fetch(req, { cache: 'no-cache' });
      if (res && res.ok && res.type === 'basic') {
        const cache = await currentCache();
        if (cache) cache.put(req, res.clone()).catch(() => {});
      }
      return res;
    } catch (err) {
      const hit = await caches.match(req, { ignoreSearch: true });
      if (hit) return hit;
      if (req.mode === 'navigate') {
        const idx = (await caches.match(abs('index.html'), { ignoreSearch: true })) || (await caches.match(abs('./')));
        if (idx) return idx;
      }
      throw err;
    }
  })());
});
