/* app.js — CRM Reader shell: routing, rendering, tutor drawer, selection popover, updates. */
import {
  esc, stripTags, sectionHTML, blocksHTML, buildAnchorIndex, listEnvironments,
  renderMath, whenKatexReady, nodeToTex, rangeToTex, groundingBadge,
} from './render.js';
import * as store from './storage.js';
import * as eng from './quiz-engine.js';
import { renderQuiz } from './quiz-ui.js';
import { renderTouchstoneCard } from './touchstones.js';
import { renderAsk } from './ask.js';

const $ = (s, r) => (r || document).querySelector(s);
const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
const csv = (v) => (v ? v.split(',').filter(Boolean) : []);

let data = null;
let version = null;
let settings = store.loadSettings();
let curModule = null;
let curGroup = null;
let drawerCtx = null;
let drawerTab = 'quiz';
let popSnap = null;

// ---------------------------------------------------------------------------------------- data
async function loadJSON(name) {
  const r = await fetch('data/' + name, { cache: name === 'version.json' ? 'no-store' : 'no-cache' });
  if (!r.ok) throw new Error('Could not load data/' + name + ' (HTTP ' + r.status + ')');
  return r.json();
}

async function loadAll() {
  const [v, sections, claims, glossary, lean, bank, macros] = await Promise.all([
    loadJSON('version.json'), loadJSON('reader_sections.json'), loadJSON('claims_index.json'),
    loadJSON('glossary_touchstones.json'), loadJSON('lean_links.json'), loadJSON('mcq_bank_phase1.json'),
    loadJSON('katex_macros.json'),
  ]);
  version = v;
  const claimsById = {};
  claims.claims.forEach((c) => { claimsById[c.id] = c; });
  const decksById = {};
  bank.decks.forEach((d) => { decksById[d.id] = d; });
  const byId = {};
  glossary.touchstones.forEach((t) => { byId[t.id] = t; });
  const aliasOf = {};
  Object.entries(sections.labels).forEach(([lab, info]) => { if (info.alias_of) aliasOf[info.alias_of] = lab; });
  const modules = {};
  const anchorIndex = {};
  sections.modules.forEach((m) => { modules[m.id] = m; anchorIndex[m.id] = buildAnchorIndex(m); });
  data = {
    version: v, macros, sections, modules, anchorIndex, labels: sections.labels, claims: claims.claims, claimsById,
    glossary: glossary.glossary, touchstones: glossary.touchstones, byId, matrix: glossary.matrix,
    envTouchstones: glossary.env_touchstones, leanLinks: lean, bank, decks: bank.decks, decksById, aliasOf,
  };
}

function math(el) { renderMath(el, data ? data.macros : {}); }
const menv = () => ({
  renderMath: math,
  toast,
  getKey: () => store.getApiKey(),
  getModel: () => settings.model || 'gemini-3.8-flash',
});

// ---------------------------------------------------------------------------------------- chrome
function applySettings() {
  document.documentElement.dataset.theme = settings.theme || 'light';
  document.documentElement.style.setProperty('--fs', (18 * (settings.fontScale || 1)).toFixed(1) + 'px');
}

let toastTimer = null;
function toast(msg) {
  const t = $('#toast');
  t.textContent = msg;
  t.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => t.classList.remove('show'), 2400);
}

function setBadge() {
  const b = $('#version-badge');
  b.textContent = 'CRM Reader v' + version.reader_version + ' · Vol. I ' + version.monograph_tag + ' (' + version.git_sha + ')';
  b.title = 'Built ' + version.built_utc + ' · bundle ' + version.bundle_hash + ' · 54-question tutor bank: ' + data.bank.question_count + ' questions';
}

function sstore(op, k, v) {
  try {
    if (op === 'get') return sessionStorage.getItem(k);
    sessionStorage.setItem(k, v);
  } catch (_) { return null; }
  return null;
}

function announceUpdate(v) {
  const b = $('#update-banner');
  b.hidden = false;
  b.textContent = 'Updated to ' + v.bundle_hash + ' — reloading…';
  const guard = 'crmReader.reloadedFor';
  if (sstore('get', guard) !== v.bundle_hash) {
    sstore('set', guard, v.bundle_hash);
    setTimeout(() => location.reload(), 1200);
  }
}

async function checkForUpdate() {
  try {
    const r = await fetch('data/version.json', { cache: 'no-store' });
    if (!r.ok) return;
    const v = await r.json();
    if (version && v.bundle_hash !== version.bundle_hash) {
      if (navigator.serviceWorker && navigator.serviceWorker.controller) {
        navigator.serviceWorker.controller.postMessage({ type: 'CHECK_FOR_UPDATE' });
        setTimeout(() => announceUpdate(v), 4000);
      } else {
        announceUpdate(v);
      }
    }
  } catch (_) { /* offline */ }
}

function registerSW() {
  if (!('serviceWorker' in navigator)) return;
  const ok = location.protocol === 'https:' || location.hostname === 'localhost' || location.hostname === '127.0.0.1';
  if (!ok) return;
  navigator.serviceWorker.addEventListener('message', (e) => {
    if (e.data && e.data.type === 'CRM_READER_UPDATED') announceUpdate(e.data.version || version);
  });
  navigator.serviceWorker.register('./sw.js', { scope: './', updateViaCache: 'none' })
    .then((reg) => { if (reg && reg.update) reg.update(); })
    .catch((e) => console.warn('Service worker registration failed', e));
}

// ---------------------------------------------------------------------------------------- TOC
function buildTOC() {
  const toc = $('#toc');
  let html = '';
  for (const m of data.sections.modules) {
    html += `<div class="toc-mod" data-mod="${esc(m.id)}"><a class="toc-mod-title" href="#/${esc(m.id)}/top">${esc(m.title)}</a><ol class="toc-secs">`;
    for (const s of m.sections) {
      html += `<li class="lv${s.level}"><a href="#/${esc(m.id)}/${esc(s.id)}" data-sec="${esc(s.id)}"><span class="sec-num">${esc(s.number)}</span> ${s.title_html}</a></li>`;
    }
    html += '</ol><details class="toc-envs"><summary>Formal environments &amp; tables</summary><ul>';
    for (const e of listEnvironments(m)) {
      html += `<li><a href="#/${esc(m.id)}/${esc(e.anchor)}">${esc(e.display)}${e.title_html ? ' — ' + e.title_html : ''}</a></li>`;
    }
    html += '</ul></details></div>';
  }
  html += '<div class="toc-extra"><a href="#/glossary">Glossary &amp; Touchstones</a><a href="#/progress">Progress</a><a href="#/settings">Settings</a></div>';
  toc.innerHTML = html;
  math(toc);
}

function markToc(mod, group) {
  $$('#toc .toc-mod').forEach((d) => d.classList.toggle('current', d.dataset.mod === mod));
  $$('#toc a[data-sec]').forEach((a) => {
    const inMod = a.closest('.toc-mod').dataset.mod === mod;
    a.classList.toggle('active', inMod && a.dataset.sec === group);
  });
}

function setActiveTab(mod) {
  $$('#tabs a').forEach((a) => {
    const on = a.dataset.route === mod;
    a.classList.toggle('active', on);
    if (on) a.setAttribute('aria-current', 'page'); else a.removeAttribute('aria-current');
  });
}

// ---------------------------------------------------------------------------------------- routing
function parseHash() {
  const h = location.hash.replace(/^#\/?/, '');
  const parts = h.split('/');
  return { mod: parts[0] || 'invitation', anchor: parts.slice(1).join('/') || 'top' };
}

function ctxFor(m) {
  return { moduleId: m.id, claimsById: data.claimsById, aliasOf: data.aliasOf };
}

function groupBounds(m, secId) {
  const secs = m.sections;
  let i = secs.findIndex((s) => s.id === secId);
  if (i < 0) i = 0;
  while (i > 0 && secs[i].level === 2) i--;
  let j = i + 1;
  while (j < secs.length && secs[j].level === 2) j++;
  return [i, j];
}

function moduleHead(m) {
  let h = `<header class="module-head"><p class="eyebrow">${m.id === 'invitation' ? 'Front matter · Gateway' : 'Part I · Foundations'}</p><h1>${esc(m.title)}</h1>`;
  if (m.epigraph) h += `<blockquote class="epigraph"><p>${m.epigraph.quote_html}</p><footer>${m.epigraph.attribution_html}</footer></blockquote>`;
  h += blocksHTML(m.intro_blocks, ctxFor(m)) + '</header>';
  return h;
}

function pagerHTML(m, i, j) {
  const secs = m.sections;
  const mods = data.sections.modules;
  const prev = i > 0 ? secs[i - 1] : null;
  const next = j < secs.length ? secs[j] : null;
  let prevHref = null; let prevT = '';
  let nextHref = null; let nextT = '';
  if (prev) { const pi = groupBounds(m, prev.id)[0]; prevHref = `#/${m.id}/${secs[pi].id}`; prevT = secs[pi].number + ' ' + secs[pi].title_html; }
  if (next) { nextHref = `#/${m.id}/${next.id}`; nextT = next.number + ' ' + next.title_html; }
  else {
    const mi = mods.findIndex((x) => x.id === m.id);
    if (mi + 1 < mods.length) { nextHref = `#/${mods[mi + 1].id}/top`; nextT = mods[mi + 1].title; }
  }
  return '<nav class="pager">' +
    (prevHref ? `<a class="prev" href="${esc(prevHref)}">‹ ${prevT}</a>` : '<span></span>') +
    (nextHref ? `<a class="next" href="${esc(nextHref)}">${nextT} ›</a>` : '<span></span>') + '</nav>';
}

function flash(el) {
  el.classList.add('flash');
  setTimeout(() => el.classList.remove('flash'), 2200);
}

async function showModule(modId, anchor) {
  const m = data.modules[modId];
  const idx = data.anchorIndex[modId];
  const secId = idx[anchor] || idx.top;
  const [i, j] = groupBounds(m, secId);
  const groupId = m.sections[i].id;
  const reader = $('#reader');
  if (curModule !== modId || curGroup !== groupId) {
    const c = ctxFor(m);
    let html = '';
    if (i === 0) html += moduleHead(m);
    html += m.sections.slice(i, j).map((s) => sectionHTML(s, c)).join('');
    html += pagerHTML(m, i, j);
    reader.innerHTML = html;
    $$('a.xref', reader).forEach((a) => {
      const info = data.labels[a.dataset.label];
      if (info && !a.title) a.title = info.display;
    });
    math(reader);
    curModule = modId;
    curGroup = groupId;
    document.title = m.title + ' — CRM Reader';
  }
  markToc(modId, groupId);
  const target = anchor !== 'top' ? document.getElementById(anchor) : null;
  if (target) { target.scrollIntoView({ block: 'start' }); flash(target); } else { window.scrollTo(0, 0); }
  $('#reader').focus({ preventScroll: true });
}

function resetModuleState() { curModule = null; curGroup = null; }

// ---------------------------------------------------------------------------------------- glossary view
function showGlossary() {
  resetModuleState();
  markToc(null, null);
  const reader = $('#reader');
  const cols = data.matrix.columns.map((id) => data.byId[id]);
  let h = '<header class="module-head"><p class="eyebrow">Reference</p><h1>Notation Glossary &amp; Touchstones</h1>' +
    '<p>The five Anchor Witnesses and four baseline topoi, tested axis by axis, followed by Glossary Tables 1–5 of the monograph.</p></header>';
  h += '<h2>Touchstone behavior matrix</h2><div class="table-wrap"><table class="ts-matrix wide"><thead><tr><th>Axis</th>' +
    cols.map((t) => `<th><span class="ts-kind ${esc(t.kind)}">${esc(t.kind)}</span><br>${t.name_tex}${t.lean_url ? `<br><a href="${esc(t.lean_url)}" target="_blank" rel="noopener">${esc(t.lean_module.split('/').pop())}</a>` : ''}</th>`).join('') +
    '</tr></thead><tbody>';
  for (const ax of data.matrix.axes) {
    h += `<tr><th scope="row">Axis ${ax}</th>` + cols.map((t) => `<td>${data.matrix.cells[t.id][ax]}</td>`).join('') + '</tr>';
  }
  h += '</tbody></table></div>';
  const locals = data.touchstones.filter((t) => t.kind === 'local');
  h += '<h2>Finite socks models (local countermodels of the Invitation)</h2><ul class="ts-locals">' +
    locals.map((t) => `<li><strong>${t.name_tex}</strong> — ${(t.notes || []).join(' ')}</li>`).join('') + '</ul>';
  h += '<h2>Glossary</h2><p><input id="gl-filter" type="search" placeholder="Filter symbols, terms, contexts…" aria-label="Filter glossary"></p>';
  data.glossary.forEach((t, i) => {
    h += `<details class="gl-table" open id="${esc(t.id)}"><summary><strong>Table ${i + 1}.</strong> ${esc(t.title)} <span class="muted">(${t.rows.length})</span></summary><div class="table-wrap"><table class="glossary"><thead><tr><th>Symbol / term</th><th>Meaning</th><th>Context</th></tr></thead><tbody>` +
      t.rows.map((r) => `<tr><th scope="row">${r.symbol_html}</th><td>${r.meaning_html}</td><td>${r.context_html}</td></tr>`).join('') + '</tbody></table></div></details>';
  });
  reader.innerHTML = h;
  math(reader);
  document.title = 'Glossary & Touchstones — CRM Reader';
  window.scrollTo(0, 0);
  $('#gl-filter').addEventListener('input', (e) => {
    const q = e.target.value.trim().toLowerCase();
    $$('table.glossary tbody tr', reader).forEach((tr) => { tr.hidden = q && !tr.textContent.toLowerCase().includes(q); });
  });
}

// ---------------------------------------------------------------------------------------- progress view
function showProgress() {
  resetModuleState();
  markToc(null, null);
  const prog = store.loadProgress();
  let mastered = 0; let rungs = 0; let wrong = 0; let attempts = 0;
  data.decks.forEach((d) => {
    const r = prog[d.id];
    if (!r) return;
    if (r.mastered_at) mastered++;
    rungs += (r.cleared || []).filter(Boolean).length;
    wrong += r.wrong_picks || 0;
    attempts += r.attempts || 0;
  });
  let h = '<header class="module-head"><p class="eyebrow">Local mastery</p><h1>Progress</h1>' +
    `<p>${mastered} of ${data.decks.length} decks mastered · ${rungs} of ${data.bank.question_count} rungs cleared · ${attempts} attempts · ${wrong} wrong picks. Stored only in this browser.</p></header>`;
  h += '<div class="row-btns"><button class="btn primary" id="pg-export">Export progress &amp; telemetry (JSON)</button><button class="btn danger" id="pg-reset">Reset all progress</button></div>';
  h += '<div class="table-wrap"><table class="progress"><thead><tr><th>Deck</th><th>Rungs</th><th>Attempts</th><th>Wrong picks</th><th>Mastered</th><th></th></tr></thead><tbody>';
  for (const d of data.decks) {
    const r = prog[d.id] || {};
    const cl = r.cleared || [false, false, false];
    h += `<tr><th scope="row"><span class="deck-id">${d.id}</span> <span class="deck-title-cell">${esc(d.title)}</span></th>` +
      `<td><span class="dots">${cl.map((c) => (c ? '●' : '○')).join('')}</span></td><td>${r.attempts || 0}</td><td>${r.wrong_picks || 0}</td>` +
      `<td>${r.mastered_at ? esc(r.mastered_at.slice(0, 10)) : '—'}</td><td><button class="btn small" data-deck="${d.id}">${r.mastered_at ? 'Replay' : (cl.some(Boolean) ? 'Resume' : 'Start')}</button></td></tr>`;
  }
  h += '</tbody></table></div>';
  const reader = $('#reader');
  reader.innerHTML = h;
  math(reader);
  document.title = 'Progress — CRM Reader';
  window.scrollTo(0, 0);
  $('#pg-export').addEventListener('click', () => {
    store.downloadJSON('crm-reader-progress-' + version.git_sha + '.json', store.exportData(version));
    toast('Progress exported');
  });
  $('#pg-reset').addEventListener('click', () => {
    if (window.confirm('Erase all local progress and telemetry on this device?')) { store.resetProgress(); showProgress(); toast('Progress reset'); }
  });
  $$('button[data-deck]', reader).forEach((b) => b.addEventListener('click', () => {
    const d = data.decksById[b.dataset.deck];
    openDrawer('quiz', { module: d.module, deckIds: [d.id], touchstoneIds: d.touchstones, leanDecls: [], claimIds: [], sectionClaimIds: [], selectedText: '', selectedTex: '', contextTex: '' });
  }));
}

// ---------------------------------------------------------------------------------------- settings view
function showSettings() {
  resetModuleState();
  markToc(null, null);
  const reader = $('#reader');
  const hasKey = !!store.getApiKey();
  reader.innerHTML = '<header class="module-head"><p class="eyebrow">Preferences</p><h1>Settings</h1></header>' +
    '<form id="settings-form" class="settings" autocomplete="off">' +
    '<fieldset><legend>Reading</legend>' +
    '<label>Theme <select id="st-theme"><option value="light">Light</option><option value="sepia">Sepia</option><option value="dark">Dark</option></select></label>' +
    '<label>Text size <input id="st-font" type="range" min="0.85" max="1.5" step="0.05"> <output id="st-font-out"></output></label></fieldset>' +
    '<fieldset><legend>Ask / Unpack — optional bring-your-own Gemini API key</legend>' +
    '<p class="muted">Without a key, <em>Ask / Unpack</em> copies a self-contained grounded prompt to your clipboard. With a key, the same packet is sent directly from this browser to the Gemini API; the key stays on this device and is never sent anywhere else.</p>' +
    '<label>API key <input id="st-key" type="password" placeholder="' + (hasKey ? '•••••••• (saved for this session/device)' : 'Paste key (optional)') + '" spellcheck="false"></label>' +
    '<label class="inline"><input id="st-remember" type="checkbox"> Remember on this device (localStorage)</label>' +
    '<label>Model <input id="st-model" type="text" spellcheck="false"></label>' +
    '<div class="row-btns"><button class="btn primary" type="submit">Save</button><button class="btn" type="button" id="st-clear">Clear key</button></div></fieldset>' +
    '<fieldset><legend>Updates</legend><p class="muted">Reader <code>' + esc(version.reader_version) + '</code> · bundle <code>' + esc(version.bundle_hash) + '</code> · built ' + esc(version.built_utc) + '.</p>' +
    '<div class="row-btns"><button class="btn" type="button" id="st-update">Check for updates now</button></div></fieldset></form>';
  $('#st-theme').value = settings.theme;
  $('#st-font').value = settings.fontScale;
  $('#st-font-out').textContent = Math.round(settings.fontScale * 100) + '%';
  $('#st-remember').checked = !!settings.rememberKey;
  $('#st-model').value = settings.model;
  $('#st-font').addEventListener('input', (e) => {
    settings.fontScale = parseFloat(e.target.value);
    $('#st-font-out').textContent = Math.round(settings.fontScale * 100) + '%';
    applySettings();
  });
  $('#st-theme').addEventListener('change', (e) => { settings.theme = e.target.value; applySettings(); });
  $('#settings-form').addEventListener('submit', (e) => {
    e.preventDefault();
    settings.rememberKey = $('#st-remember').checked;
    settings.model = $('#st-model').value.trim() || 'gemini-3.8-flash';
    const k = $('#st-key').value.trim();
    if (k) store.setApiKey(k, settings.rememberKey);
    else if (store.getApiKey()) store.setApiKey(store.getApiKey(), settings.rememberKey);
    store.saveSettings(settings);
    $('#st-key').value = '';
    toast('Settings saved');
  });
  $('#st-clear').addEventListener('click', () => { store.clearApiKey(); toast('API key cleared'); showSettings(); });
  $('#st-update').addEventListener('click', async () => { toast('Checking for updates…'); await checkForUpdate(); setTimeout(() => toast('You are on bundle ' + version.bundle_hash), 900); });
  document.title = 'Settings — CRM Reader';
  window.scrollTo(0, 0);
}

// ---------------------------------------------------------------------------------------- router
async function route() {
  const { mod, anchor } = parseHash();
  setActiveTab(mod === 'chapter1' || mod === 'invitation' || mod === 'glossary' || mod === 'progress' || mod === 'settings' ? mod : 'invitation');
  hidePop();
  $('#toc').classList.remove('open');
  if (mod === 'invitation' || mod === 'chapter1') await showModule(mod, anchor);
  else if (mod === 'glossary') showGlossary();
  else if (mod === 'progress') showProgress();
  else if (mod === 'settings') showSettings();
  else location.hash = '#/invitation/top';
}

// ---------------------------------------------------------------------------------------- drawer
function visibleSection() {
  const secs = $$('#reader .sec');
  for (const s of secs) {
    const r = s.getBoundingClientRect();
    if (r.top <= 140 && r.bottom > 140) return s;
  }
  return secs[0] || $('#reader');
}

function ctxFromElement(node, extra) {
  const base = node && node.nodeType === 1 ? node : (node ? node.parentElement : null) || $('#reader');
  const envEl = base.closest('[data-env-label]');
  const secEl = base.closest('[data-section-label]');
  const src = envEl || secEl || base;
  const ctx = {
    module: secEl ? secEl.dataset.module : curModule,
    sectionLabel: secEl ? secEl.dataset.sectionLabel || null : null,
    sectionNumber: secEl ? secEl.dataset.number || null : null,
    envLabel: envEl ? envEl.dataset.envLabel || null : null,
    envNumber: envEl ? envEl.dataset.number || null : null,
    deckIds: csv(src.dataset ? src.dataset.decks : ''),
    touchstoneIds: csv(src.dataset ? src.dataset.ts : ''),
    leanDecls: csv(src.dataset ? src.dataset.lean : ''),
    claimIds: csv(envEl ? envEl.dataset.claims : ''),
    sectionClaimIds: csv(secEl ? secEl.dataset.claims : ''),
    contextTex: nodeToTex(src, 4000),
    selectedText: '',
    selectedTex: '',
  };
  return Object.assign(ctx, extra || {});
}

const TABS = [['quiz', 'Quiz My Grip'], ['touchstones', 'Test on Touchstones'], ['ask', 'Ask / Unpack'], ['claims', 'Claims']];

function openDrawer(tab, ctx) {
  drawerCtx = ctx;
  drawerTab = tab;
  const d = $('#drawer');
  d.classList.add('open');
  d.setAttribute('aria-hidden', 'false');
  document.body.classList.add('drawer-open');
  renderDrawer();
}

function closeDrawer() {
  const d = $('#drawer');
  d.classList.remove('open');
  d.setAttribute('aria-hidden', 'true');
  document.body.classList.remove('drawer-open');
}

function renderClaims(body, ctx) {
  const ids = [];
  (ctx.claimsRequest || []).concat(ctx.claimIds || [], ctx.sectionClaimIds || []).forEach((id) => { if (id && data.claimsById[id] && !ids.includes(id)) ids.push(id); });
  if (!ids.length) { body.innerHTML = '<p class="muted">No cataloged claim rows are attached to this passage.</p>'; return; }
  body.innerHTML = '<p class="muted">Rows of the Master Catalog of Technical Claims (264 entries).</p>' + ids.map((id) => {
    const c = data.claimsById[id];
    const lean = c.lean_decls.map((d) => {
      const l = data.leanLinks.decls[d];
      return l ? `<a href="${esc(l.url)}" target="_blank" rel="noopener"><code>${esc(d.replace(/^HomotopyCRM\./, ''))}</code></a>` : `<code>${esc(d)}</code>`;
    }).join(' ');
    return `<article class="claim"><h4>${esc(c.title)}</h4><p class="claim-meta"><code>${esc(c.id)}</code> · ${esc(c.type)} · ${esc(c.axis)} · ${groundingBadge(c.grounding)} · line ${esc(c.locator)}</p>` +
      `<div class="evidence">${c.evidence_html}</div>${lean ? `<p class="lean-row">${lean}</p>` : ''}</article>`;
  }).join('');
  math(body);
}

function renderDrawer() {
  $('#drawer-title').textContent = drawerCtx && drawerCtx.envNumber ? 'Tutor · ' + (drawerCtx.envLabel ? drawerCtx.envNumber : drawerCtx.envNumber) : 'Tutor';
  $('#drawer-tabs').innerHTML = TABS.map(([k, t]) => `<button class="tab${k === drawerTab ? ' active' : ''}" data-tab="${k}" role="tab" aria-selected="${k === drawerTab}">${t}</button>`).join('');
  $$('#drawer-tabs .tab').forEach((b) => b.addEventListener('click', () => { drawerTab = b.dataset.tab; renderDrawer(); }));
  const body = $('#drawer-body');
  body.scrollTop = 0;
  if (drawerTab === 'quiz') renderQuiz(body, drawerCtx, data, menv());
  else if (drawerTab === 'touchstones') { renderTouchstoneCard(body, drawerCtx, data); math(body); }
  else if (drawerTab === 'ask') renderAsk(body, drawerCtx, data, menv());
  else renderClaims(body, drawerCtx);
}

// ---------------------------------------------------------------------------------------- selection popover
function hidePop() { $('#popover').hidden = true; }

function updateSelection() {
  const sel = window.getSelection();
  if (!sel || sel.rangeCount === 0 || sel.isCollapsed) { hidePop(); return; }
  const text = sel.toString().trim();
  if (text.length < 3) { hidePop(); return; }
  const range = sel.getRangeAt(0);
  const reader = $('#reader');
  if (!reader.contains(range.commonAncestorContainer)) { hidePop(); return; }
  popSnap = { text, tex: rangeToTex(range), node: range.commonAncestorContainer };
  const pop = $('#popover');
  pop.hidden = false;
  const rect = range.getBoundingClientRect();
  const pw = pop.offsetWidth;
  const ph = pop.offsetHeight;
  let top = rect.top - ph - 10;
  if (top < 56) top = rect.bottom + 10;
  let left = rect.left + rect.width / 2 - pw / 2;
  left = Math.max(8, Math.min(left, window.innerWidth - pw - 8));
  pop.style.top = Math.round(top) + 'px';
  pop.style.left = Math.round(left) + 'px';
}

let selTimer = null;
function onSelectionChange() {
  clearTimeout(selTimer);
  selTimer = setTimeout(updateSelection, 400);
}

function wireInteractions() {
  const reader = $('#reader');
  reader.addEventListener('pointerup', () => setTimeout(updateSelection, 20));
  document.addEventListener('selectionchange', onSelectionChange);
  window.addEventListener('scroll', hidePop, { passive: true });
  const pop = $('#popover');
  pop.addEventListener('pointerdown', (e) => e.preventDefault());
  pop.addEventListener('mousedown', (e) => e.preventDefault());
  pop.addEventListener('click', (e) => {
    const b = e.target.closest('[data-act]');
    if (!b || !popSnap) return;
    const ctx = ctxFromElement(popSnap.node, { selectedText: popSnap.text, selectedTex: popSnap.tex });
    openDrawer(b.dataset.act, ctx);
    hidePop();
  });
  reader.addEventListener('click', (e) => {
    const b = e.target.closest('[data-action]');
    if (!b) return;
    const act = b.dataset.action;
    const ctx = ctxFromElement(b);
    if (act === 'claims') ctx.claimsRequest = csv(b.dataset.claims);
    openDrawer(act === 'quiz' ? 'quiz' : act === 'touchstones' ? 'touchstones' : 'claims', ctx);
  });
  $('#drawer-close').addEventListener('click', closeDrawer);
  $('#btn-drawer').addEventListener('click', () => {
    if ($('#drawer').classList.contains('open')) { closeDrawer(); return; }
    openDrawer('quiz', ctxFromElement(visibleSection()));
  });
  $('#btn-toc').addEventListener('click', () => $('#toc').classList.toggle('open'));
  document.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') { hidePop(); closeDrawer(); $('#toc').classList.remove('open'); }
  });
  document.addEventListener('visibilitychange', () => { if (!document.hidden) checkForUpdate(); });
  window.addEventListener('hashchange', route);
}

// ---------------------------------------------------------------------------------------- init
(async function init() {
  applySettings();
  try {
    await Promise.all([loadAll(), whenKatexReady(10000)]);
  } catch (e) {
    $('#reader').innerHTML = '<p class="fatal">The CRM Reader data bundle could not be loaded: ' + esc(e.message) + '</p>';
    return;
  }
  setBadge();
  buildTOC();
  wireInteractions();
  registerSW();
  try {
    const last = localStorage.getItem('crmReader.lastHash.v1');
    localStorage.setItem('crmReader.lastHash.v1', version.bundle_hash);
    if (last && last !== version.bundle_hash) announceUpdate(version);
  } catch (_) { /* storage unavailable */ }
  if (!location.hash) location.hash = '#/invitation/top';
  else await route();
  if (!location.hash.startsWith('#/')) await route();
})();
