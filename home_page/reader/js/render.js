/* render.js — turns the static reader_sections.json blocks into HTML and wraps KaTeX auto-render.
 * All HTML in the bundle is produced by scripts/build_reader_bundle.py from the frozen monograph
 * sources (trusted, deterministic); dynamic attribute values are escaped here. */

export function esc(s) {
  return String(s == null ? '' : s)
    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

export function stripTags(html) {
  return String(html || '').replace(/<[^>]*>/g, '').replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&')
    .replace(/&lt;/g, '<').replace(/&gt;/g, '>');
}

const GROUNDING = {
  'Proved by Lean code': ['LeanOK', 'lean-ok'],
  'English language proof in monograph': ['MonographProof', 'monograph'],
  'External theorem': ['External', 'external'],
  'Folklore': ['Folklore', 'folklore'],
  'Unfounded': ['Open', 'open'],
};

export function groundingBadge(grounding) {
  const g = GROUNDING[grounding];
  if (!g) return '';
  return `<span class="badge g-${g[1]}" title="${esc(grounding)}">${g[0]}</span>`;
}

function primaryClaim(b, ctx) {
  const keys = [b.label].concat(b.label && ctx.aliasOf ? [ctx.aliasOf[b.label]] : []).filter(Boolean);
  for (const id of b.claim_ids || []) {
    if (keys.includes(id) && ctx.claimsById[id]) return ctx.claimsById[id];
  }
  return null;
}

function chips(b, ctx, opts) {
  const parts = [];
  const claim = primaryClaim(b, ctx);
  if (claim) {
    parts.push(`<button class="badge g-btn ${(GROUNDING[claim.grounding] || ['', 'x'])[1]}" data-action="claims" data-claims="${esc(claim.id)}" title="${esc(claim.grounding)} — click for the catalog row">${(GROUNDING[claim.grounding] || [claim.grounding])[0]}</button>`);
  } else if ((b.claim_ids || []).length) {
    parts.push(`<button class="badge g-btn monograph" data-action="claims" data-claims="${esc(b.claim_ids.join(','))}" title="Cataloged claims in this passage">Claims (${b.claim_ids.length})</button>`);
  }
  if (b.leanwitness) parts.push('<span class="badge g-lean-witness" title="Concrete finite Touchstone witness mechanized in Lean 4 (\\leanwitness)">LeanWitness</span>');
  if (b.leanok) parts.push('<span class="badge g-lean-ok" title="Strict \\leanok node">LeanOK</span>');
  if ((opts.deckIds || []).length) parts.push('<button class="chip chip-quiz" data-action="quiz" title="Three-rung countermodel drill">Quiz (3 Rungs)</button>');
  parts.push('<button class="chip chip-ts" data-action="touchstones" title="Behavior across the Touchstones, with Lean links">Touchstones</button>');
  return `<span class="env-badges">${parts.join('')}</span>`;
}

function unionDecks(blocks, acc) {
  for (const b of blocks || []) {
    if (b.deck_ids) b.deck_ids.forEach((d) => acc.add(d));
    if (b.type === 'env') { unionDecks(b.blocks, acc); unionDecks(b.proof, acc); }
    if (b.type === 'list') b.items.forEach((it) => unionDecks(it.blocks, acc));
  }
  return acc;
}

export function blocksHTML(blocks, ctx) {
  return (blocks || []).map((b) => blockHTML(b, ctx)).join('');
}

function dataAttrs(b) {
  return `data-env-label="${esc(b.label || '')}" data-number="${esc(b.number || '')}" ` +
    `data-decks="${esc((b.deck_ids || []).join(','))}" data-ts="${esc((b.touchstone_ids || []).join(','))}" ` +
    `data-lean="${esc((b.lean_decls || []).join(','))}" data-claims="${esc((b.claim_ids || []).join(','))}"`;
}

function blockHTML(b, ctx) {
  switch (b.type) {
    case 'p': return `<p>${b.html}</p>`;
    case 'h4': return `<h4 class="para-head">${b.html}</h4>`;
    case 'math': return `<div class="math-display">\\[${esc(b.tex)}\\]</div>`;
    case 'epigraph':
      return `<blockquote class="epigraph"><p>${b.quote_html}</p><footer>${b.attribution_html}</footer></blockquote>`;
    case 'list': {
      const tag = b.ordered ? 'ol' : 'ul';
      return `<${tag} class="lst ${b.ordered ? 'ordered' : 'bullets'}">` +
        b.items.map((it) => `<li><span class="lbl">${it.label}</span><div class="li-body">${blocksHTML(it.blocks, ctx)}</div></li>`).join('') +
        `</${tag}>`;
    }
    case 'proof':
      return `<details class="proof"><summary>Proof</summary>${blocksHTML(b.blocks, ctx)}</details>`;
    case 'env': {
      const head = `<header class="env-head"><span class="env-kind">${esc(b.display)}</span>` +
        (b.title_html ? ` <span class="env-title">(${b.title_html})</span>` : '') +
        chips(b, ctx, { deckIds: b.deck_ids }) + '</header>';
      return `<section class="env env-${esc(b.kind.toLowerCase())}" id="${esc(b.anchor)}" ${dataAttrs(b)}>${head}` +
        `<div class="env-body">${blocksHTML(b.blocks, ctx)}</div>` +
        (b.proof ? `<details class="proof"><summary>Proof</summary>${blocksHTML(b.proof, ctx)}</details>` : '') +
        '</section>';
    }
    case 'table': {
      const th = b.header.map((row) => '<tr>' + row.map((c) => `<th>${c}</th>`).join('') + '</tr>').join('');
      const tb = b.rows.map((row) => '<tr>' + row.map((c, i) => (i === 0 ? `<th scope="row">${c}</th>` : `<td>${c}</td>`)).join('') + '</tr>').join('');
      return `<figure class="tbl" id="${esc(b.anchor)}" ${dataAttrs(b)}>` +
        `<figcaption><span class="env-kind">${esc(b.display)}.</span> ${b.caption_html} ${chips(b, ctx, { deckIds: b.deck_ids })}</figcaption>` +
        `<div class="table-wrap"><table><thead>${th}</thead><tbody>${tb}</tbody></table></div></figure>`;
    }
    case 'figure':
      return `<figure class="fig" id="${esc(b.anchor)}" ${dataAttrs(b)}>` +
        `<div class="fig-note">${esc(b.note)}</div>` +
        `<figcaption><span class="env-kind">${esc(b.display)}.</span> ${b.caption_html} ${chips(b, ctx, { deckIds: b.deck_ids })}</figcaption></figure>`;
    default: return '';
  }
}

export function sectionHTML(sec, ctx) {
  const decks = unionDecks(sec.blocks, new Set(sec.deck_ids || []));
  const lvl = sec.level === 1 ? 2 : 3;
  const badges = chips({ label: sec.label, claim_ids: sec.claim_ids, leanwitness: sec.leanwitness, leanok: sec.leanok }, ctx, { deckIds: [...decks] });
  return `<section class="sec level${sec.level}" id="${esc(sec.id)}" data-section-label="${esc(sec.label || '')}" ` +
    `data-module="${esc(ctx.moduleId)}" data-number="${esc(sec.number)}" data-decks="${esc([...decks].join(','))}" ` +
    `data-ts="${esc((sec.touchstone_ids || []).join(','))}" data-lean="${esc((sec.lean_decls || []).join(','))}" ` +
    `data-claims="${esc((sec.claim_ids || []).join(','))}">` +
    `<h${lvl} class="sec-title"><span class="sec-num">${esc(sec.number)}</span> <span class="sec-name">${sec.title_html}</span></h${lvl}>` +
    `<div class="sec-badges">${badges}</div>` + blocksHTML(sec.blocks, ctx) + '</section>';
}

/** Index of anchor -> section id (including nested environments/tables/figures). */
export function buildAnchorIndex(mod) {
  const idx = { top: mod.sections[0] ? mod.sections[0].id : null };
  function walk(blocks, secId) {
    for (const b of blocks || []) {
      if (b.anchor) idx[b.anchor] = secId;
      if (b.type === 'env') { walk(b.blocks, secId); walk(b.proof, secId); }
      if (b.type === 'list') b.items.forEach((it) => walk(it.blocks, secId));
      if (b.type === 'proof') walk(b.blocks, secId);
    }
  }
  for (const s of mod.sections) { idx[s.id] = s.id; walk(s.blocks, s.id); }
  return idx;
}

/** Collect environments/tables/figures for the "Formal environments" navigator. */
export function listEnvironments(mod) {
  const out = [];
  function walk(blocks, secId) {
    for (const b of blocks || []) {
      if (b.type === 'env' || b.type === 'table' || b.type === 'figure') {
        out.push({ anchor: b.anchor, display: b.display, title_html: b.title_html || null, caption_html: b.caption_html || null, sec: secId });
      }
      if (b.type === 'env') walk(b.blocks, secId);
    }
  }
  for (const s of mod.sections) walk(s.blocks, s.id);
  return out;
}

// ---- KaTeX helpers ----
export function renderMath(el, macros) {
  if (typeof window === 'undefined' || typeof window.renderMathInElement !== 'function') return false;
  window.renderMathInElement(el, {
    delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '$', right: '$', display: false }],
    macros: Object.assign({}, macros || {}),
    throwOnError: false,
    strict: 'ignore',
    trust: false,
  });
  return true;
}

export function whenKatexReady(timeoutMs) {
  return new Promise((resolve) => {
    const t0 = Date.now();
    (function poll() {
      if (typeof window.renderMathInElement === 'function' && window.katex) return resolve(true);
      if (Date.now() - t0 > (timeoutMs || 8000)) return resolve(false);
      setTimeout(poll, 40);
    })();
  });
}

function replaceKatexWithTex(root) {
  root.querySelectorAll('.katex-display').forEach((d) => {
    const a = d.querySelector('annotation[encoding="application/x-tex"]');
    d.replaceWith(document.createTextNode(a ? ' $' + a.textContent + '$ ' : ' '));
  });
  root.querySelectorAll('.katex').forEach((k) => {
    const a = k.querySelector('annotation[encoding="application/x-tex"]');
    k.replaceWith(document.createTextNode(a ? '$' + a.textContent + '$' : ''));
  });
}

/** Plain text of a DOM node with every rendered formula replaced by its TeX source. */
export function nodeToTex(node, maxLen) {
  const c = node.cloneNode(true);
  replaceKatexWithTex(c);
  const t = (c.textContent || '').replace(/\s+/g, ' ').trim();
  return maxLen ? t.slice(0, maxLen) : t;
}

/** Selected text of a Range with formulas replaced by TeX (range expanded to whole formulas). */
export function rangeToTex(range) {
  const r = range.cloneRange();
  const up = (n) => (n.nodeType === 1 ? n : n.parentElement);
  const s = up(r.startContainer) && up(r.startContainer).closest('.katex-display, .katex');
  const e = up(r.endContainer) && up(r.endContainer).closest('.katex-display, .katex');
  if (s) r.setStartBefore(s.closest('.katex-display') || s);
  if (e) r.setEndAfter(e.closest('.katex-display') || e);
  const holder = document.createElement('div');
  holder.appendChild(r.cloneContents());
  replaceKatexWithTex(holder);
  return (holder.textContent || '').replace(/\s+/g, ' ').trim();
}
