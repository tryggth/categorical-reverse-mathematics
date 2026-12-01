/* touchstones.js — "Test on Touchstones" card: how the highlighted concept behaves across the
 * relevant Touchstones, side by side, with direct links to HomotopyCRM/*.lean declarations. */
import { esc } from './render.js';

function norm(s) { return String(s || ''); }

/** Touchstone ids relevant to a context: env ids, deck ids, and keyword hits in the selection. */
export function touchstoneIdsFor(ctx, data) {
  const ids = [];
  const add = (id) => { if (id && !ids.includes(id) && data.byId[id]) ids.push(id); };
  (ctx.touchstoneIds || []).forEach(add);
  (ctx.deckIds || []).forEach((d) => {
    const deck = data.decksById[d];
    if (deck) deck.touchstones.forEach(add);
  });
  const hay = norm(ctx.selectedTex) + ' ' + norm(ctx.selectedText);
  if (hay.trim().length > 2) {
    const low = hay.toLowerCase();
    for (const t of data.touchstones) {
      if (ids.includes(t.id)) continue;
      if (t.keywords.some((kw) => (kw.length <= 4 ? hay.includes(kw) : low.includes(kw.toLowerCase())))) add(t.id);
    }
  }
  return ids;
}

function leanLink(data, decl) {
  const l = data.leanLinks.decls[decl];
  if (!l) return `<li><code>${esc(decl)}</code></li>`;
  return `<li><a href="${esc(l.url)}" target="_blank" rel="noopener"><code>${esc(decl)}</code></a> ` +
    `<span class="muted">${esc(l.module)}#L${l.line}</span>` +
    (l.signature ? `<details><summary>signature</summary><pre>${esc(l.signature)}</pre></details>` : '') + '</li>';
}

export function renderTouchstoneCard(root, ctx, data) {
  let ids = touchstoneIdsFor(ctx, data);
  const note = [];
  if (!ids.length) {
    ids = data.matrix.columns.slice();
    note.push('<p class="muted">No Touchstone was singled out for this passage; showing the full Anchor Witness and baseline matrix.</p>');
  }
  const ts = ids.map((i) => data.byId[i]);
  const matrixTs = ts.filter((t) => t.kind !== 'local');
  const locals = ts.filter((t) => t.kind === 'local');
  const axes = data.matrix.axes;

  let html = '<div class="ts-card">' + note.join('');
  if (ctx.selectedText) html += `<p class="sel-quote"><span class="muted">Selected:</span> “${esc(ctx.selectedText.slice(0, 280))}${ctx.selectedText.length > 280 ? '…' : ''}”</p>`;
  if (matrixTs.length) {
    html += '<div class="table-wrap"><table class="ts-matrix"><thead><tr><th>Axis</th>' +
      matrixTs.map((t) => `<th><span class="ts-kind ${esc(t.kind)}">${esc(t.kind)}</span><br>${t.name_tex}</th>`).join('') + '</tr></thead><tbody>';
    for (const ax of axes) {
      const row = matrixTs.map((t) => `<td>${t.behavior[ax] || '—'}</td>`).join('');
      html += `<tr><th scope="row">Axis ${ax}</th>${row}</tr>`;
    }
    const notesRow = matrixTs.map((t) => `<td>${(t.notes || []).join('<br>') || '—'}</td>`).join('');
    html += `<tr><th scope="row">Notes</th>${notesRow}</tr></tbody></table></div>`;
  }
  if (locals.length) {
    html += '<h4>Finite socks models (local countermodels)</h4><ul class="ts-locals">' +
      locals.map((t) => `<li><strong>${t.name_tex}</strong> — ${(t.notes || []).join(' ')}</li>`).join('') + '</ul>';
  }
  const lean = [];
  (ctx.leanDecls || []).forEach((d) => { if (!lean.includes(d)) lean.push(d); });
  if (lean.length) html += '<h4>Lean 4 declarations for this passage</h4><ul class="lean-list">' + lean.map((d) => leanLink(data, d)).join('') + '</ul>';
  const mods = [];
  ts.forEach((t) => { if (t.lean_url && !mods.includes(t.lean_url)) mods.push(t.lean_url); });
  if (mods.length) {
    html += '<h4>Touchstone modules</h4><ul class="lean-list">' + mods.map((u) => `<li><a href="${esc(u)}" target="_blank" rel="noopener">${esc(u.split('/').slice(-2).join('/'))}</a></li>`).join('') + '</ul>';
  }
  html += '</div>';
  root.innerHTML = html;
}
