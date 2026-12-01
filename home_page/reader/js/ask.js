/* ask.js — "Ask / Unpack": builds a strict grounded context packet and either calls Gemini directly
 * from the browser (bring-your-own key, Settings) or copies a self-contained grounded prompt. */
import { esc } from './render.js';

const HEADER = 'You are assisting a reader of *Categorical Reverse Mathematics, Vol. I (v2.3)* by James F. Walters. ' +
  'Answer ONLY from the CONTEXT PACKET; say explicitly when the packet does not support a claim; keep TeX in $…$. ' +
  'Task: (1) restate the selection plainly, (2) name the comparison/obstruction it encodes, ' +
  '(3) test it against the listed Touchstones, (4) list prerequisites.';

function hasTerm(hay, low, term) {
  const t = term.length <= 3 ? term : term;
  const re = new RegExp('(^|[^A-Za-z])' + t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '($|[^A-Za-z])', term.length <= 3 ? '' : 'i');
  return re.test(term.length <= 3 ? hay : low);
}

export function buildPacket(ctx, data) {
  const selected = (ctx.selectedTex || ctx.selectedText || ctx.contextTex || '').trim();
  const hay = selected + ' ' + (ctx.contextTex || '');
  const low = hay.toLowerCase();

  // nearest claim rows: env claims, then section claims, then claims sharing Lean declarations
  const claimIds = [];
  const addC = (id) => { if (id && data.claimsById[id] && !claimIds.includes(id)) claimIds.push(id); };
  (ctx.claimIds || []).forEach(addC);
  (ctx.sectionClaimIds || []).forEach(addC);
  if (claimIds.length < 5 && (ctx.leanDecls || []).length) {
    for (const c of data.claims) {
      if (claimIds.length >= 5) break;
      if (c.lean_decls.some((d) => ctx.leanDecls.includes(d))) addC(c.id);
    }
  }
  const claims = claimIds.slice(0, 5).map((id) => {
    const c = data.claimsById[id];
    return { id: c.id, type: c.type, title: c.title, axis: c.axis, grounding: c.grounding,
      evidence_raw: c.evidence_raw.length > 800 ? c.evidence_raw.slice(0, 800) + '…' : c.evidence_raw, lean_decls: c.lean_decls };
  });

  // glossary definitions whose match terms occur in the selection or passage
  const gl = [];
  for (const t of data.glossary) {
    for (const r of t.rows) {
      if (gl.length >= 8) break;
      if (r.match_terms.some((m) => hasTerm(hay, low, m))) {
        gl.push({ table: t.title, symbol_tex: r.symbol_tex, meaning: r.meaning_html.replace(/<[^>]*>/g, ''), context: r.context_html.replace(/<[^>]*>/g, '') });
      }
    }
  }

  // Lean signatures
  const decls = [];
  (ctx.leanDecls || []).forEach((d) => { if (!decls.includes(d)) decls.push(d); });
  claims.forEach((c) => c.lean_decls.forEach((d) => { if (!decls.includes(d)) decls.push(d); }));
  const lean = [];
  for (const d of decls) {
    const l = data.leanLinks.decls[d];
    if (l && lean.length < 8) lean.push({ decl: d, url: l.url, signature: l.signature });
  }

  return {
    selected_text: selected,
    location: { module: ctx.module || null, section: ctx.sectionNumber || null, env_label: ctx.envLabel || null, env_number: ctx.envNumber || null },
    nearest_claim_rows: claims,
    glossary_defs: gl,
    lean_signatures: lean,
    touchstones: (ctx.touchstoneIds || []).slice(),
  };
}

export function buildPrompt(packet, question) {
  return HEADER + (question ? '\n\nReader question: ' + question : '') +
    '\n\nCONTEXT PACKET (JSON):\n' + JSON.stringify(packet, null, 2);
}

export async function copyText(text) {
  try {
    if (navigator.clipboard && window.isSecureContext) {
      await navigator.clipboard.writeText(text);
      return true;
    }
  } catch (_) { /* fall through */ }
  const ta = document.createElement('textarea');
  ta.value = text;
  ta.setAttribute('readonly', '');
  ta.style.position = 'fixed';
  ta.style.opacity = '0';
  document.body.appendChild(ta);
  ta.select();
  let ok = false;
  try { ok = document.execCommand('copy'); } catch (_) { ok = false; }
  ta.remove();
  return ok;
}

export function extractAnswer(json) {
  const parts = [];
  for (const st of json.steps || []) {
    if (st.type === 'model_output') {
      for (const c of st.content || []) if (c && typeof c.text === 'string') parts.push(c.text);
    }
  }
  if (parts.length) return parts.join('');
  const outs = json.outputs || [];
  if (outs.length && outs[outs.length - 1] && typeof outs[outs.length - 1].text === 'string') return outs[outs.length - 1].text;
  return '';
}

export async function askGemini(prompt, key, model) {
  const ctl = new AbortController();
  const timer = setTimeout(() => ctl.abort(), 90000);
  try {
    const res = await fetch('https://generativelanguage.googleapis.com/v1beta/interactions', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', 'x-goog-api-key': key },
      body: JSON.stringify({ model: model || 'gemini-3.8-flash', input: prompt, store: false }),
      signal: ctl.signal,
    });
    let json = null;
    try { json = await res.json(); } catch (_) { json = null; }
    if (!res.ok) {
      const msg = json && json.error && json.error.message ? json.error.message : ('HTTP ' + res.status);
      throw new Error(msg);
    }
    const text = extractAnswer(json || {});
    if (!text) throw new Error('The response contained no model_output text.');
    return text;
  } finally {
    clearTimeout(timer);
  }
}

export function renderAsk(root, ctx, data, env) {
  // env: { getKey, getModel, renderMath, toast }
  const packet = buildPacket(ctx, data);
  const key = env.getKey();
  root.innerHTML =
    '<div class="ask-card">' +
    '<label class="lbl-block" for="ask-q">Your question (optional)</label>' +
    '<textarea id="ask-q" rows="2" placeholder="e.g. Why does the pair swap decide the coproduct case?"></textarea>' +
    `<p class="muted">Context packet: ${packet.nearest_claim_rows.length} claim row(s), ${packet.glossary_defs.length} glossary definition(s), ${packet.lean_signatures.length} Lean signature(s), ${packet.touchstones.length} Touchstone id(s).</p>` +
    '<div class="row-btns"><button class="btn primary" id="ask-copy">Copy Grounded Prompt</button>' +
    (key ? `<button class="btn" id="ask-gemini">Ask Gemini (${esc(env.getModel())})</button>` : '<span class="muted">Add a Gemini API key in Settings to ask directly from the browser.</span>') +
    '</div><div id="ask-out" class="ask-out" aria-live="polite"></div>' +
    '<details><summary>Context packet (JSON)</summary><pre id="ask-pre"></pre></details></div>';
  root.querySelector('#ask-pre').textContent = JSON.stringify(packet, null, 2);
  const q = () => root.querySelector('#ask-q').value.trim();
  root.querySelector('#ask-copy').addEventListener('click', async () => {
    const ok = await copyText(buildPrompt(packet, q()));
    env.toast(ok ? 'Grounded prompt copied to clipboard' : 'Copy failed — select the packet below manually');
  });
  const g = root.querySelector('#ask-gemini');
  if (g) {
    g.addEventListener('click', async () => {
      const out = root.querySelector('#ask-out');
      out.textContent = 'Asking Gemini…';
      g.disabled = true;
      try {
        const text = await askGemini(buildPrompt(packet, q()), env.getKey(), env.getModel());
        out.innerHTML = '';
        text.split(/\n{2,}/).forEach((para) => {
          const p = document.createElement('p');
          p.textContent = para;
          p.className = 'answer-p';
          out.appendChild(p);
        });
        env.renderMath(out);
      } catch (e) {
        out.textContent = 'Gemini request failed: ' + (e && e.message ? e.message : String(e));
      } finally {
        g.disabled = false;
      }
    });
  }
}
