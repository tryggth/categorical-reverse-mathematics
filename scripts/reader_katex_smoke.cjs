#!/usr/bin/env node
/* KaTeX render smoke test for the CRM-Reader data bundle (Spec 07 Phase 1).
 * Renders every math segment found in the MCQ bank, the reader sections, the glossary and the
 * Touchstone registry with throwOnError:true. Claims-catalog math is checked in warn-only mode.
 * Exit status 1 on any gating failure. */
'use strict';
const fs = require('fs');
const path = require('path');

const ROOT = path.resolve(__dirname, '..');
const R = path.join(ROOT, 'home_page', 'reader');
const D = path.join(R, 'data');
const katex = require(path.join(R, 'vendor', 'katex', 'katex.min.js'));
const macros = JSON.parse(fs.readFileSync(path.join(D, 'katex_macros.json'), 'utf8'));
const load = (n) => JSON.parse(fs.readFileSync(path.join(D, n), 'utf8'));

const unesc = (s) => s.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');

function mathSegments(str) {
  const out = [];
  let i = 0;
  while (i < str.length) {
    const c = str[i];
    if (c === '\\') { i += 2; continue; }
    if (c === '$') {
      let j = i + 1;
      while (j < str.length) {
        if (str[j] === '\\') { j += 2; continue; }
        if (str[j] === '$') break;
        j++;
      }
      if (j >= str.length) { out.push({ tex: null, err: 'unbalanced $' }); break; }
      out.push({ tex: str.slice(i + 1, j) });
      i = j + 1;
      continue;
    }
    i++;
  }
  return out;
}

const stats = { gating: { segments: 0, failures: [] }, claims: { segments: 0, failures: [] } };

function check(cat, where, tex, display) {
  const s = stats[cat];
  s.segments++;
  try {
    katex.renderToString(tex, { throwOnError: true, strict: 'ignore', displayMode: !!display, macros: Object.assign({}, macros) });
  } catch (e) {
    s.failures.push({ where, tex: tex.slice(0, 120), err: String(e.message || e).slice(0, 160) });
  }
}

function checkText(cat, where, str, isHtml) {
  if (typeof str !== 'string') return;
  for (const seg of mathSegments(str)) {
    if (seg.tex === null) { stats[cat].segments++; stats[cat].failures.push({ where, tex: str.slice(0, 80), err: seg.err }); continue; }
    check(cat, where, isHtml ? unesc(seg.tex) : seg.tex, false);
  }
}

// ---- MCQ bank
const bank = load('mcq_bank_phase1.json');
for (const d of bank.decks) {
  checkText('gating', `bank:${d.id}:title`, d.title, false);
  for (const r of d.rungs) {
    checkText('gating', `bank:${r.id}:stem`, r.stem_tex, false);
    checkText('gating', `bank:${r.id}:correct`, r.correct.option_tex, false);
    checkText('gating', `bank:${r.id}:confirm`, r.correct.confirmation, false);
    for (const x of r.distractors) {
      checkText('gating', `bank:${x.id}:option`, x.option_tex, false);
      checkText('gating', `bank:${x.id}:touchstone`, x.refuting_touchstone, false);
      checkText('gating', `bank:${x.id}:diagnosis`, x.two_sentence_diagnosis, false);
    }
  }
}

// ---- Sections
function walkBlocks(blocks, where) {
  for (const b of blocks || []) {
    switch (b.type) {
      case 'p': case 'h4': checkText('gating', where, b.html, true); break;
      case 'math': check('gating', where + ':display', b.tex, true); break;
      case 'list':
        for (const it of b.items) { checkText('gating', where + ':label', it.label, true); walkBlocks(it.blocks, where); }
        break;
      case 'env':
        checkText('gating', `${where}/${b.label || b.number}:title`, b.title_html, true);
        walkBlocks(b.blocks, `${where}/${b.label || b.number}`);
        if (b.proof) walkBlocks(b.proof, `${where}/${b.label || b.number}/proof`);
        break;
      case 'proof': walkBlocks(b.blocks, where + '/proof'); break;
      case 'table':
        checkText('gating', `${where}/${b.label}:caption`, b.caption_html, true);
        for (const row of b.header.concat(b.rows)) for (const cell of row) checkText('gating', `${where}/${b.label}:cell`, cell, true);
        break;
      case 'figure': checkText('gating', `${where}/${b.label}:caption`, b.caption_html, true); break;
      case 'epigraph': checkText('gating', where + ':epigraph', b.quote_html, true); checkText('gating', where + ':epigraph', b.attribution_html, true); break;
      default: break;
    }
  }
}
const secs = load('reader_sections.json');
for (const m of secs.modules) {
  if (m.epigraph) { checkText('gating', `${m.id}:epigraph`, m.epigraph.quote_html, true); }
  walkBlocks(m.intro_blocks, `${m.id}/intro`);
  for (const s of m.sections) {
    checkText('gating', `${m.id}/${s.number}:title`, s.title_html, true);
    walkBlocks(s.blocks, `${m.id}/${s.number}`);
  }
}

// ---- Glossary + registry
const gt = load('glossary_touchstones.json');
for (const t of gt.glossary) {
  for (const r of t.rows) {
    checkText('gating', `glossary:${t.id}:symbol`, r.symbol_html, true);
    checkText('gating', `glossary:${t.id}:meaning`, r.meaning_html, true);
    checkText('gating', `glossary:${t.id}:context`, r.context_html, true);
  }
}
for (const t of gt.touchstones) {
  checkText('gating', `registry:${t.id}:name`, t.name_tex, false);
  for (const [ax, v] of Object.entries(t.behavior)) checkText('gating', `registry:${t.id}:${ax}`, v, false);
  for (const n of t.notes) checkText('gating', `registry:${t.id}:note`, n, false);
}

// ---- Claims (warn-only)
const cl = load('claims_index.json');
for (const c of cl.claims) {
  checkText('claims', `claim:${c.id}:title`, c.title, false);
  checkText('claims', `claim:${c.id}:evidence`, c.evidence_html, true);
}

function report(cat) {
  const s = stats[cat];
  console.log(`[${cat}] math segments rendered: ${s.segments}; failures: ${s.failures.length}`);
  for (const f of s.failures.slice(0, 20)) console.log(`  FAIL ${f.where} :: ${f.err} :: ${f.tex}`);
}
report('gating');
report('claims');
console.log(`KaTeX ${katex.version || '?'}; macros loaded: ${Object.keys(macros).length}`);
if (stats.gating.failures.length) { console.log('KATEX SMOKE: FAIL'); process.exit(1); }
console.log('KATEX SMOKE: PASS' + (stats.claims.failures.length ? ` (claims warn-only failures: ${stats.claims.failures.length})` : ''));
