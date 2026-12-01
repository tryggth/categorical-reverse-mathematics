/* quiz-ui.js — "Quiz My Grip": self-paced 3-rung countermodel drill inside the tutor drawer. */
import { stripTags } from './render.js';
import * as eng from './quiz-engine.js';
import * as store from './storage.js';

function el(tag, attrs, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v === false || v == null) continue;
    if (k === 'class') e.className = v;
    else if (k === 'text') e.textContent = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  for (const kid of kids) if (kid != null) e.append(kid);
  return e;
}

function texPlain(s) {
  return String(s || '').replace(/\$/g, '');
}

/** Which decks should the picker offer for this context? */
export function candidateDecks(ctx, data) {
  const out = [];
  const add = (id) => { if (id && data.decksById[id] && !out.includes(id)) out.push(id); };
  (ctx.deckIds || []).forEach(add);
  if (out.length) return { ids: out, how: 'This passage' };
  const hay = ((ctx.selectedTex || '') + ' ' + (ctx.selectedText || '')).trim();
  if (hay.length > 2) {
    const low = hay.toLowerCase();
    const scored = [];
    for (const d of data.decks) {
      let s = 0;
      for (const tid of d.touchstones) {
        const t = data.byId[tid];
        if (t && t.keywords.some((kw) => (kw.length <= 4 ? hay.includes(kw) : low.includes(kw.toLowerCase())))) s += 2;
      }
      for (const w of texPlain(d.title).toLowerCase().split(/[^a-z0-9]+/)) {
        if (w.length >= 5 && low.includes(w)) s += 1;
      }
      if (s > 0) scored.push([s, d.id]);
    }
    scored.sort((a, b) => b[0] - a[0] || (a[1] < b[1] ? -1 : 1));
    scored.slice(0, 4).forEach((x) => add(x[1]));
    if (out.length) return { ids: out, how: 'Matched to your selection' };
  }
  const mod = ctx.module;
  data.decks.filter((d) => !mod || d.module === mod).forEach((d) => add(d.id));
  return { ids: out, how: mod === 'invitation' ? 'All Invitation decks' : (mod ? 'All Chapter 1 decks' : 'All decks') };
}

function dots(rec) {
  const cleared = rec && rec.cleared ? rec.cleared : [false, false, false];
  return el('span', { class: 'dots', 'aria-label': cleared.filter(Boolean).length + ' of 3 rungs cleared' },
    ...cleared.map((c) => el('span', { class: 'dot' + (c ? ' on' : ''), text: c ? '●' : '○' })));
}

export function renderQuiz(root, ctx, data, env) {
  const cand = candidateDecks(ctx, data);
  if (cand.ids.length === 1 && ctx.autoStart !== false) {
    openDeck(root, cand.ids[0], data, env, () => showPicker(root, ctx, data, env, cand));
    return;
  }
  showPicker(root, ctx, data, env, cand);
}

function showPicker(root, ctx, data, env, cand) {
  root.innerHTML = '';
  const wrap = el('div', { class: 'quiz-picker' });
  wrap.append(el('p', { class: 'muted', text: cand.how + ' — pick a 3-rung deck. Every wrong option is a named mathematical heresy refuted by a Touchstone.' }));
  if (ctx.selectedText) wrap.append(el('p', { class: 'sel-quote', text: '“' + ctx.selectedText.slice(0, 200) + (ctx.selectedText.length > 200 ? '…' : '') + '”' }));
  for (const id of cand.ids) {
    const d = data.decksById[id];
    const rec = store.getDeckRec(id);
    const sum = eng.deckProgressSummary(rec);
    const status = sum.mastered ? 'Mastered' : (sum.cleared ? 'In progress' : 'New');
    const card = el('div', { class: 'deck-card' + (sum.mastered ? ' mastered' : '') },
      el('div', { class: 'deck-meta' }, el('span', { class: 'deck-id', text: d.id }), el('span', { class: 'chip-mini', text: d.module === 'invitation' ? 'Invitation' : 'Chapter 1' }), dots(rec), el('span', { class: 'muted', text: status })),
      el('div', { class: 'deck-title', text: d.title }),
      el('button', { class: 'btn primary small', type: 'button', text: sum.mastered ? 'Replay deck' : (sum.cleared ? 'Resume' : 'Start') }));
    card.querySelector('button').addEventListener('click', () => openDeck(root, id, data, env, () => showPicker(root, ctx, data, env, cand), { replay: sum.mastered }));
    wrap.append(card);
  }
  root.append(wrap);
  env.renderMath(root);
}

export function openDeck(root, deckId, data, env, back, opts) {
  const deck = data.decksById[deckId];
  const saved = store.getDeckRec(deckId);
  const state = eng.createDeckState(deck, saved, opts);
  store.logEvent({ type: 'deck_start', deck: deckId, replay: !!(opts && opts.replay) });
  draw(root, state, data, env, back);
}

function targetHref(deck, data) {
  const info = data.labels[deck.target_id];
  if (info && info.in_slice) return '#/' + info.module + '/' + info.anchor;
  return null;
}

function draw(root, state, data, env, back) {
  const deck = state.deck;
  root.innerHTML = '';
  const wrap = el('div', { class: 'quiz' });
  const top = el('div', { class: 'quiz-top' },
    el('button', { class: 'btn small', type: 'button', text: '‹ Decks' }),
    el('span', { class: 'deck-title', text: deck.title }));
  top.querySelector('button').addEventListener('click', () => (back ? back() : null));
  wrap.append(top);

  if (state.finished && state.outcome === null) {
    // deck mastered (reopened or replay finished)
    wrap.append(el('div', { class: 'fb ok' }, el('strong', { text: 'Deck mastered.' }),
      el('p', { text: 'All three rungs cleared: Type / Polarity Check, Touchstone Elimination, Load-Bearing Hypothesis / Heresy Probe.' }),
      el('p', { class: 'muted', text: 'Attempts: ' + state.attempts + ' · wrong picks: ' + state.wrongPicks })));
    const replay = el('button', { class: 'btn primary', type: 'button', text: 'Replay deck' });
    replay.addEventListener('click', () => { const s = eng.createDeckState(deck, store.getDeckRec(deck.id), { replay: true }); draw(root, s, data, env, back); });
    wrap.append(el('div', { class: 'quiz-actions' }, replay));
    root.append(wrap);
    env.renderMath(root);
    return;
  }

  const q = eng.currentQuestion(state);
  wrap.append(el('div', { class: 'rung-head' },
    el('span', { class: 'rung-num', text: 'Rung ' + q.rung + ' / 3' }),
    el('span', { class: 'rung-name', text: q.rung_name }),
    dots({ cleared: state.cleared })));
  wrap.append(el('div', { class: 'stem', text: q.stem_tex }));

  const group = el('div', { class: 'opts', role: 'radiogroup', 'aria-label': 'Answer options' });
  const keys = ['A', 'B', 'C', 'D'];
  eng.optionsFor(state).forEach((o, i) => {
    let cls = 'opt';
    if (state.picked === o.id) cls += state.outcome === 'correct' ? ' correct' : ' wrong';
    const b = el('button', { class: cls, type: 'button', role: 'radio', 'aria-checked': state.picked === o.id ? 'true' : 'false', 'data-id': o.id, disabled: state.outcome !== null },
      el('span', { class: 'opt-key', text: keys[i] }), el('span', { class: 'opt-tex', text: o.option_tex }));
    b.addEventListener('click', () => {
      const res = eng.pick(state, o.id);
      if (res.ignored) return;
      store.logEvent({ type: 'pick', deck: deck.id, q: q.id, option: o.id, correct: !!res.correct, attempt: state.attempt });
      store.saveDeckRec(deck.id, eng.toRecord(state));
      state.lastResult = res;
      draw(root, state, data, env, back);
      const fb = root.querySelector('.fb');
      if (fb && fb.scrollIntoView) fb.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
    });
    group.append(b);
  });
  wrap.append(group);

  const live = el('div', { class: 'fb-live', 'aria-live': 'polite' });
  const res = state.lastResult;
  if (state.outcome === 'wrong' && res) {
    live.append(el('div', { class: 'fb wrong' },
      el('p', {}, el('strong', { text: 'Heresy refuted. ' }), el('span', { class: 'muted', text: 'Misconception: ' }), el('code', { text: res.tag })),
      el('p', { class: 'ts-line' }, el('span', { class: 'muted', text: 'Refuting Touchstone: ' }), el('span', { class: 'tsx', text: res.touchstone })),
      el('p', { class: 'diag', text: res.diagnosis }),
      el('p', { class: 'muted', text: 'A rung is cleared only by a clean attempt — retry it with reshuffled options.' })));
  } else if (state.outcome === 'correct' && res) {
    live.append(el('div', { class: 'fb ok' }, el('p', {}, el('strong', { text: 'Correct. ' })), el('p', { class: 'conf', text: res.confirmation })));
  }
  wrap.append(live);

  const actions = el('div', { class: 'quiz-actions' });
  if (state.outcome === 'wrong') {
    const r = el('button', { class: 'btn primary', type: 'button', text: 'Retry rung' });
    r.addEventListener('click', () => {
      eng.retryRung(state);
      store.logEvent({ type: 'retry', deck: deck.id, q: q.id, attempt: state.attempt });
      state.lastResult = null;
      draw(root, state, data, env, back);
    });
    actions.append(r);
  } else if (state.outcome === 'correct') {
    const last = state.rungIdx >= eng.RUNGS - 1;
    const n = el('button', { class: 'btn primary', type: 'button', text: last ? 'Finish deck' : 'Next rung' });
    n.addEventListener('click', () => {
      eng.advance(state, new Date().toISOString());
      store.saveDeckRec(deck.id, eng.toRecord(state));
      store.logEvent({ type: last ? 'deck_mastered' : 'advance', deck: deck.id, q: q.id });
      state.lastResult = null;
      if (last) { state.outcome = null; }
      draw(root, state, data, env, back);
    });
    actions.append(n);
  }
  const href = targetHref(deck, data);
  if (href) actions.append(el('a', { class: 'btn small', href, text: 'Show in text ↗' }));
  wrap.append(actions);
  root.append(wrap);
  env.renderMath(root);
}
