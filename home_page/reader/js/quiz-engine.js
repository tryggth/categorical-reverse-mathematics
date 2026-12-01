/* quiz-engine.js — pure (DOM-free) logic of the 3-rung countermodel tutor.
 *
 * Rules
 *  - A rung is cleared only by an attempt that picks the correct option immediately (zero wrong picks).
 *  - A wrong pick ends the attempt: the Touchstone-grounded diagnosis is shown, every option is
 *    disabled, and the learner must press "Retry rung", which reshuffles the options and resets.
 *  - The deck is mastered when all three rungs are cleared. */

export const RUNGS = 3;

export function hash32(str) {
  let h = 0x811c9dc5;
  for (let i = 0; i < str.length; i++) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h >>> 0;
}

function mulberry32(a) {
  return function () {
    a |= 0;
    a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function seededShuffle(options, seed) {
  const a = options.slice();
  const rnd = mulberry32(hash32(String(seed)));
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    const t = a[i];
    a[i] = a[j];
    a[j] = t;
  }
  return a;
}

export function createDeckState(deck, saved, opts) {
  const replay = !!(opts && opts.replay);
  const cleared = replay ? [false, false, false] : ((saved && saved.cleared) || [false, false, false]).slice(0, RUNGS);
  while (cleared.length < RUNGS) cleared.push(false);
  let rungIdx = cleared.findIndex((c) => !c);
  let finished = false;
  if (rungIdx < 0) {
    finished = true;
    rungIdx = RUNGS - 1;
  }
  return {
    deck,
    rungIdx,
    attempt: 1,
    picked: null,
    outcome: null, // null | 'correct' | 'wrong'
    cleared,
    attempts: (saved && saved.attempts) || 0,
    wrongPicks: (saved && saved.wrong_picks) || 0,
    masteredAt: (saved && saved.mastered_at) || null,
    finished,
  };
}

export function currentQuestion(state) {
  return state.deck.rungs[state.rungIdx];
}

export function optionsFor(state) {
  const q = currentQuestion(state);
  const all = [{ id: q.correct.id, option_tex: q.correct.option_tex, correct: true }]
    .concat(q.distractors.map((d) => ({ id: d.id, option_tex: d.option_tex, correct: false })));
  return seededShuffle(all, q.id + '#' + state.attempt);
}

export function pick(state, optionId) {
  if (state.outcome !== null) return { ignored: true };
  const q = currentQuestion(state);
  state.picked = optionId;
  state.attempts += 1;
  if (optionId === q.correct.id) {
    state.outcome = 'correct';
    state.cleared[state.rungIdx] = true;
    return { correct: true, confirmation: q.correct.confirmation, rung: q.rung };
  }
  const d = q.distractors.find((x) => x.id === optionId);
  if (!d) throw new Error('unknown option ' + optionId);
  state.outcome = 'wrong';
  state.wrongPicks += 1;
  return {
    correct: false,
    tag: d.misconception_tag,
    touchstone: d.refuting_touchstone,
    diagnosis: d.two_sentence_diagnosis,
    optionId,
  };
}

export function retryRung(state) {
  if (state.outcome !== 'wrong') throw new Error('retry only after a wrong pick');
  state.attempt += 1;
  state.picked = null;
  state.outcome = null;
  return state;
}

export function advance(state, nowIso) {
  if (state.outcome !== 'correct') throw new Error('advance only after a correct pick');
  if (state.rungIdx >= RUNGS - 1) {
    state.finished = true;
    if (!state.masteredAt) state.masteredAt = nowIso || new Date().toISOString();
    return state;
  }
  state.rungIdx += 1;
  state.attempt = 1;
  state.picked = null;
  state.outcome = null;
  return state;
}

export function toRecord(state) {
  return {
    cleared: state.cleared.slice(),
    attempts: state.attempts,
    wrong_picks: state.wrongPicks,
    mastered_at: state.masteredAt,
  };
}

export function deckProgressSummary(rec) {
  const cleared = rec && rec.cleared ? rec.cleared.filter(Boolean).length : 0;
  return { cleared, mastered: !!(rec && rec.mastered_at), total: RUNGS };
}
