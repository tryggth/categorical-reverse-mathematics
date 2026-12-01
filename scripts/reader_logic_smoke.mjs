#!/usr/bin/env node
/* Logic smoke test for the DOM-free tutor engine (home_page/reader/js/quiz-engine.js). */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import * as eng from '../home_page/reader/js/quiz-engine.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const bank = JSON.parse(fs.readFileSync(path.join(here, '..', 'home_page', 'reader', 'data', 'mcq_bank_phase1.json'), 'utf8'));
let fails = 0;
let total = 0;
function check(cond, msg) {
  total++;
  if (!cond) { fails++; console.log('FAIL  ' + msg); } else { console.log('ok    ' + msg); }
}

const deck = bank.decks.find((d) => d.id === 'D01');
const wrongOf = (st) => eng.optionsFor(st).find((o) => !o.correct).id;
const rightOf = (st) => eng.optionsFor(st).find((o) => o.correct).id;

// 1. fresh state
let st = eng.createDeckState(deck, null);
check(st.rungIdx === 0 && st.cleared.every((c) => !c) && !st.finished, 'fresh deck starts at rung 1, nothing cleared');

// 2. options: 4 per question, exactly one correct, deterministic per seed
const o1 = eng.optionsFor(st);
const o2 = eng.optionsFor(st);
check(o1.length === 4 && o1.filter((o) => o.correct).length === 1, 'rung 1 offers 4 options with exactly 1 correct');
check(JSON.stringify(o1) === JSON.stringify(o2), 'shuffle is deterministic for the same seed (rung id + attempt)');
const orders = new Set();
for (let a = 1; a <= 24; a++) { const s = eng.createDeckState(deck, null); s.attempt = a; orders.add(eng.optionsFor(s).map((o) => o.id).join('|')); }
check(orders.size > 1, 'different attempts reshuffle the options');
const sh = eng.seededShuffle([1, 2, 3, 4, 5, 6, 7, 8], 'seed-x');
check(sh.slice().sort((a, b) => a - b).join() === '1,2,3,4,5,6,7,8' && JSON.stringify(sh) === JSON.stringify(eng.seededShuffle([1, 2, 3, 4, 5, 6, 7, 8], 'seed-x')), 'seededShuffle is a deterministic permutation');

// 3. a wrong pick blocks advancing
const w = wrongOf(st);
let r = eng.pick(st, w);
check(r.correct === false && r.diagnosis && r.touchstone && r.tag, 'wrong pick returns tag, refuting Touchstone and diagnosis');
check(st.outcome === 'wrong' && st.cleared[0] === false, 'wrong pick does not clear the rung');
let threw = false;
try { eng.advance(st); } catch (_) { threw = true; }
check(threw, 'advance() is refused after a wrong pick');
check(eng.pick(st, rightOf(st)).ignored === true, 'no further picks are accepted in a failed attempt');

// 4. retry reshuffles and resets
eng.retryRung(st);
check(st.attempt === 2 && st.outcome === null && st.picked === null, 'retryRung starts a fresh attempt');

// 5. a clean pass advances
r = eng.pick(st, rightOf(st));
check(r.correct === true && r.confirmation, 'correct pick returns the confirmation');
check(st.cleared[0] === true, 'clean correct pick clears the rung');
eng.advance(st, '2026-01-01T00:00:00Z');
check(st.rungIdx === 1 && st.attempt === 1, 'advance moves to rung 2');

// 6. three clean rungs give mastery
eng.pick(st, rightOf(st)); eng.advance(st, '2026-01-01T00:00:00Z');
eng.pick(st, rightOf(st)); eng.advance(st, '2026-01-02T00:00:00Z');
check(st.finished && st.masteredAt === '2026-01-02T00:00:00Z', 'three cleared rungs master the deck');
const rec = eng.toRecord(st);
check(rec.cleared.every(Boolean) && rec.wrong_picks === 1 && rec.attempts === 4, 'record stores cleared rungs, attempts and wrong picks');

// 7. resume / replay
check(eng.createDeckState(deck, rec).finished === true, 'a saved mastered deck reopens as finished');
const part = eng.createDeckState(deck, { cleared: [true, false, false], attempts: 1, wrong_picks: 0, mastered_at: null });
check(part.rungIdx === 1 && !part.finished, 'a partially cleared deck resumes at the first open rung');
check(eng.createDeckState(deck, rec, { replay: true }).cleared.every((c) => !c), 'replay resets the cleared rungs');

// 8. every question in the bank behaves
let ok = true;
for (const d of bank.decks) {
  const s = eng.createDeckState(d, null);
  for (let k = 0; k < 3; k++) {
    s.rungIdx = k;
    s.outcome = null;
    const opts = eng.optionsFor(s);
    if (opts.length !== 4 || opts.filter((o) => o.correct).length !== 1) ok = false;
    for (const o of opts.filter((x) => !x.correct)) {
      const t = eng.createDeckState(d, null); t.rungIdx = k;
      const res = eng.pick(t, o.id);
      if (res.correct || !res.diagnosis || !res.touchstone) ok = false;
    }
  }
}
check(ok, 'all 54 questions: 4 options, 1 correct, every distractor yields a diagnosis + Touchstone');

console.log(`quiz-engine smoke: ${total - fails}/${total} checks passed`);
process.exit(fails ? 1 : 0);
