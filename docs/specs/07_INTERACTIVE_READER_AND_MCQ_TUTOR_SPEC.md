# Spec 07 — Interactive Web Reader & Countermodel MCQ Tutor (`v2.3` Baseline)

**Target Repository:** `categorical-reverse-mathematics` (static web companion deployed alongside [`home_page/index.html`](../../home_page/index.html) and `blueprint/` on GitHub Pages)  
**Pinned Monograph Baseline:** Release **`v2.3`** (`docs/categorical_reverse_mathematics.tex`, `docs/ch00_invitation_russells_socks.tex`, `docs/ch07_sets_residuum.tex`; **`264`** cataloged technical claims across Parts I–III + `13` tables; **`152`** Blueprint Lean 4 declarations across `2` strict `\leanok` + `24` `\leanwitness` nodes; **`117`** references; **`61`** concept DAG nodes, **`147`** edges, **`189`** monograph concepts).

---

## 1. Purpose & Pedagogical Design
Reading *Categorical Reverse Mathematics — Volume I* benefits from live inspection of two complementary layers: (i) theorem provenance under the Two-Tier Blueprint Standard (`\leanok`, `\leanwitness`, `Proved in prose`, `External theorem`, `Open`) and (ii) hands-on experimentation with **Touchstone countermodels** (`T_1`/`T_2` socks, $\mathbf{Nom}$ / $\mathbf{Set}^{\mathbb{Z}/2\mathbb{Z}}$, $\mathbf{Set}^{\mathcal{M}_1}$, $R_2$ / `DualInt`, $\mathcal{Q}$, $F_n$, $\mathcal{Q}_{E_0}$). Spec 07 defines a zero-backend static web application pairing a **split-pane annotated Reader** with a **Countermodel MCQ Tutor** anchored in [`docs/concept_graph.json`](../concept_graph.json) and [`docs/technical_claims_foundations.md`](../technical_claims_foundations.md).

---

## 2. Static Web Architecture & Deterministic Data Manifest
1. **Zero-Backend Deployment:** Pure static HTML/ES-module bundle (`KaTeX` for math typesetting, vanilla state + `localStorage`), served cleanly from `docs/reader/` (or `home_page/reader/`) with zero server runtime, zero API keys, and zero mutations to LaTeX/Lean sources.
2. **Deterministic Build Pipeline (Read-Only From Single Sources of Truth):** A build script ingests:
   - [`docs/technical_claims_foundations.md`](../technical_claims_foundations.md) $\to$ exact `264`-entry grounding badges, Lean declaration names, literature citations, and coordinates (`ch00:`, `L`, `ch07:`);
   - [`docs/concept_graph.json`](../concept_graph.json) & [`docs/concept_curriculum.md`](../concept_curriculum.md) $\to$ `61`-node prerequisite DAG, `P01–P55`, and `C001–C189` reading paths;
   - [`blueprint/lean_decls`](../../blueprint/lean_decls) + [`references.bib`](../../references.bib) $\to$ direct links into `doc-gen4` Lean API pages and `117` bibliography records;
   - [`scripts/russells_socks/`](../../scripts/russells_socks/) $\to$ precomputed JSON witness tables for all $4 \times 8$ subtheory profiles and $D_4$ mod-$4$ orbits.
3. **Output Artifacts:** Emits `manifest.json`, chapter section chunks `sections/*.json`, and validated tutor banks `quizzes/*.json`.

---

## 3. Split-Pane Interactive Reader UX
- **Left / Main Reading Pane:** Clean sectional typography matching the `CRMBlue` (`#1B365D`) visual palette of `home_page/index.html`, displaying section prose, boxed definitions/theorems, inline KaTeX formulas, and interactive figures.
- **Inline Grounding Badges & Popovers:** Every theorem/proposition/claim carries a color-coded badge (`LeanOK`, `LeanWitness`, `MonographProof`, `External`, `Open`) synced to the `264`-entry catalog. Clicking a `\ref` or `\cite` opens an inline preview drawer without losing scroll position.
- **Right Inspector / Touchstone Drawer:** Dynamically lists the active section's prerequisite DAG nodes (`concept_graph.json`), exact Lean 4 module/declaration links (`HomotopyCRM/*.lean`), and interactive countermodel explorers.

---

## 4. Countermodel MCQ Tutor Engine
Each section concludes (or toggles inline) with diagnostic multiple-choice items engineered specifically to probe *non-vacuity* and *obstruction polarity*:

```json
{
  "id": "mcq-ch00-fac2-vs-ifac2",
  "concept_nodes": ["CORE_AXIS_1", "WITNESS_1_T_ODD"],
  "claim_refs": ["prose:ch0-russells-socks-morita-gateway", "thm:permutation-topos"],
  "prompt_tex": "Which pair holds for the single-pair subtopos $\\mathbf{B}(\\mathbb{Z}/2\\mathbb{Z}) \\simeq \\mathbf{Set}^{\\mathbb{Z}/2\\mathbb{Z}}$ vs. $\\mathbf{Nom}$?",
  "choices": [
    {"key": "A", "text_tex": "...", "correct": true, "rationale_tex": "..."},
    {"key": "B", "text_tex": "...", "correct": false, "countermodel": "Nom: A^{\\#(2)} ->> [A]^2", "misconception": "Conflates discrete G-sets with non-discrete Fraisse permutation topoi"}
  ]
}
```

- **Countermodel-First Feedback:** Selecting a distractor surfaces the exact **Touchstone countermodel** falsifying it (e.g., $\mathbf{Set}^{\mathcal{M}_1}$ separating $\mathrm{Proj}_{\mathrm{sub}}$ from $\mathrm{Localic}$, or $U_3^Q$ violating `fiber_le_2`).
- **Prerequisite Mastery State:** Stores per-node mastery scores in `localStorage` and highlights unmastered upstream prerequisites from `concept_graph.json`.

---

## 5. Phase-1 Vertical Slice (*Russell's Socks* Gateway + Chapter 1)
Phase 1 ships two complete, self-contained modules before scaling across Chapters 2–9:
1. **Slice 1A — Front-Matter *Invitation: Russell's Socks, Two Ways* (`ch00_invitation_russells_socks.tex`):**
   - *Interactive $4 \times 8$ Subtheory Matrix Explorer:* Click any cell $(S_1, S_2) \neq (A_1, A_2)$ to inspect its separating global invariant (`has_term`, `subterm`, `end_rigid`, `indec_noninv`, `hom_orthog`) and explicit finite witness ($M_0, C_3, E_Q, U_3^Q, W_2, U_4, O_{2r+1, r+1}, R_\ell, H_5, H_7$).
   - *$D_4$ Mod-$4$ Orbit Simulator:* Pick any arity $n \in \{0, 1, 2, 3\}$ and watch $D_4 = \mathrm{Aut}(N_2)$ partition $X^n$ into orbits of size $1$ ($n=0$) or $\{4, 8\}$ ($n \ge 1$), visually ruling out $|M_2(D)| = 2$.
   - *Diagnostic Bank (8–10 MCQs):* Retract traps, irredundancy witnesses, empty vs. inhabited sorts, quotient phantoms, and external $\mathrm{FAC}_2$ vs. internal $\mathrm{IFAC}_2$ polarity.
2. **Slice 1B — Chapter 1 (§§1.1–1.6):**
   - *4-Topos Choice Pareto Sandbox:* Interactive truth table across $\{\mathbf{Set}, \mathbf{Set}^{\mathbb{Z}/2\mathbb{Z}}, \mathbf{Set}^{\mathcal{M}_1}, \mathbf{Set}^{V^{\mathrm{op}}}\}$ demonstrating `Pareto Schism` $\{\mathrm{Proj}_{\mathrm{sub}}, \mathrm{Localic}\}$ (`Prop. 1.3.2`).
   - *$\mathbf{FinSet}$ Profinite Lasso Widget:* Visualize finite dynamical lassos $L_{p,q}$ and $-1 \in \widehat{\mathbb{Z}} \setminus \mathrm{range}(\mathbb{N})$.
   - *Diagnostic Bank (10–12 MCQs):* Doctrinal comparison triples, internal vs. external choice polarities, `Coshep` vs. `Proj_1`, and pure Axiom-of-Infinity residua.

---

## 6. Verification & Non-Mutation Guardrails
- **Source Immutability:** Spec 07 tooling is strictly read-only on `docs/*.tex`, `docs/technical_claims_foundations.md`, `docs/concept_graph.json`, `blueprint/lean_decls`, and `HomotopyCRM/*.lean`.
- **CI Consistency Checks:** A lightweight validator enforces (a) 100% of `claim_refs` exist in `technical_claims_foundations.md` (`264` rows), (b) 100% of `concept_nodes` exist in `concept_graph.json` (`61` nodes), (c) balanced KaTeX delimiters, and (d) zero regression on `verify_technical_claims.py --check`, `verify_curriculum.py`, and `verify_monograph.py --tex-only`.
