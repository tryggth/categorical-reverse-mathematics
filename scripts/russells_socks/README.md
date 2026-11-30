# Russell's Socks Companion Verifiers (`scripts/russells_socks/`)

Standalone Python 3 and `z3-solver` verification suite accompanying the Front-Matter Gateway (`docs/ch00_invitation_russells_socks.tex`, *Invitation: Russell's Socks, Two Ways*) in *Categorical Reverse Mathematics --- Volume I*.

## Included Scripts
- `sieve.py`: Exact finite-model enumeration, Z3 axiom irredundancy proofs, summit equivalence checks, and invariant evaluation across all $4 \times 8$ subtheory pairs of $(T_1, T_2)$.
- `verify_summit.py`: Permutation-group and Z3 verification of classical/syntactic non-bi-interpretability ($\mathcal{C}_{T_1} \not\simeq \mathcal{C}_{T_2}$ via the $D_4$ mod-$4$ orbit obstruction) and Mode~(i) splitting failure on $M_2$.
- `red_team_audit.py`: Independent global invariant audit separating all $31$ proper subtheory pairs across both finite and infinite $\mathbf{Set}$-models.
- `verify_pack_checks.py`: Cross-checks the global invariant profile proofs and compact witnesses against `red_team_audit.py` and `verify_summit.py`.

## Usage
Requires Python 3 with `z3-solver` installed:

```bash
cd scripts/russells_socks
python3 sieve.py
python3 verify_summit.py
python3 red_team_audit.py
python3 verify_pack_checks.py
```

> **Note:** This standalone Python/`z3-solver` finite-model and SMT suite audits the five-axiom toy universe in `docs/ch00_invitation_russells_socks.tex` and is completely independent from the 22,024-line Lean 4 `HomotopyCRM` formalization library (`HomotopyCRM/*.lean`) audited under the 4-Layer Definition Check Gate in Chapter 9.
