#!/usr/bin/env python3
"""
verify_pack_checks.py — Cross-checks the 5-sieve prose proofs in VERIFIED_PACK.md
against red_team_audit.py, validates compact witnesses (W_2, U_3, C_2, C_3, A_5, B_7),
and verifies Z3 D_4-equivariant retract/injection obstructions for (P3).
"""

from __future__ import annotations

import itertools
import z3

import sieve
import red_team_audit
import verify_summit

FIVE_SIEVES = [
    "has_terminal",
    "subterm_count",
    "end_rigid_count",
    "has_indec_noninv_endo",
    "has_hom_orthog_indecs",
]


def check_5_sieve_separation() -> None:
    t1 = red_team_audit.GLOBAL_PROFILES_T1
    t2 = red_team_audit.GLOBAL_PROFILES_T2
    separated = 0
    for k1, p1 in t1.items():
        for k2, p2 in t2.items():
            diffs = [(inv, p1[inv], p2[inv]) for inv in FIVE_SIEVES if p1[inv] != p2[inv]]
            if k1 == ("inv", "free") and k2 == ("inv_cover", "free", "fiber_le_2"):
                assert not diffs, f"Summit mismatch on 5 sieves: {diffs}"
            else:
                assert diffs, f"Collision on 5 sieves for ({k1}, {k2})!"
                separated += 1
    assert separated == 31
    print(f"[5-Sieve Matrix] Confirmed 31 / 31 proper cells separated using ONLY {FIVE_SIEVES}.")


def check_compact_witnesses() -> None:
    # W_2 for T2 {'inv_cover', 'fiber_le_2'} has_indec_noninv_endo = True
    w2 = sieve.ModelS2(2, 1, (0, 0), (0, 0))
    assert sieve.check_s2_axiom(w2, "inv_cover") and sieve.check_s2_axiom(w2, "fiber_le_2")
    assert red_team_audit.is_connected_s2(w2)
    hc_w2, ic_w2 = sieve.hom_iso_count_s2(w2, w2)
    assert (hc_w2, ic_w2) == (2, 1), f"Expected (2, 1) for W_2, got {(hc_w2, ic_w2)}"

    # U_3 for T1 {'free'} has_indec_noninv_endo = True
    u3 = sieve.ModelS1(3, (1, 0, 1))
    assert sieve.check_s1_axiom(u3, "free")
    assert red_team_audit.is_connected_s1(u3)
    hc_u3, ic_u3 = sieve.hom_iso_count_s1(u3, u3)
    assert hc_u3 > ic_u3

    # (C_2, C_3) for T1 () and T1 ('free',) has_hom_orthog_indecs = True
    c2 = sieve.ModelS1(2, (1, 0))
    c3 = sieve.ModelS1(3, (1, 2, 0))
    assert red_team_audit.is_connected_s1(c2) and red_team_audit.is_connected_s1(c3)
    assert sieve.hom_iso_count_s1(c2, c3)[0] == 0 and sieve.hom_iso_count_s1(c3, c2)[0] == 0

    # (A_5, B_7) for T2 ('inv_cover',) and ('inv_cover', 'free')
    a5 = sieve.ModelS2(5, 1, (0, 0, 0, 0, 0), (1, 0, 3, 4, 2))
    b7 = sieve.ModelS2(7, 1, (0, 0, 0, 0, 0, 0, 0), (1, 0, 3, 4, 5, 6, 2))
    assert sieve.check_s2_axiom(a5, "inv_cover") and sieve.check_s2_axiom(a5, "free")
    assert sieve.check_s2_axiom(b7, "inv_cover") and sieve.check_s2_axiom(b7, "free")
    assert red_team_audit.is_connected_s2(a5) and red_team_audit.is_connected_s2(b7)
    assert sieve.hom_iso_count_s2(a5, b7)[0] == 0 and sieve.hom_iso_count_s2(b7, a5)[0] == 0

    # Nonempty M_{3,2} witness for inhabited (empty, empty) separation
    m32 = sieve.ModelS2(3, 2, (0, 0, 1), (1, 2, 0))
    assert m32.n > 0 and m32.m > 0
    assert sieve.hom_iso_count_s2(m32, m32) == (1, 1)

    print("[Witnesses] W_2, U_3, (C_2, C_3), (A_5, B_7), and M_{3,2} all verified.")


def z3_check_no_equivariant_injection_q_into_xn() -> None:
    """Verify via Z3 that for n = 0..3, no alpha in Aut(D_4) admits an equivariant injection Q -> X^n."""
    X, s, Q, p = verify_summit.build_m2()
    auts = verify_summit.compute_aut_m2(X, s, Q, p)
    table = verify_summit.compute_group_table(auts)
    group_auts = verify_summit.find_group_automorphisms(table)

    for n in range(4):
        tuples = list(itertools.product(range(4), repeat=n))
        idx_of = {t: i for i, t in enumerate(tuples)}
        solver = z3.Solver()
        img0 = z3.Int(f"img0_{n}")
        img1 = z3.Int(f"img1_{n}")
        alpha_idx = z3.Int(f"alpha_{n}")
        solver.add(img0 >= 0, img0 < len(tuples))
        solver.add(img1 >= 0, img1 < len(tuples))
        solver.add(img0 != img1)
        solver.add(alpha_idx >= 0, alpha_idx < len(group_auts))

        for a_i, alpha in enumerate(group_auts):
            conds = []
            for g_i, (gx, _) in enumerate(auts):
                ag_q = auts[alpha[g_i]][1]
                # Action map on X^n indices
                for t_idx, t in enumerate(tuples):
                    gt_idx = idx_of[tuple(gx[c] for c in t)]
                    target0 = img0 if ag_q[0] == 0 else img1
                    target1 = img0 if ag_q[1] == 0 else img1
                    conds.append(z3.Implies(img0 == t_idx, target0 == gt_idx))
                    conds.append(z3.Implies(img1 == t_idx, target1 == gt_idx))
            solver.add(z3.Implies(alpha_idx == a_i, z3.And(*conds)))

        assert solver.check() == z3.unsat
        print(f"[Z3 Retract Obstruction] n={n}: no alpha-equivariant injection Q -> X^{n} (UNSAT).")


if __name__ == "__main__":
    check_5_sieve_separation()
    check_compact_witnesses()
    z3_check_no_equivariant_injection_q_into_xn()
    print("ALL VERIFY_PACK CHECKS PASSED.")
