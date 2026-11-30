#!/usr/bin/env python3
"""
verify_summit.py — Permutation-group and Z3 verification of (P3):
Classical/Syntactic Non-Bi-Interpretability (C_{T1} !=~ C_{T2}), plus
Mode (i) Splitting Obstruction on the 2-pair summit model M2.
"""

from __future__ import annotations

import itertools
from collections import Counter
from typing import Dict, List, Tuple
import z3


def build_m2() -> Tuple[List[int], Tuple[int, ...], List[int], Tuple[int, ...]]:
    X = [0, 1, 2, 3]
    s = (1, 0, 3, 2)
    Q = [0, 1]
    p = (0, 0, 1, 1)
    return X, s, Q, p


def compute_aut_m2(
    X: List[int], s: Tuple[int, ...], Q: List[int], p: Tuple[int, ...]
) -> List[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Compute all (g_X, g_Q) in Aut(M2) directly from axioms."""
    auts = []
    for gx in itertools.permutations(X):
        if not all(gx[s[x]] == s[gx[x]] for x in X):
            continue
        for gq in itertools.permutations(Q):
            if all(p[gx[x]] == gq[p[x]] for x in X):
                auts.append((gx, gq))
    return auts


def compose_perm(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
    """Return a o b, i.e., x -> a[b[x]]."""
    return tuple(a[b[x]] for x in range(len(a)))


def compute_group_table(
    auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]]
) -> List[List[int]]:
    idx_by_gx = {gx: i for i, (gx, _) in enumerate(auts)}
    k = len(auts)
    table = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            prod_x = compose_perm(auts[i][0], auts[j][0])
            prod_q = compose_perm(auts[i][1], auts[j][1])
            idx = idx_by_gx[prod_x]
            assert auts[idx][1] == prod_q
            table[i][j] = idx
    return table


def find_group_automorphisms(table: List[List[int]]) -> List[Tuple[int, ...]]:
    """Find all alpha in Aut(G) from the Cayley table."""
    k = len(table)
    res: List[Tuple[int, ...]] = []
    for perm in itertools.permutations(range(k)):
        ok = True
        for i in range(k):
            for j in range(k):
                if perm[table[i][j]] != table[perm[i]][perm[j]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            res.append(perm)
    return res


def check_d4_structure(auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]], table: List[List[int]]) -> None:
    k = len(auts)
    assert k == 8, f"Expected |Aut(M2)| = 8, got {k}"
    # Identify identity
    id_idx = next(i for i, (gx, _) in enumerate(auts) if gx == (0, 1, 2, 3))
    # Element orders
    orders: Dict[int, int] = {}
    for i in range(k):
        cur = i
        o = 1
        while cur != id_idx:
            cur = table[cur][i]
            o += 1
        orders[i] = o
    order_counts = Counter(orders.values())
    # D_4 has: 1 of order 1, 5 of order 2, 2 of order 4
    assert order_counts == {1: 1, 2: 5, 4: 2}, f"Unexpected element orders for D_4: {order_counts}"

    # Verify Q action: 1 orbit of size 2, kernel/stabilizer of order 4
    q_orbits = {tuple(sorted({gq[q] for _, gq in auts})) for q in (0, 1)}
    assert q_orbits == {(0, 1)}
    q_stab = [i for i, (_, gq) in enumerate(auts) if gq == (0, 1)]
    assert len(q_stab) == 4
    print(f"[Group] |Aut(M2)| = {k}, order distribution = {dict(sorted(order_counts.items()))} (D_4 verified)")
    print(f"[Group] Action on Q: 1 transitive orbit of size 2, kernel/stabilizer order = {len(q_stab)}")


def verify_exhaustive_orbits(auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]]) -> None:
    print("\n--- Exhaustive G-Orbit Sizes on X^n (n = 0..5) ---")
    for n in range(6):
        tuples = list(itertools.product(range(4), repeat=n))
        visited = set()
        orbit_sizes: List[int] = []
        for t in tuples:
            if t in visited:
                continue
            orb = {tuple(gx[c] for c in t) for gx, _ in auts}
            visited.update(orb)
            orbit_sizes.append(len(orb))
        counts = Counter(orbit_sizes)
        if n == 0:
            assert set(orbit_sizes) == {1}
        else:
            assert all(sz in (4, 8) for sz in orbit_sizes), f"Unexpected orbit size at n={n}: {counts}"
            assert 2 not in orbit_sizes
        print(f"  n={n}: |X^{n}| = {len(tuples):4d}, orbit size distribution = {dict(sorted(counts.items()))}")


def z3_verify_no_equivariant_bijection(
    auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]],
    group_auts: List[Tuple[int, ...]],
) -> None:
    print("\n--- Z3 Outer-Automorphism-Safe Equivariant Bijection Obstruction ---")
    k = len(auts)
    for n in range(4):
        tuples = list(itertools.product(range(4), repeat=n))
        idx_of = {t: idx for idx, t in enumerate(tuples)}
        num_t = len(tuples)

        solver = z3.Solver()
        in_d = [z3.Bool(f"inD_{n}_{i}") for i in range(num_t)]
        f_map = [z3.Int(f"f_{n}_{i}") for i in range(num_t)]
        alpha_idx = z3.Int(f"alpha_{n}")
        solver.add(alpha_idx >= 0, alpha_idx < len(group_auts))

        for i in range(num_t):
            solver.add(f_map[i] >= 0, f_map[i] <= 1)

        # Cardinality of D equals 2 (bijection to Q = {0, 1})
        solver.add(z3.Sum([z3.If(in_d[i], 1, 0) for i in range(num_t)]) == 2)
        # Surjectivity onto {0, 1}: at least one maps to 0 and at least one maps to 1
        solver.add(z3.Or(*[z3.And(in_d[i], f_map[i] == 0) for i in range(num_t)]))
        solver.add(z3.Or(*[z3.And(in_d[i], f_map[i] == 1) for i in range(num_t)]))

        # G-invariance of D and equivariance f(g . x) = alpha(g) . f(x)
        for a_i, alpha in enumerate(group_auts):
            conds = []
            for g_i, (gx, _) in enumerate(auts):
                ag_i = alpha[g_i]
                ag_q = auts[ag_i][1]
                for i, t in enumerate(tuples):
                    gt = tuple(gx[c] for c in t)
                    j = idx_of[gt]
                    # D closed under g
                    conds.append(z3.Implies(in_d[i], in_d[j]))
                    # f(g.t) == ag_q[f(t)]
                    conds.append(
                        z3.Implies(
                            in_d[i],
                            z3.And(
                                z3.Implies(f_map[i] == 0, f_map[j] == ag_q[0]),
                                z3.Implies(f_map[i] == 1, f_map[j] == ag_q[1]),
                            ),
                        )
                    )
            solver.add(z3.Implies(alpha_idx == a_i, z3.And(*conds)))

        res = solver.check()
        assert res == z3.unsat, f"Unexpected equivariant bijection found at n={n}!"
        print(f"  n={n} (|X^{n}|={num_t:2d}): Z3 search over all D<=X^{n}, bijections D->Q, and all {len(group_auts)} alpha in Aut(D4) -> UNSAT")

    # Also test coproduct 1 + 1 (two G-fixed points) -> Q
    solver = z3.Solver()
    alpha_idx = z3.Int("alpha_coprod")
    f0 = z3.Int("f_coprod_0")
    f1 = z3.Int("f_coprod_1")
    solver.add(alpha_idx >= 0, alpha_idx < len(group_auts))
    solver.add(z3.Or(z3.And(f0 == 0, f1 == 1), z3.And(f0 == 1, f1 == 0)))
    for a_i, alpha in enumerate(group_auts):
        conds = []
        for g_i in range(k):
            ag_q = auts[alpha[g_i]][1]
            # Fixed points: g.0 = 0, g.1 = 1, so f(0) == ag_q[f(0)] and f(1) == ag_q[f(1)]
            conds.append(z3.Implies(f0 == 0, ag_q[0] == 0))
            conds.append(z3.Implies(f0 == 1, ag_q[1] == 1))
            conds.append(z3.Implies(f1 == 0, ag_q[0] == 0))
            conds.append(z3.Implies(f1 == 1, ag_q[1] == 1))
        solver.add(z3.Implies(alpha_idx == a_i, z3.And(*conds)))
    res = solver.check()
    assert res == z3.unsat
    print(f"  Coproduct 1+1 -> Q (over all {len(group_auts)} alpha in Aut(D4)) -> UNSAT")


def z3_verify_all_n_stabilizer_bound(auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]]) -> None:
    print("\n--- Z3 Proof of General All-n >= 1 Stabilizer Bound ---")
    solver = z3.Solver()
    x1 = z3.Int("x1")
    solver.add(x1 >= 0, x1 < 4)
    stab_size = z3.Sum([
        z3.If(
            z3.Or(*[z3.And(x1 == v, z3.BoolVal(gx[v] == v)) for v in range(4)]),
            1,
            0,
        )
        for gx, _ in auts
    ])
    # Try to find x1 with |Stab_G(x1)| != 2
    solver.add(stab_size != 2)
    res = solver.check()
    assert res == z3.unsat
    print("  Z3 proved UNSAT for existence of x1 in X with |Stab_G(x1)| != 2.")
    print("  Therefore for ALL n >= 1 and ALL x_bar in X^n: |Stab_G(x_bar)| <= |Stab_G(x_1)| = 2,")
    print("  hence |G . x_bar| = 8 / |Stab_G(x_bar)| in {4, 8} (strictly >= 4, NEVER 2).")


def z3_verify_mode_i_no_section(
    auts: List[Tuple[Tuple[int, ...], Tuple[int, ...]]],
    p: Tuple[int, ...],
) -> None:
    print("\n--- Z3 Proof of Mode (i) Splitting Obstruction (Sect_G(p) = empty) ---")
    solver = z3.Solver()
    sigma = [z3.Int("sigma_0"), z3.Int("sigma_1")]
    for q in (0, 1):
        solver.add(sigma[q] >= 0, sigma[q] < 4)
        # p(sigma(q)) == q
        solver.add(z3.Or(*[z3.And(sigma[q] == x, z3.BoolVal(p[x] == q)) for x in range(4)]))

    # G-equivariance: g_X(sigma(q)) == sigma(g_Q(q))
    for gx, gq in auts:
        for q in (0, 1):
            lhs = z3.Int(f"lhs_{gx}_{q}")
            # Simpler direct implication:
            for x in range(4):
                solver.add(z3.Implies(sigma[q] == x, sigma[gq[q]] == gx[x]))

    res = solver.check()
    assert res == z3.unsat
    print("  Z3 proved UNSAT for G-equivariant section sigma: Q -> X of p -> Sect_G(p) = empty.")


if __name__ == "__main__":
    X, s, Q, p = build_m2()
    auts = compute_aut_m2(X, s, Q, p)
    table = compute_group_table(auts)
    check_d4_structure(auts, table)
    group_auts = find_group_automorphisms(table)
    assert len(group_auts) == 8, f"Expected |Aut(D_4)| = 8, got {len(group_auts)}"
    print(f"[Group] |Aut(Aut(M2))| = |Aut(D_4)| = {len(group_auts)}")

    verify_exhaustive_orbits(auts)
    z3_verify_no_equivariant_bijection(auts, group_auts)
    z3_verify_all_n_stabilizer_bound(auts)
    z3_verify_mode_i_no_section(auts, p)
    print("\nALL VERIFY_SUMMIT CHECKS PASSED.")
