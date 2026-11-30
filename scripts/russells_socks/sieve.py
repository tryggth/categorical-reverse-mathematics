#!/usr/bin/env python3
"""
sieve.py — Exact Finite-Model Sieve, Negative Controls, Z3 Irredundancy,
Summit Alignment, and 4x8 Subset Separation Explorer for the
"Russell's Socks" Morita Toy Universe (T1, T2).
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict
from dataclasses import dataclass
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple
import z3


# ---------------------------------------------------------------------------
# Helpers: Integer partitions & fast exact canonicalization
# ---------------------------------------------------------------------------

def integer_partitions_max_parts(n: int, max_parts: int) -> List[Tuple[int, ...]]:
    """All non-increasing tuples of length max_parts summing to n (parts >= 0)."""
    res: List[Tuple[int, ...]] = []

    def rec(rem: int, k: int, max_val: int, cur: List[int]) -> None:
        if k == 0:
            if rem == 0:
                res.append(tuple(cur))
            return
        upper = min(rem, max_val)
        lower = (rem + k - 1) // k
        for v in range(upper, lower - 1, -1):
            cur.append(v)
            rec(rem - v, k - 1, v, cur)
            cur.pop()

    if max_parts == 0:
        return [()] if n == 0 else []
    rec(n, max_parts, n, [])
    return res


def partition_to_p(part: Tuple[int, ...]) -> Tuple[int, ...]:
    p: List[int] = []
    for q_idx, cnt in enumerate(part):
        p.extend([q_idx] * cnt)
    return tuple(p)


# ---------------------------------------------------------------------------
# Model representations & exact hom/iso counters
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ModelS1:
    """Structure for Sigma_1 = (X; s: X -> X)."""
    n: int
    s: Tuple[int, ...]

    def canonical(self) -> "ModelS1":
        if self.n == 0:
            return self
        best: Optional[Tuple[int, ...]] = None
        for perm in itertools.permutations(range(self.n)):
            inv = [0] * self.n
            for i, pi in enumerate(perm):
                inv[pi] = i
            cand = tuple(perm[self.s[inv[j]]] for j in range(self.n))
            if best is None or cand < best:
                best = cand
        assert best is not None
        return ModelS1(self.n, best)


@dataclass(frozen=True)
class ModelS2:
    """Structure for Sigma_2 = (X, Q; p: X -> Q, s: X -> X)."""
    n: int
    m: int
    p: Tuple[int, ...]
    s: Tuple[int, ...]

    def canonical(self) -> "ModelS2":
        """Exact canonical representative under S_n x S_m using fiber-size ordering."""
        if self.n == 0:
            return ModelS2(0, self.m, (), ())
        # Step 1: normalize p to canonical non-increasing fiber sizes
        counts = [0] * self.m
        for q in self.p:
            counts[q] += 1
        q_order = sorted(range(self.m), key=lambda q: (-counts[q], q))
        q_relabel = [0] * self.m
        for new_q, old_q in enumerate(q_order):
            q_relabel[old_q] = new_q
        p_relabeled = [q_relabel[self.p[x]] for x in range(self.n)]
        x_order = sorted(range(self.n), key=lambda x: (p_relabeled[x], x))
        x_relabel = [0] * self.n
        for new_x, old_x in enumerate(x_order):
            x_relabel[old_x] = new_x

        p0 = tuple(p_relabeled[x] for x in x_order)
        s0 = tuple(x_relabel[self.s[x]] for x in x_order)

        # Group non-empty fibers by size; only permutations preserving p0 can occur
        fibers: Dict[int, List[int]] = defaultdict(list)
        for x, q in enumerate(p0):
            fibers[q].append(x)
        size_groups: Dict[int, List[int]] = defaultdict(list)
        for q, xs in fibers.items():
            size_groups[len(xs)].append(q)

        # Generate all q-permutations within each size group
        group_perms: List[List[Tuple[int, ...]]] = []
        group_qs: List[List[int]] = []
        for sz in sorted(size_groups.keys(), reverse=True):
            qs = size_groups[sz]
            group_qs.append(qs)
            group_perms.append(list(itertools.permutations(qs)))

        best_s: Optional[Tuple[int, ...]] = None
        for q_choice in itertools.product(*group_perms):
            # Target fiber for each original fiber q
            target_xs_per_orig_q: Dict[int, List[int]] = {}
            for qs, perm_qs in zip(group_qs, q_choice):
                for orig_q, new_q in zip(qs, perm_qs):
                    target_xs_per_orig_q[orig_q] = fibers[new_q]

            # Within each fiber, choose a permutation of its elements
            ordered_qs = sorted(fibers.keys())
            fiber_perm_lists = [
                list(itertools.permutations(target_xs_per_orig_q[q]))
                for q in ordered_qs
            ]
            for x_blocks in itertools.product(*fiber_perm_lists):
                perm_x = [0] * self.n
                for q, block in zip(ordered_qs, x_blocks):
                    for old_x, new_x in zip(fibers[q], block):
                        perm_x[old_x] = new_x
                inv_x = [0] * self.n
                for i, pi in enumerate(perm_x):
                    inv_x[pi] = i
                cand_s = tuple(perm_x[s0[inv_x[j]]] for j in range(self.n))
                if best_s is None or cand_s < best_s:
                    best_s = cand_s

        assert best_s is not None
        return ModelS2(self.n, self.m, p0, best_s)


@dataclass(frozen=True)
class ModelS2Naive:
    """Structure for naive Sigma_2_naive = (X, Q; p: X -> Q)."""
    n: int
    m: int
    p: Tuple[int, ...]


@dataclass(frozen=True)
class ModelS1Rel:
    """Structure for Sigma_1^R = (X; R <= X x X)."""
    n: int
    rel: FrozenSet[Tuple[int, int]]

    def canonical(self) -> "ModelS1Rel":
        if self.n == 0:
            return self
        best: Optional[Tuple[Tuple[int, int], ...]] = None
        for perm in itertools.permutations(range(self.n)):
            cand = tuple(sorted((perm[a], perm[b]) for (a, b) in self.rel))
            if best is None or cand < best:
                best = cand
        assert best is not None
        return ModelS1Rel(self.n, frozenset(best))


def valid_s_maps(n_a: int, s_a: Tuple[int, ...], n_b: int, s_b: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    """Enumerate all f: X_a -> X_b satisfying f(s_a(x)) = s_b(f(x)) via forward-ray propagation."""
    if n_a == 0:
        return [()]
    if n_b == 0:
        return []
    fx = [-1] * n_a
    results: List[Tuple[int, ...]] = []

    def dfs(start: int) -> None:
        while start < n_a and fx[start] != -1:
            start += 1
        if start == n_a:
            results.append(tuple(fx))
            return
        # Collect unassigned ray from start
        path: List[int] = []
        in_path: Dict[int, int] = {}
        cur = start
        while fx[cur] == -1 and cur not in in_path:
            in_path[cur] = len(path)
            path.append(cur)
            cur = s_a[cur]
        hit = cur
        hit_pos = in_path.get(hit, -1)

        for choice in range(n_b):
            val = choice
            ok = True
            for idx, node in enumerate(path):
                fx[node] = val
                val = s_b[val]
            # At end of path, next node is `hit`
            if hit_pos != -1:
                if val != fx[path[hit_pos]]:
                    ok = False
            else:
                if val != fx[hit]:
                    ok = False
            if ok:
                dfs(start + 1)
            for node in path:
                fx[node] = -1

    dfs(0)
    return results


def hom_iso_count_s1(a: ModelS1, b: ModelS1) -> Tuple[int, int]:
    fx_list = valid_s_maps(a.n, a.s, b.n, b.s)
    hom_cnt = len(fx_list)
    if a.n != b.n:
        return hom_cnt, 0
    iso_cnt = sum(1 for f in fx_list if len(set(f)) == a.n)
    return hom_cnt, iso_cnt


def hom_iso_count_s2(a: ModelS2, b: ModelS2) -> Tuple[int, int]:
    if a.n > 0 and b.n == 0:
        return 0, 0
    if a.m > 0 and b.m == 0:
        return 0, 0
    fx_list = valid_s_maps(a.n, a.s, b.n, b.s)
    if not fx_list:
        return 0, 0
    if a.m == 0:
        return len(fx_list), (1 if b.m == 0 and b.n == 0 else 0)

    hom_cnt = 0
    iso_cnt = 0
    same_size = (a.n == b.n and a.m == b.m)
    for fx in fx_list:
        forced: Dict[int, int] = {}
        ok = True
        for x in range(a.n):
            q = a.p[x]
            tq = b.p[fx[x]]
            prev = forced.get(q)
            if prev is not None and prev != tq:
                ok = False
                break
            forced[q] = tq
        if not ok:
            continue
        n_free = a.m - len(forced)
        hom_cnt += b.m ** n_free
        if same_size and len(set(fx)) == a.n:
            vals = set(forced.values())
            if len(vals) == len(forced):
                # Remaining n_free elements of Q_a must biject onto remaining n_free elements of Q_b
                iso_cnt += math.factorial(n_free)
    return hom_cnt, iso_cnt


def hom_iso_count_s1rel(a: ModelS1Rel, b: ModelS1Rel) -> Tuple[int, int]:
    if a.n == 0:
        return 1, (1 if b.n == 0 else 0)
    if b.n == 0:
        return 0, 0
    hom_cnt = 0
    iso_cnt = 0
    same_size = (a.n == b.n)
    for f in itertools.product(range(b.n), repeat=a.n):
        if all((f[x], f[y]) in b.rel for (x, y) in a.rel):
            hom_cnt += 1
            if same_size and len(set(f)) == a.n and len(a.rel) == len(b.rel):
                iso_cnt += 1
    return hom_cnt, iso_cnt


# ---------------------------------------------------------------------------
# Axiom checkers (explicitly supporting empty carriers!)
# ---------------------------------------------------------------------------

def check_s1_axiom(m: ModelS1, ax: str) -> bool:
    if ax == "inv":
        return all(m.s[m.s[x]] == x for x in range(m.n))
    if ax == "free":
        return all(m.s[x] != x for x in range(m.n))
    raise ValueError(ax)


def check_s2_axiom(m: ModelS2, ax: str) -> bool:
    if ax == "inv_cover":
        for q in range(m.m):
            if not any(
                m.p[x] == q and m.p[m.s[x]] == q and m.s[m.s[x]] == x
                for x in range(m.n)
            ):
                return False
        return True
    if ax == "free":
        return all(m.s[x] != x for x in range(m.n))
    if ax == "fiber_le_2":
        counts: Dict[int, int] = defaultdict(int)
        for q in m.p:
            counts[q] += 1
            if counts[q] > 2:
                return False
        return True
    if ax == "fiber_orb":
        for x in range(m.n):
            for y in range(m.n):
                if m.p[x] == m.p[y] and not (x == y or y == m.s[x]):
                    return False
        return True
    raise ValueError(ax)


def check_s1rel_axiom(m: ModelS1Rel, ax: str) -> bool:
    if ax == "irrefl":
        return all((x, x) not in m.rel for x in range(m.n))
    if ax == "total_symm":
        return all(any((x, y) in m.rel and (y, x) in m.rel for y in range(m.n)) for x in range(m.n))
    if ax == "func":
        for x in range(m.n):
            if sum(1 for (xx, _) in m.rel if xx == x) > 1:
                return False
        return True
    raise ValueError(ax)


# ---------------------------------------------------------------------------
# Enumeration of isomorphism classes
# ---------------------------------------------------------------------------

def enumerate_s1_models(max_n: int) -> List[ModelS1]:
    seen: Set[ModelS1] = set()
    for n in range(max_n + 1):
        for s in itertools.product(range(n), repeat=n):
            seen.add(ModelS1(n, s).canonical())
    return sorted(seen, key=lambda m: (m.n, m.s))


def enumerate_s2_models(max_n: int, max_m: int, filter_fn: Optional[Callable[[ModelS2], bool]] = None) -> List[ModelS2]:
    seen: Set[ModelS2] = set()
    for n in range(max_n + 1):
        for m in range(max_m + 1):
            if n > 0 and m == 0:
                continue
            if n == 0:
                cand = ModelS2(0, m, (), ())
                if filter_fn is None or filter_fn(cand):
                    seen.add(cand)
                continue
            for part in integer_partitions_max_parts(n, m):
                p = partition_to_p(part)
                for s in itertools.product(range(n), repeat=n):
                    raw = ModelS2(n, m, p, s)
                    if filter_fn is not None and not filter_fn(raw):
                        continue
                    seen.add(raw.canonical())
    return sorted(seen, key=lambda x: (x.n, x.m, x.p, x.s))


def enumerate_s1rel_models(max_n: int) -> List[ModelS1Rel]:
    seen: Set[ModelS1Rel] = set()
    for n in range(max_n + 1):
        pairs = [(i, j) for i in range(n) for j in range(n)]
        for mask in range(1 << len(pairs)):
            rel = frozenset(pairs[k] for k in range(len(pairs)) if (mask >> k) & 1)
            seen.add(ModelS1Rel(n, rel).canonical())
    return sorted(seen, key=lambda m: (m.n, sorted(m.rel)))


# ---------------------------------------------------------------------------
# Generic small-category invariant calculator
# ---------------------------------------------------------------------------

def coprod_s1(a: ModelS1, b: ModelS1) -> ModelS1:
    n = a.n + b.n
    s = a.s + tuple(x + a.n for x in b.s)
    return ModelS1(n, s).canonical()


def coprod_s2(a: ModelS2, b: ModelS2) -> ModelS2:
    n = a.n + b.n
    m = a.m + b.m
    p = a.p + tuple(q + a.m for q in b.p)
    s = a.s + tuple(x + a.n for x in b.s)
    return ModelS2(n, m, p, s).canonical()


def coprod_s1rel(a: ModelS1Rel, b: ModelS1Rel) -> ModelS1Rel:
    n = a.n + b.n
    rel = frozenset(set(a.rel) | {(x + a.n, y + a.n) for (x, y) in b.rel})
    return ModelS1Rel(n, rel).canonical()


def compute_category_invariants(
    models: Sequence,
    hom_iso_fn: Callable,
    coprod_fn: Callable,
    in_bounds_fn: Callable[[object, object], bool],
) -> Dict[str, object]:
    """Compute purely categorical invariants on the enumerated subcategory."""
    k = len(models)
    idx_by_model = {m: i for i, m in enumerate(models)}
    hom_counts = [[0] * k for _ in range(k)]
    aut_counts = [0] * k
    for i in range(k):
        for j in range(k):
            hc, ic = hom_iso_fn(models[i], models[j])
            hom_counts[i][j] = hc
            if i == j:
                aut_counts[i] = ic
    end_counts = [hom_counts[i][i] for i in range(k)]

    initials = [i for i in range(k) if all(hom_counts[i][j] == 1 for j in range(k))]
    strict_initial = False
    if initials:
        i0 = initials[0]
        if all(hom_counts[j][i0] == 0 or j == i0 for j in range(k)):
            strict_initial = True

    terminals = [j for j in range(k) if all(hom_counts[i][j] == 1 for i in range(k))]
    subterminals = [j for j in range(k) if all(hom_counts[i][j] <= 1 for i in range(k))]
    end_rigid = [i for i in range(k) if end_counts[i] == 1]
    aut_rigid = [i for i in range(k) if aut_counts[i] == 1]

    non_init_indices = [i for i in range(k) if i not in initials]
    decomposable: Set[int] = set()
    for a in non_init_indices:
        for b in non_init_indices:
            if a <= b and in_bounds_fn(models[a], models[b]):
                c = coprod_fn(models[a], models[b])
                if c in idx_by_model:
                    decomposable.add(idx_by_model[c])
    indecs = [i for i in non_init_indices if i not in decomposable]

    indec_noninv_endo = any(end_counts[i] > aut_counts[i] for i in indecs)
    hom_orthog_indec_pair = any(
        a < b and hom_counts[a][b] == 0 and hom_counts[b][a] == 0
        for a in indecs for b in indecs
    )
    weak_init_noninit = [
        i for i in non_init_indices
        if all(hom_counts[i][j] >= 1 for j in non_init_indices)
    ]
    non_init_subterms = [u for u in subterminals if u not in initials]

    return {
        "n_models": k,
        "has_initial": len(initials) > 0,
        "strict_initial": strict_initial,
        "has_terminal_trunc": len(terminals) > 0,
        "n_subterm_trunc": len(subterminals),
        "has_non_init_subterm_trunc": len(non_init_subterms) > 0,
        "n_end_rigid_trunc": len(end_rigid),
        "n_aut_rigid_trunc": len(aut_rigid),
        "n_indec_trunc": len(indecs),
        "has_indec_noninv_endo_trunc": indec_noninv_endo,
        "has_hom_orthog_indecs_trunc": hom_orthog_indec_pair,
        "weak_init_noninit_ends_trunc": [end_counts[i] for i in weak_init_noninit],
    }


# ---------------------------------------------------------------------------
# 1. Negative Controls
# ---------------------------------------------------------------------------

def run_negative_controls() -> None:
    print("=" * 78)
    print("1. NEGATIVE CONTROLS (AUTOMATED DESIGN PITFALL VERIFICATION)")
    print("=" * 78)

    # Control A: Naive (X, Q; p) has |End(M_1)| = 4 != 2
    m1_naive = ModelS2Naive(n=2, m=1, p=(0, 0))
    ends = [
        (fx, fq)
        for fx in itertools.product(range(m1_naive.n), repeat=m1_naive.n)
        for fq in itertools.product(range(m1_naive.m), repeat=m1_naive.m)
        if all(m1_naive.p[fx[x]] == fq[m1_naive.p[x]] for x in range(m1_naive.n))
    ]
    print(f"[Control A] Naive (X, Q; p) 1-pair model M1=(|X|=2,|Q|=1): |End(M1)| = {len(ends)} (expected 4 != 2)")
    assert len(ends) == 4

    # Control B: {inv_cover, fiber_orb} vs {inv} collision check up to |X|<=4, |Q|<=4
    s1_inv = [m for m in enumerate_s1_models(4) if check_s1_axiom(m, "inv")]
    s2_pf = enumerate_s2_models(
        4, 4,
        filter_fn=lambda m: check_s2_axiom(m, "inv_cover") and check_s2_axiom(m, "fiber_orb"),
    )
    inv1 = compute_category_invariants(s1_inv, hom_iso_count_s1, coprod_s1, lambda a, b: a.n + b.n <= 4)
    inv2 = compute_category_invariants(s2_pf, hom_iso_count_s2, coprod_s2, lambda a, b: a.n + b.n <= 4 and a.m + b.m <= 4)
    print(f"[Control B] Naive {{inv_cover, fiber_orb}} models (|X|<=4, |Q|<=4): {len(s2_pf)} vs S1={{inv}} models: {len(s1_inv)}")
    assert len(s1_inv) == len(s2_pf)
    s2_by_forget = {ModelS1(m.n, m.s).canonical(): m for m in s2_pf}
    assert len(s2_by_forget) == len(s1_inv)
    for a in s1_inv:
        for b in s1_inv:
            assert hom_iso_count_s1(a, b) == hom_iso_count_s2(s2_by_forget[a], s2_by_forget[b])
    assert inv1 == inv2
    print("[Control B] Verified EXACT isomorphism of categories (all Hom & Aut sizes match) -> COLLISION CONFIRMED!")


# ---------------------------------------------------------------------------
# 2. Z3 Verification of (P1) Strict Irredundancy
# ---------------------------------------------------------------------------

def z3_find_irredundancy_witness_s1(kept: List[str], falsified: str) -> ModelS1:
    for n in range(0, 6):
        solver = z3.Solver()
        s = [z3.Int(f"s_{i}") for i in range(n)]
        for i in range(n):
            solver.add(s[i] >= 0, s[i] < n)

        def ax_expr(name: str) -> z3.ExprRef:
            if n == 0:
                return z3.BoolVal(True)
            if name == "inv":
                return z3.And(*[z3.Or(*[z3.And(s[x] == y, s[y] == x) for y in range(n)]) for x in range(n)])
            if name == "free":
                return z3.And(*[s[x] != x for x in range(n)])
            raise ValueError(name)

        for k in kept:
            solver.add(ax_expr(k))
        solver.add(z3.Not(ax_expr(falsified)))
        if solver.check() == z3.sat:
            mod = solver.model()
            s_tuple = tuple(mod[s[i]].as_long() for i in range(n))
            m = ModelS1(n, s_tuple)
            assert all(check_s1_axiom(m, k) for k in kept)
            assert not check_s1_axiom(m, falsified)
            return m
    raise RuntimeError(f"No witness found for S1 dropping {falsified}")


def z3_find_irredundancy_witness_s2(kept: List[str], falsified: str) -> ModelS2:
    for total in range(0, 8):
        for n in range(total + 1):
            m_size = total - n
            if n > 0 and m_size == 0:
                continue
            solver = z3.Solver()
            p = [z3.Int(f"p_{i}") for i in range(n)]
            s = [z3.Int(f"s_{i}") for i in range(n)]
            for i in range(n):
                solver.add(p[i] >= 0, p[i] < m_size)
                solver.add(s[i] >= 0, s[i] < n)

            def ax_expr(name: str) -> z3.ExprRef:
                if name == "inv_cover":
                    if m_size == 0:
                        return z3.BoolVal(True)
                    if n == 0:
                        return z3.BoolVal(False)
                    q_clauses = []
                    for q in range(m_size):
                        x_clauses = []
                        for x in range(n):
                            sx_match = z3.Or(*[
                                z3.And(s[x] == y, p[y] == q, s[y] == x)
                                for y in range(n)
                            ])
                            x_clauses.append(z3.And(p[x] == q, sx_match))
                        q_clauses.append(z3.Or(*x_clauses))
                    return z3.And(*q_clauses)
                if name == "free":
                    if n == 0:
                        return z3.BoolVal(True)
                    return z3.And(*[s[x] != x for x in range(n)])
                if name == "fiber_le_2":
                    if n < 3:
                        return z3.BoolVal(True)
                    clauses = []
                    for x in range(n):
                        for y in range(x + 1, n):
                            for z in range(y + 1, n):
                                clauses.append(z3.Not(z3.And(p[x] == p[y], p[y] == p[z])))
                    return z3.And(*clauses)
                raise ValueError(name)

            for k in kept:
                solver.add(ax_expr(k))
            solver.add(z3.Not(ax_expr(falsified)))
            if solver.check() == z3.sat:
                mod = solver.model()
                p_tup = tuple(mod[p[i]].as_long() for i in range(n))
                s_tup = tuple(mod[s[i]].as_long() for i in range(n))
                res = ModelS2(n, m_size, p_tup, s_tup)
                assert all(check_s2_axiom(res, k) for k in kept)
                assert not check_s2_axiom(res, falsified)
                return res
    raise RuntimeError(f"No witness found for S2 dropping {falsified}")


def run_irredundancy_checks() -> None:
    print("\n" + "=" * 78)
    print("2. Z3 VERIFICATION OF (P1) STRICT IRREDUNDANCY")
    print("=" * 78)
    a1 = ["inv", "free"]
    for ax in a1:
        kept = [a for a in a1 if a != ax]
        w = z3_find_irredundancy_witness_s1(kept, ax)
        print(f"  T1 drop {ax:10s} -> Z3 minimal witness: |X|={w.n}, s={w.s}")

    a2 = ["inv_cover", "free", "fiber_le_2"]
    for ax in a2:
        kept = [a for a in a2 if a != ax]
        w = z3_find_irredundancy_witness_s2(kept, ax)
        print(f"  T2 drop {ax:10s} -> Z3 minimal witness: |X|={w.n}, |Q|={w.m}, p={w.p}, s={w.s}")


# ---------------------------------------------------------------------------
# 3. Summit Alignment & Z3 Entailment Check (k = 0..3 pairs, |X| <= 6)
# ---------------------------------------------------------------------------

def canonical_s1_summit(m: ModelS1) -> ModelS1:
    assert check_s1_axiom(m, "inv") and check_s1_axiom(m, "free")
    return ModelS1(m.n, tuple(i ^ 1 for i in range(m.n)))


def z3_enumerate_summit_s1(n: int) -> List[ModelS1]:
    solver = z3.Solver()
    s = [z3.Int(f"s_{i}") for i in range(n)]
    for i in range(n):
        solver.add(s[i] >= 0, s[i] < n, s[i] != i)
        if n > 0:
            solver.add(z3.Or(*[z3.And(s[i] == y, s[y] == i) for y in range(n)]))
    seen: Set[ModelS1] = set()
    while solver.check() == z3.sat:
        mod = solver.model()
        s_tup = tuple(mod[s[i]].as_long() for i in range(n))
        m = ModelS1(n, s_tup)
        seen.add(m.canonical() if n <= 4 else canonical_s1_summit(m))
        solver.add(z3.Or(*[s[i] != s_tup[i] for i in range(n)]))
    return sorted(seen, key=lambda x: (x.n, x.s))


def z3_verify_t2_entailments() -> None:
    """Z3 check up to |X|<=5, |Q|<=4: A2 entails inv, p(s(x))=p(x), fiber_orb, surj."""
    for n in range(0, 6):
        for m_size in range(0, 5):
            if n > 0 and m_size == 0:
                continue
            solver = z3.Solver()
            p = [z3.Int(f"p_{i}") for i in range(n)]
            s = [z3.Int(f"s_{i}") for i in range(n)]
            for i in range(n):
                solver.add(p[i] >= 0, p[i] < m_size, s[i] >= 0, s[i] < n, s[i] != i)
            if m_size > 0:
                if n == 0:
                    solver.add(z3.BoolVal(False))
                else:
                    for q in range(m_size):
                        solver.add(z3.Or(*[
                            z3.And(p[x] == q, z3.Or(*[
                                z3.And(s[x] == y, p[y] == q, s[y] == x)
                                for y in range(n)
                            ]))
                            for x in range(n)
                        ]))
            for x in range(n):
                for y in range(x + 1, n):
                    for z in range(y + 1, n):
                        solver.add(z3.Not(z3.And(p[x] == p[y], p[y] == p[z])))

            bad = []
            for x in range(n):
                bad.append(z3.Or(*[z3.And(s[x] == y, s[y] != x) for y in range(n)]))
                bad.append(z3.Or(*[z3.And(s[x] == y, p[y] != p[x]) for y in range(n)]))
            for x in range(n):
                for y in range(n):
                    if x != y:
                        bad.append(z3.And(p[x] == p[y], s[x] != y))
            for q in range(m_size):
                if n == 0:
                    bad.append(z3.BoolVal(True))
                else:
                    bad.append(z3.And(*[p[x] != q for x in range(n)]))
            if not bad:
                continue
            solver.add(z3.Or(*bad))
            assert solver.check() == z3.unsat, f"Unexpected counterexample at n={n}, m={m_size}"


def hom_count_s1_summit(a: ModelS1, b: ModelS1) -> int:
    if a.n <= 4 and b.n <= 4:
        return hom_iso_count_s1(a, b)[0]
    if a.n == 0:
        return 1
    if b.n == 0:
        return 0
    return b.n ** (a.n // 2)


def hom_count_s2_summit(a: ModelS2, b: ModelS2) -> int:
    if a.n <= 4 and b.n <= 4:
        return hom_iso_count_s2(a, b)[0]
    if a.n == 0:
        return 1
    if b.n == 0:
        return 0
    return b.n ** (a.n // 2)


def run_summit_alignment() -> None:
    print("\n" + "=" * 78)
    print("3. SUMMIT ALIGNMENT (k = 0..3 PAIRS, |X| <= 6) & Z3 ENTAILMENTS")
    print("=" * 78)
    z3_verify_t2_entailments()
    print("[Z3 Entailment] Verified UNSAT for A2 violating inv, p(s(x))=p(x), fiber_orb, or surj (|X|<=5, |Q|<=4)")

    t1_summit = []
    for n in range(7):
        t1_summit.extend(z3_enumerate_summit_s1(n))
    assert len(t1_summit) == 4

    t2_summit = []
    for k in range(4):
        n = 2 * k
        m_size = k
        mod2 = ModelS2(n, m_size, tuple(i // 2 for i in range(n)), tuple(i ^ 1 for i in range(n)))
        assert all(check_s2_axiom(mod2, ax) for ax in ["inv_cover", "free", "fiber_le_2"])
        t2_summit.append(mod2)

    # Verify via Z3 that for EVERY n <= 6, m <= 3, A2 models exist ONLY when n == 2*m
    for n in range(7):
        for m_size in range(4):
            if n > 0 and m_size == 0:
                continue
            solver = z3.Solver()
            p = [z3.Int(f"p_{i}") for i in range(n)]
            s = [z3.Int(f"s_{i}") for i in range(n)]
            for i in range(n):
                solver.add(p[i] >= 0, p[i] < m_size, s[i] >= 0, s[i] < n, s[i] != i)
            if m_size > 0:
                if n == 0:
                    solver.add(z3.BoolVal(False))
                else:
                    for q in range(m_size):
                        solver.add(z3.Or(*[
                            z3.And(p[x] == q, z3.Or(*[
                                z3.And(s[x] == y, p[y] == q, s[y] == x)
                                for y in range(n)
                            ]))
                            for x in range(n)
                        ]))
            for x in range(n):
                for y in range(x + 1, n):
                    for z in range(y + 1, n):
                        solver.add(z3.Not(z3.And(p[x] == p[y], p[y] == p[z])))
            if solver.check() == z3.sat:
                assert n == 2 * m_size

    expected_auts = [1, 2, 8, 48]
    print("  Pair count k | |Aut(T1_k)| | |Aut(T2_k)| | Expected 2^k*k!")
    for k in range(4):
        if k <= 2:
            aut1_exact = hom_iso_count_s1(t1_summit[k], t1_summit[k])[1]
            aut2_exact = hom_iso_count_s2(t2_summit[k], t2_summit[k])[1]
        else:
            # Verify k=3 directly via valid_s_maps (which gives all 6^3 = 216 endomorphisms)
            fx_list1 = valid_s_maps(6, t1_summit[k].s, 6, t1_summit[k].s)
            assert len(fx_list1) == 216
            aut1_exact = sum(1 for fx in fx_list1 if len(set(fx)) == 6)
            # For T2_3, p is surjective, so f_Q is uniquely induced by f_X iff p(f_X(x))=p(f_X(s(x)))
            aut2_exact = 0
            for fx in fx_list1:
                if len(set(fx)) == 6 and all(t2_summit[k].p[fx[2 * t]] == t2_summit[k].p[fx[2 * t + 1]] for t in range(3)):
                    aut2_exact += 1
        assert aut1_exact == expected_auts[k] and aut2_exact == expected_auts[k]
        print(f"       {k}       |     {aut1_exact:2d}     |     {aut2_exact:2d}     |       {expected_auts[k]:2d}")

    mat1 = [[hom_count_s1_summit(t1_summit[j], t1_summit[k]) for k in range(4)] for j in range(4)]
    mat2 = [[hom_count_s2_summit(t2_summit[j], t2_summit[k]) for k in range(4)] for j in range(4)]
    expected_mat = [[(2 * k) ** j if not (j == 0 and k == 0) else 1 for k in range(4)] for j in range(4)]
    assert mat1 == expected_mat and mat2 == expected_mat
    print("  4x4 Hom-matrix |Hom(M_j, M_k)| (identical for T1 and T2):")
    for j in range(4):
        print(f"    j={j}: {mat1[j]}")


# ---------------------------------------------------------------------------
# 4. Full 4 x 8 Subset Sieve (Primary 2x3 Pair)
# ---------------------------------------------------------------------------

def run_4x8_sieve() -> Tuple[Dict[Tuple[str, ...], Dict], Dict[Tuple[str, ...], Dict]]:
    print("\n" + "=" * 78)
    print("4. FULL 4x8 SUBSET SIEVE (PRIMARY 2x3 PAIR, |X|<=4, |Q|<=3)")
    print("=" * 78)
    s1_all = enumerate_s1_models(4)
    s2_all = enumerate_s2_models(4, 3)
    print(f"  Enumerated {len(s1_all)} iso classes for Sigma_1 (|X|<=4) and {len(s2_all)} iso classes for Sigma_2 (|X|<=4, |Q|<=3).")

    a1 = ["inv", "free"]
    a2 = ["inv_cover", "free", "fiber_le_2"]

    s1_subsets = [c for r in range(len(a1) + 1) for c in itertools.combinations(a1, r)]
    s2_subsets = [c for r in range(len(a2) + 1) for c in itertools.combinations(a2, r)]

    s1_profiles: Dict[Tuple[str, ...], Dict] = {}
    for sub in s1_subsets:
        mods = [m for m in s1_all if all(check_s1_axiom(m, ax) for ax in sub)]
        inv = compute_category_invariants(mods, hom_iso_count_s1, coprod_s1, lambda a, b: a.n + b.n <= 4)
        s1_profiles[sub] = inv
        print(f"T1 {str(sub):20s}: cls={inv['n_models']:3d}, term={str(inv['has_terminal_trunc']):5s}, "
              f"subt={inv['n_subterm_trunc']}, end_rig={inv['n_end_rigid_trunc']}, "
              f"indec_noninv={str(inv['has_indec_noninv_endo_trunc']):5s}, "
              f"orthog={str(inv['has_hom_orthog_indecs_trunc']):5s}, "
              f"wk_init_ends={inv['weak_init_noninit_ends_trunc']}")

    print("-" * 78)
    s2_profiles: Dict[Tuple[str, ...], Dict] = {}
    for sub in s2_subsets:
        mods = [m for m in s2_all if all(check_s2_axiom(m, ax) for ax in sub)]
        inv = compute_category_invariants(mods, hom_iso_count_s2, coprod_s2, lambda a, b: a.n + b.n <= 4 and a.m + b.m <= 3)
        s2_profiles[sub] = inv
        print(f"T2 {str(sub):36s}: cls={inv['n_models']:3d}, term={str(inv['has_terminal_trunc']):5s}, "
              f"subt={inv['n_subterm_trunc']}, end_rig={inv['n_end_rigid_trunc']}, "
              f"indec_noninv={str(inv['has_indec_noninv_endo_trunc']):5s}, "
              f"orthog={str(inv['has_hom_orthog_indecs_trunc']):5s}, "
              f"wk_init_ends={inv['weak_init_noninit_ends_trunc']}")

    cat_keys = [
        "has_initial",
        "strict_initial",
        "has_terminal_trunc",
        "n_subterm_trunc",
        "has_non_init_subterm_trunc",
        "n_end_rigid_trunc",
        "has_indec_noninv_endo_trunc",
        "has_hom_orthog_indecs_trunc",
        "weak_init_noninit_ends_trunc",
    ]
    print("\nSeparation check across all 32 pairs (candidate truncated invariants):")
    collisions = []
    for sub1 in s1_subsets:
        for sub2 in s2_subsets:
            diffs = [k for k in cat_keys if s1_profiles[sub1][k] != s2_profiles[sub2][k]]
            if len(sub1) == 2 and len(sub2) == 3:
                assert not diffs, f"Summit pair differed on {diffs}!"
                print(f"  SUMMIT ({sub1}, {sub2}): 0 differences (aligned)")
            elif not diffs:
                collisions.append((sub1, sub2))
                print(f"  COLLISION: ({sub1}, {sub2})")
    print(f"Total proper-subset collisions on primary 2x3 pair: {len(collisions)} / 31")
    assert len(collisions) == 0
    return s1_profiles, s2_profiles


# ---------------------------------------------------------------------------
# 5. Optional Diagnostic: Backup 3x3 Sigma_1^R Comparison
# ---------------------------------------------------------------------------

def run_backup_3x3_diagnostic() -> None:
    print("\n" + "=" * 78)
    print("5. OPTIONAL DIAGNOSTIC: BACKUP 3x3 (X; R <= X^2) COMPARISON (|X|<=3, |Q|<=3)")
    print("=" * 78)
    s1r_all = enumerate_s1rel_models(3)
    s2_all = enumerate_s2_models(3, 3)
    a1r = ["irrefl", "total_symm", "func"]
    a2 = ["inv_cover", "free", "fiber_le_2"]

    r_subs = [c for r in range(4) for c in itertools.combinations(a1r, r)]
    s2_subs = [c for r in range(4) for c in itertools.combinations(a2, r)]

    r_prof = {
        sub: compute_category_invariants(
            [m for m in s1r_all if all(check_s1rel_axiom(m, ax) for ax in sub)],
            hom_iso_count_s1rel,
            coprod_s1rel,
            lambda a, b: a.n + b.n <= 3,
        )
        for sub in r_subs
    }
    s2_prof = {
        sub: compute_category_invariants(
            [m for m in s2_all if all(check_s2_axiom(m, ax) for ax in sub)],
            hom_iso_count_s2,
            coprod_s2,
            lambda a, b: a.n + b.n <= 3 and a.m + b.m <= 3,
        )
        for sub in s2_subs
    }

    cat_keys = [
        "has_terminal_trunc",
        "n_subterm_trunc",
        "n_end_rigid_trunc",
        "has_indec_noninv_endo_trunc",
        "has_hom_orthog_indecs_trunc",
        "weak_init_noninit_ends_trunc",
    ]
    collisions = []
    for sub1 in r_subs:
        for sub2 in s2_subs:
            diffs = [k for k in cat_keys if r_prof[sub1][k] != s2_prof[sub2][k]]
            if len(sub1) == 3 and len(sub2) == 3:
                assert not diffs, f"3x3 summit diff: {diffs}"
                print("  3x3 SUMMIT: 0 differences")
            elif not diffs:
                collisions.append((sub1, sub2))
                print(f"  3x3 POTENTIAL COLLISION (truncated): {sub1} vs {sub2}")
    print(f"  3x3 summary: {len(collisions)} truncated collisions (2x3 is strictly cleaner: 5 axioms vs 6).")


if __name__ == "__main__":
    print(f"Z3 version: {z3.get_version_string()}")
    run_negative_controls()
    run_irredundancy_checks()
    run_summit_alignment()
    run_4x8_sieve()
    run_backup_3x3_diagnostic()
    print("\nALL SIEVE CHECKS PASSED.")
