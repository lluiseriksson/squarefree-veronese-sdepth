import ast
import itertools
import json
import math
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(ROOT, "data")


def ast_zero_float_check(path):
    """Syntactic AST scan of a single Python source file for float literals,
    calls to float(), common floating-point library imports, and true division (/).
    Note: this does not certify CPython internals or imported stdlib modules.
    """
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    float_consts = 0
    float_calls = 0
    float_imports = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names]
            if isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for nm in names:
                if nm in ("numpy", "scipy", "mpmath", "decimal", "fractions"):
                    float_imports += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, float_imports, true_divs)


def block_structure_greedy(n, A_sorted, eta, verify_axioms=False):
    """Negative-total-weight greedy block structure of nonempty A on Z_n
    with integer density eta >= 1 and eta * |A| <= n - 1.
    Follows the exact construction of Lemma 2.4 (existence and uniqueness):
    cut immediately after the first global minimum j0 of cumulative weight
    w(j) = eta * 1_A(j) - 1, then open at each uncovered a in A and close at
    the first return of running weight to 0.
    Returns (blocks, gaps_sorted), where blocks is a list of (start, length).
    """
    assert eta >= 1 and len(A_sorted) >= 1 and eta * len(A_sorted) <= n - 1
    in_A = [False] * n
    for a in A_sorted:
        in_A[a] = True
    acc = 0
    min_val = None
    j0 = 0
    for j in range(n):
        acc += (eta - 1) if in_A[j] else -1
        if min_val is None or acc < min_val:
            min_val = acc
            j0 = j
    blocks = []
    gaps = []
    i = 0
    while i < n:
        v = (j0 + 1 + i) % n
        if not in_A[v]:
            gaps.append(v)
            i += 1
        else:
            st = v
            w = 0
            ln = 0
            while i < n:
                u = (j0 + 1 + i) % n
                w += (eta - 1) if in_A[u] else -1
                i += 1
                ln += 1
                if w == 0:
                    break
            assert w == 0
            blocks.append((st, ln))
    gaps.sort()
    if verify_axioms:
        covered = [False] * n
        for st, ln in blocks:
            assert in_A[st]
            cnt_a = 0
            for r in range(ln):
                pos = (st + r) % n
                assert not covered[pos]
                covered[pos] = True
                if in_A[pos]:
                    cnt_a += 1
                if r + 1 < ln:
                    assert (r + 1) + 1 <= eta * cnt_a
            assert ln == eta * cnt_a
        for g in gaps:
            assert not covered[g] and not in_A[g]
        assert sum(ln for _, ln in blocks) + len(gaps) == n
        assert len(gaps) == n - eta * len(A_sorted)
    return blocks, gaps


def pure_circular_top(n, A_sorted, eta, check_axioms=False):
    _, gaps = block_structure_greedy(n, A_sorted, eta, verify_axioms=check_axioms)
    return tuple(sorted(list(A_sorted) + gaps))


def hcr_top(n, E_sorted, s, check_axioms=False):
    """Higher circular representation projection g_eta(E) with eta = s + 1,
    m = (n + 1) * s + n, and dummy marks {n, ..., 2n - |E| - 1}.
    Requires eta * |E| <= n - 1 (partial or full dummy absorption).
    Returns (top_tuple, real_gap_count, dummy_gap_count).
    """
    r = len(E_sorted)
    eta = s + 1
    assert s >= 1 and 1 <= r < n and eta * r <= n - 1
    m = (n + 1) * s + n
    E_tilde = list(E_sorted) + list(range(n, 2 * n - r))
    _, gaps = block_structure_greedy(m, E_tilde, eta, verify_axioms=check_axioms)
    assert len(gaps) == s
    real_gaps = [g for g in gaps if g < n]
    dummy_gaps = len(gaps) - len(real_gaps)
    assert dummy_gaps <= max(0, s - n + eta * r)
    assert len(real_gaps) >= min(s, n - eta * r)
    return tuple(sorted(list(E_sorted) + real_gaps)), len(real_gaps), dummy_gaps


def tuple_to_mask(t):
    mk = 0
    for x in t:
        mk |= (1 << x)
    return mk


def add_interval_masks(A_mask, D_mask, max_level_check, covered_all):
    """Add all subsets in [A_mask, D_mask] up to cardinality max_level_check
    into covered_all (and assert zero collisions at every added subset).
    If max_level_check is None, checks ALL subsets in [A_mask, D_mask]
    including tops strictly above the target depth.
    """
    diff_bits = []
    d = D_mask ^ A_mask
    while d:
        lsb = d & -d
        diff_bits.append(lsb)
        d ^= lsb
    cnt = 0
    for sub in range(1 << len(diff_bits)):
        X = A_mask
        for i in range(len(diff_bits)):
            if (sub >> i) & 1:
                X |= diff_bits[i]
        if max_level_check is None or X.bit_count() <= max_level_check:
            assert X not in covered_all, f"COLLISION at mask {X} (size {X.bit_count()})"
            covered_all.add(X)
            cnt += 1
    return cnt


def verify_exact_construction(n, d, k, target, check_all_levels=False, check_axioms_limit=25):
    """Verify exact partition from Theorem 1.1 construction (pure analytical,
    using constant density eta = s + 1 with partial dummy absorption).
    When check_all_levels=True, collision checking covers ALL subsets in every
    interval including tops strictly above target (e.g., size-9 tops of I_{24,4}).
    """
    assert n == (d + 1) * k + d and d >= 1 and k >= 2
    assert d + 2 <= target <= d + k
    max_lvl = None if check_all_levels else target
    covered = set()
    counts = {}

    # Level 0: pure circular f_{k+1}
    for idx, C in enumerate(itertools.combinations(range(n), d)):
        D = pure_circular_top(n, C, k + 1, check_axioms=(idx < check_axioms_limit))
        assert len(D) == d + k and len(D) >= target
        add_interval_masks(tuple_to_mask(C), tuple_to_mask(D), max_lvl, covered)
    counts[d] = math.comb(n, d)

    # Levels d and d+1 must be completely covered
    assert sum(1 for X in itertools.combinations(range(n), d + 1) if tuple_to_mask(X) not in covered) == 0

    real_gap_hist = {}
    if target >= d + 3 and k >= 3:
        s = target - d - 2
        assert s >= 1 and n >= target + s * (target - 1)
        for l in range(2, s + 2):
            sz = d + l
            cnt_l = 0
            for C in itertools.combinations(range(n), sz):
                Cm = tuple_to_mask(C)
                if Cm in covered:
                    continue
                D, rg, _ = hcr_top(n, C, s, check_axioms=(cnt_l < check_axioms_limit))
                assert len(D) >= target
                key = f"r{sz}_rg{rg}"
                real_gap_hist[key] = real_gap_hist.get(key, 0) + 1
                add_interval_masks(Cm, tuple_to_mask(D), max_lvl, covered)
                cnt_l += 1
            counts[sz] = cnt_l

    # Verify 100% coverage of every level from d through target-1
    for sz in range(d, target):
        unc = sum(1 for X in itertools.combinations(range(n), sz) if tuple_to_mask(X) not in covered)
        assert unc == 0, f"Uncovered {unc} subsets at size {sz} for I_{{{n},{d}}}"

    rem_target = sum(1 for X in itertools.combinations(range(n), target) if tuple_to_mask(X) not in covered)
    counts[target] = rem_target
    total_d_to_target = sum(math.comb(n, r) for r in range(d, target + 1))
    covered_le_target = sum(1 for X in covered if X.bit_count() <= target)
    covered_gt_target = len(covered) - covered_le_target
    assert covered_le_target + rem_target == total_d_to_target

    return {
        "n": n,
        "d": d,
        "k": k,
        "target": target,
        "total_subsets_d_to_target": total_d_to_target,
        "covered_above_target_checked": covered_gt_target if check_all_levels else 0,
        "interval_counts": {str(r): counts[r] for r in sorted(counts)},
        "real_gap_hist": real_gap_hist,
        "collisions": 0,
        "uncovered_below_target": 0,
    }


def verify_I_14_2():
    """Exhaustively verify all 6,461 subsets of sizes 2..6 in P_{I_{14,2}}
    using f_5 (91 intervals), f_3 (455 intervals), and the 52 Z_14-orbit rules
    in data/matching_14_2.json (728 matched intervals + 1,729 singletons).
    Also cross-checks the 7 f_5 top templates and the 3j - a_j rule.
    """
    n, d, k, target = 14, 2, 4, 6
    covered = set()
    f5_tops = {}
    for C in itertools.combinations(range(n), 2):
        D = pure_circular_top(n, C, 5, check_axioms=True)
        assert len(D) == target
        f5_tops[frozenset(D)] = C
        add_interval_masks(tuple_to_mask(C), tuple_to_mask(D), None, covered)

    # Confirm the 7 translation orbits of f_5 tops match Appendix A templates
    def canon_orb(S):
        return min(tuple(sorted((x + sh) % n for x in S)) for sh in range(n))

    expected_orbs = {
        canon_orb({0, 1, 2, 3, 4, 5}),
        canon_orb({0, 1, 2, 3, 4, 6}),
        canon_orb({0, 1, 2, 3, 4, 7}),
        canon_orb({0, 1, 2, 3, 4, 8}),
        canon_orb({0, 1, 2, 3, 4, 9}),
        canon_orb({0, 1, 2, 3, 8, 9}),
        canon_orb({0, 1, 2, 7, 8, 9}),
    }
    got_orbs = {canon_orb(T) for T in f5_tops}
    assert got_orbs == expected_orbs

    assert sum(1 for X in itertools.combinations(range(n), 3) if tuple_to_mask(X) not in covered) == 0

    cnt4 = 0
    for C in itertools.combinations(range(n), 4):
        Cm = tuple_to_mask(C)
        if Cm in covered:
            continue
        D = pure_circular_top(n, C, 3, check_axioms=True)
        assert len(D) == target
        add_interval_masks(Cm, tuple_to_mask(D), None, covered)
        cnt4 += 1
    assert cnt4 == 455

    U5 = {tuple_to_mask(X) for X in itertools.combinations(range(n), 5) if tuple_to_mask(X) not in covered}
    U6 = {tuple_to_mask(X) for X in itertools.combinations(range(n), 6) if tuple_to_mask(X) not in covered}
    assert len(U5) == 728 and len(U6) == 2457

    with open(os.path.join(DATA_DIR, "matching_14_2.json"), "r", encoding="utf-8") as f:
        rules = json.load(f)
    assert isinstance(rules, list) and len(rules) == 52

    f5_top_list = list(f5_tops.keys())
    matched_u5 = set()
    matched_u6 = set()
    for X_list, add_x in rules:
        assert isinstance(X_list, list) and len(X_list) == 5 and X_list == sorted(set(X_list))
        assert isinstance(add_x, int) and 0 <= add_x < n and add_x not in X_list
        base = tuple(X_list)
        stab_x = sum(1 for sh in range(n) if tuple(sorted((a + sh) % n for a in base)) == base)
        assert stab_x == 1
        wbase = tuple(sorted(X_list + [add_x]))
        stab_w = sum(1 for sh in range(n) if tuple(sorted((a + sh) % n for a in wbase)) == wbase)
        assert stab_w == 1

        # Cross-check the 3j - a_j unique f_3 predecessor formula
        vals = [3 * j - base[j] for j in range(5)]
        mn = min(vals)
        j_last = max(j for j, v in enumerate(vals) if v == mn)
        pred = frozenset(base[:j_last] + base[j_last + 1:])
        assert any(pred.issubset(T) for T in f5_top_list)

        for sh in range(n):
            Xs = tuple(sorted((a + sh) % n for a in X_list))
            Xm = tuple_to_mask(Xs)
            Ym = Xm | (1 << ((add_x + sh) % n))
            assert Xm in U5 and Ym in U6
            assert Xm not in matched_u5 and Ym not in matched_u6
            matched_u5.add(Xm)
            matched_u6.add(Ym)
            covered.add(Xm)
            covered.add(Ym)

    assert len(matched_u5) == 728 and len(matched_u6) == 728
    singletons = len(U6) - len(matched_u6)
    assert singletons == 1729
    total = sum(math.comb(14, r) for r in range(2, 7))
    assert total == 6461 and len(covered) + singletons == total
    return {
        "n": 14,
        "d": 2,
        "k": 4,
        "target": 6,
        "total_subsets_2_to_6": total,
        "level2_f5_intervals": 91,
        "level4_f3_intervals": cnt4,
        "level5_orbit_rules": len(rules),
        "level5_matched_intervals": len(matched_u5),
        "level6_singletons": singletons,
        "u5_count": len(U5),
        "u6_count": len(U6),
        "f5_top_orbits": 7,
        "collisions": 0,
        "uncovered_below_6": 0,
    }


def verify_I_19_3_analytical():
    """Exhaustively verify ALL intervals (sizes 3..8, including size-8 tops) of the
    purely analytical partial-absorption partition of I_{19,3} (zero certificate!).
    """
    res = verify_exact_construction(19, 3, 4, 7, check_all_levels=True, check_axioms_limit=50)
    assert res["total_subsets_d_to_target"] == 93993
    assert res["interval_counts"] == {"3": 969, "5": 5814, "6": 11628, "7": 23787}
    assert res["real_gap_hist"]["r5_rg2"] == 5814
    assert res["real_gap_hist"]["r6_rg1"] == 3438
    assert res["real_gap_hist"]["r6_rg2"] == 8190
    assert res["covered_above_target_checked"] == 8190
    return res


def verify_I_17_2_analytical():
    """Exhaustively verify the purely analytical anchor I_{17,2} (k=5, target=6),
    which supplies d=2, n>=17 for the analytical proof of Theorem 1.3 for d>=3.
    """
    res = verify_exact_construction(17, 2, 5, 6, check_all_levels=True, check_axioms_limit=50)
    assert res["interval_counts"]["2"] == 136
    assert res["interval_counts"]["6"] == 5100
    assert res["collisions"] == 0 and res["uncovered_below_target"] == 0
    return res


def verify_I_24_4():
    """Exhaustively verify Theorem 1.1 boundary case I_{24,4} (k=4, d=4, target=8),
    INCLUDING distinctness of all 161,920 size-9 tops (check_all_levels=True).
    """
    res = verify_exact_construction(24, 4, 4, 8, check_all_levels=True, check_axioms_limit=25)
    assert res["interval_counts"] == {"4": 10626, "6": 70840, "7": 161920, "8": 330165}
    assert res["total_subsets_d_to_target"] == 1269301
    assert res["covered_above_target_checked"] == 161920
    return res


def verify_algebraic_thresholds():
    """Verify exact integer equivalences for Theorem 1.1 and Corollary 1.2
    using partial dummy absorption: d >= binom(k-1, 2).
    """
    rows = []
    for k in range(3, 31):
        d_gls = k * k - k - 1
        d_ours = ((k - 1) * (k - 2)) // 2  # binom(k - 1, 2)
        n_ok = (d_ours + 1) * k + d_ours
        s = k - 2
        t = d_ours + k
        assert n_ok >= t + s * (t - 1)
        assert 2 * d_ours >= (k - 1) * (k - 2)
        if k >= 4:
            dm = d_ours - 1
            n_bad = (dm + 1) * k + dm
            assert n_bad < (dm + k) + s * (dm + k - 1)
            assert 2 * dm < (k - 1) * (k - 2)
            # Exact savings formula: (k^2 + k - 4) / 2 = binom(k+1, 2) - 2
            assert d_gls - d_ours == (k * k + k - 4) // 2
            assert (k * k + k - 4) % 2 == 0
        # Verify partial-absorption condition for every l in 2..k-1
        for l in range(2, k):
            r = d_ours + l
            eta = s + 1
            assert eta * r <= n_ok - 1
            assert r + min(s, n_ok - eta * r) >= t
        if k <= 12:
            rows.append({
                "k": k,
                "c": k + 1,
                "d_gls": d_gls,
                "d_ours": d_ours,
                "saved": d_gls - d_ours,
                "n_gls": (d_gls + 1) * k + d_gls,
                "n_ours": n_ok,
            })

    # Verify Theorem 1.1 quadratic equivalence for d=1..50, k=3..25
    improved_over_gls = 0
    for d in range(1, 51):
        for k in range(3, 26):
            n = (d + 1) * k + d
            t_max = 0
            for t in range(d + 3, d + k + 1):
                if t == d + 3 or (t + (t - d - 2) * (t - 1) <= n):
                    t_max = t
            disc = d * d + 4 * (n - 1)
            t_formula = min(d + k, (d + 2 + math.isqrt(disc)) // 2)
            assert t_max == t_formula, (d, k, t_max, t_formula)
            # Verify k-bound equivalence when t == d + k
            k_ok = (k <= (3 + math.isqrt(8 * d + 1)) // 2)
            assert (t_formula == d + k) == k_ok
            # Compare against GLS exact-ray quadratic formula
            disc_gls = d * d + 4 * (n + 1)
            t_gls = max(d + 3, min(d + k, (d + math.isqrt(disc_gls)) // 2))
            assert t_formula >= t_gls
            if t_formula > t_gls:
                improved_over_gls += 1

    return {"threshold_rows": rows, "improved_pairs_d1_50_k3_25": improved_over_gls}


def main():
    this_file = os.path.abspath(__file__)
    ast_stats = ast_zero_float_check(this_file)
    assert ast_stats == (0, 0, 0, 0), f"AST zero-float violated: {ast_stats}"

    small = [
        verify_exact_construction(8, 2, 2, 4, check_all_levels=True),
        verify_exact_construction(11, 2, 3, 5, check_all_levels=True),
        verify_exact_construction(15, 3, 3, 6, check_all_levels=True),
    ]
    res_14_2 = verify_I_14_2()
    res_17_2 = verify_I_17_2_analytical()
    res_19_3 = verify_I_19_3_analytical()
    res_24_4 = verify_I_24_4()
    alg = verify_algebraic_thresholds()

    for d in range(1, 31):
        for k in range(1, 31):
            n = (d + 1) * k + d
            assert math.comb(n, d) * k == math.comb(n, d + 1)

    summary = {
        "ast_verify_zero_float": list(ast_stats),
        "small_exact": small,
        "I_14_2": res_14_2,
        "I_17_2": res_17_2,
        "I_19_3": res_19_3,
        "I_24_4": res_24_4,
        "algebraic": alg,
    }
    out_path = os.path.join(DATA_DIR, "summary.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")

    print(f"AST check (consts, calls, imports, true_divs) = {ast_stats}")
    print(f"I_{{14,2}}: PASS ({res_14_2['total_subsets_2_to_6']} subsets, 0 collisions, 52 orbit rules -> 728 intervals, 1729 singletons)")
    print(f"I_{{17,2}}: PASS (analytical anchor, {res_17_2['total_subsets_d_to_target']} subsets, +{res_17_2['covered_above_target_checked']} above target, 0 collisions)")
    print(f"I_{{19,3}}: PASS (analytical partial-absorption, {res_19_3['total_subsets_d_to_target']} subsets, +{res_19_3['covered_above_target_checked']} size-8 tops, 0 collisions)")
    print(f"I_{{24,4}}: PASS ({res_24_4['total_subsets_d_to_target']} subsets, +{res_24_4['covered_above_target_checked']} size-9 tops, 0 collisions)")
    print(f"Algebraic thresholds k=3..30 & quadratic bound d=1..50, k=3..25: PASS (improved_pairs={alg['improved_pairs_d1_50_k3_25']})")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
