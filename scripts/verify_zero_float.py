import ast
import itertools
import json
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(ROOT, "data")


def ast_zero_float_check(path):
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
                if nm in ("math", "numpy", "scipy", "mpmath"):
                    if nm != "math":
                        float_imports += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, float_imports, true_divs)


def verify_block_structure(n, A_sorted, delta):
    """Build and strictly verify axioms (i)-(iv) of the block structure of A on [0..n-1]
    with respect to positive integer density delta.
    Returns (blocks, gaps_sorted).
    """
    assert delta >= 1 and delta * len(A_sorted) <= n - 1
    blocks = []
    for a in A_sorted:
        cur_st = a
        cur_len = delta
        while blocks:
            pst, plen = blocks[-1]
            if pst + plen > cur_st:
                blocks.pop()
                cur_st = pst
                cur_len = plen + delta
            else:
                break
        blocks.append((cur_st, cur_len))
    while len(blocks) > 1:
        lst, llen = blocks[-1]
        fst, flen = blocks[0]
        if lst + llen > n + fst:
            blocks.pop()
            blocks[0] = (lst, llen + flen)
            while len(blocks) > 1:
                b0s, b0l = blocks[0]
                b1s, b1l = blocks[1]
                if b0s + b0l > n + b1s:
                    blocks.pop(1)
                    blocks[0] = (b0s, b0l + b1l)
                else:
                    break
            break
        else:
            break

    A_set = set(A_sorted)
    in_B = [False] * n
    for st, ln in blocks:
        # Axiom (i): first element is in A
        assert (st % n) in A_set
        cnt_a = 0
        for r in range(ln):
            pos = (st + r) % n
            assert not in_B[pos]
            in_B[pos] = True
            if pos in A_set:
                cnt_a += 1
            # Axiom (iv): every proper prefix satisfies len + 1 <= delta * count_A
            if r + 1 < ln:
                assert (r + 1) + 1 <= delta * cnt_a
        # Axiom (iii): integer delta forces exact equality |B_i| = delta * |A cap B_i|
        assert ln == delta * cnt_a
    # Axiom (ii): gaps disjoint from A
    gaps = [x for x in range(n) if not in_B[x]]
    for g in gaps:
        assert g not in A_set
    assert len(gaps) == n - delta * len(A_sorted)
    return blocks, gaps


def pure_circular_top(n, A_sorted, delta, check_axioms=False):
    if check_axioms:
        _, gaps = verify_block_structure(n, A_sorted, delta)
    else:
        blocks = []
        for a in A_sorted:
            cur_st = a
            cur_len = delta
            while blocks:
                pst, plen = blocks[-1]
                if pst + plen > cur_st:
                    blocks.pop()
                    cur_st = pst
                    cur_len = plen + delta
                else:
                    break
            blocks.append((cur_st, cur_len))
        while len(blocks) > 1:
            lst, llen = blocks[-1]
            fst, flen = blocks[0]
            if lst + llen > n + fst:
                blocks.pop()
                blocks[0] = (lst, llen + flen)
                while len(blocks) > 1:
                    b0s, b0l = blocks[0]
                    b1s, b1l = blocks[1]
                    if b0s + b0l > n + b1s:
                        blocks.pop(1)
                        blocks[0] = (b0s, b0l + b1l)
                    else:
                        break
                break
            else:
                break
        in_B = [False] * n
        for st, ln in blocks:
            end = st + ln
            for off in (0, n, -n):
                lo = max(0, st - off)
                hi = min(n, end - off)
                for x in range(lo, hi):
                    in_B[x] = True
        gaps = [x for x in range(n) if not in_B[x]]
    return tuple(sorted(list(A_sorted) + gaps))


def gls_top(n, C_sorted, delta, check_axioms=False):
    t = len(C_sorted)
    s = delta - 1
    assert delta * (t + 1) <= n + 1
    m = (n + 1) * s + n
    C_tilde = list(C_sorted) + list(range(n, 2 * n - t))
    if check_axioms:
        _, gaps = verify_block_structure(m, C_tilde, delta)
        for g in gaps:
            assert g < n
    else:
        blocks = []
        for a in C_tilde:
            cur_st = a
            cur_len = delta
            while blocks:
                pst, plen = blocks[-1]
                if pst + plen > cur_st:
                    blocks.pop()
                    cur_st = pst
                    cur_len = plen + delta
                else:
                    break
            blocks.append((cur_st, cur_len))
        while len(blocks) > 1:
            lst, llen = blocks[-1]
            fst, flen = blocks[0]
            if lst + llen > m + fst:
                blocks.pop()
                blocks[0] = (lst, llen + flen)
                while len(blocks) > 1:
                    b0s, b0l = blocks[0]
                    b1s, b1l = blocks[1]
                    if b0s + b0l > m + b1s:
                        blocks.pop(1)
                        blocks[0] = (b0s, b0l + b1l)
                    else:
                        break
                break
            else:
                break
        in_B = [False] * n
        for st, ln in blocks:
            end = st + ln
            for off in (0, m, -m):
                lo = max(0, st - off)
                hi = min(n, end - off)
                for x in range(lo, hi):
                    in_B[x] = True
        gaps = [x for x in range(n) if not in_B[x]]
    assert len(gaps) == s
    return tuple(sorted(list(C_sorted) + gaps))


def tuple_to_mask(t):
    mk = 0
    for x in t:
        mk |= (1 << x)
    return mk


def mask_to_tuple(mk, n):
    return tuple(x for x in range(n) if (mk >> x) & 1)


def add_interval_masks(A_mask, D_mask, target, target_set, covered):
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
        if X.bit_count() <= target:
            assert X not in covered, f"COLLISION at mask {X}"
            covered.add(X)
            cnt += 1
    return cnt


def verify_small_exact(n, d, k):
    """Exact verification of KSSY/GLS partition for small (n, d, k) with n = (d+1)k + d."""
    assert n == (d + 1) * k + d
    target = d + k
    covered = set()
    counts = {}
    # Level d: pure circular delta = k + 1
    for idx, C in enumerate(itertools.combinations(range(n), d)):
        D = pure_circular_top(n, C, k + 1, check_axioms=(idx < 25))
        assert len(D) == target
        add_interval_masks(tuple_to_mask(C), tuple_to_mask(D), target, None, covered)
    counts[d] = math.comb(n, d)
    # Check levels d and d+1 completely covered
    assert sum(1 for X in itertools.combinations(range(n), d + 1) if tuple_to_mask(X) not in covered) == 0
    if k >= 3:
        eta = k - 1
        for l in range(2, k):
            sz = d + l
            if (sz + 1) * eta > n + 1:
                raise AssertionError("Theorem 1 hypothesis violated")
            cnt_l = 0
            for C in itertools.combinations(range(n), sz):
                Cm = tuple_to_mask(C)
                if Cm in covered:
                    continue
                D = gls_top(n, C, eta, check_axioms=(cnt_l < 25))
                assert len(D) >= target
                add_interval_masks(Cm, tuple_to_mask(D), target, None, covered)
                cnt_l += 1
            counts[sz] = cnt_l
    # Verify 100% coverage of all subsets of size d..target with 0 collisions
    expected_total = sum(math.comb(n, r) for r in range(d, target + 1))
    rem_target = sum(1 for X in itertools.combinations(range(n), target) if tuple_to_mask(X) not in covered)
    assert len(covered) + rem_target == expected_total
    counts[target] = rem_target
    return {
        "n": n,
        "d": d,
        "k": k,
        "target": target,
        "total_subsets_d_to_target": expected_total,
        "interval_counts": {str(r): counts[r] for r in sorted(counts)},
        "collisions": 0,
        "uncovered_below_target": 0,
    }


def verify_I_14_2():
    """Verify 100% of all 6,461 subsets of size 2..6 in P_{I_{14,2}}."""
    n, d, k = 14, 2, 4
    target = 6
    covered = set()
    # Level 2: pure circular f_5 (verify axioms on ALL 91 sets!)
    for C in itertools.combinations(range(n), 2):
        D = pure_circular_top(n, C, 5, check_axioms=True)
        assert len(D) == target
        add_interval_masks(tuple_to_mask(C), tuple_to_mask(D), target, None, covered)
    # Level 3 completely covered
    assert sum(1 for X in itertools.combinations(range(n), 3) if tuple_to_mask(X) not in covered) == 0
    # Level 4: pure circular f_3 (verify axioms on ALL 455 uncovered sets!)
    cnt4 = 0
    for C in itertools.combinations(range(n), 4):
        Cm = tuple_to_mask(C)
        if Cm in covered:
            continue
        D = pure_circular_top(n, C, 3, check_axioms=True)
        assert len(D) == target
        add_interval_masks(Cm, tuple_to_mask(D), target, None, covered)
        cnt4 += 1
    assert cnt4 == 455
    # Verify remaining U_5 and U_6 sizes
    U5 = {tuple_to_mask(X) for X in itertools.combinations(range(n), 5) if tuple_to_mask(X) not in covered}
    U6 = {tuple_to_mask(X) for X in itertools.combinations(range(n), 6) if tuple_to_mask(X) not in covered}
    assert len(U5) == 728
    assert len(U6) == 2457
    # Load 52 Z_14-orbit rules and expand
    with open(os.path.join(DATA_DIR, "matching_14_2.json"), "r", encoding="utf-8") as f:
        rules = json.load(f)
    assert len(rules) == 52
    matched_u5 = set()
    matched_u6 = set()
    for X_list, add_x in rules:
        assert len(X_list) == 5 and add_x not in X_list and 0 <= add_x < n
        # Verify stabilizer size is 1
        base = tuple(sorted(X_list))
        stab = sum(1 for sh in range(n) if tuple(sorted((a + sh) % n for a in base)) == base)
        assert stab == 1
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
    assert len(matched_u5) == 728
    assert len(matched_u6) == 728
    singletons = len(U6) - len(matched_u6)
    assert singletons == 1729
    total = sum(math.comb(14, r) for r in range(2, 7))
    assert total == 6461
    assert len(covered) + singletons == total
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
        "collisions": 0,
        "uncovered_below_6": 0,
    }


def verify_I_19_3():
    """Verify 100% of all 93,993 subsets of size 3..7 in P_{I_{19,3}}."""
    n, d, k = 19, 3, 4
    target = 7
    covered = set()
    # Level 3: pure circular f_5 (verify axioms on ALL 969 sets!)
    for C in itertools.combinations(range(n), 3):
        D = pure_circular_top(n, C, 5, check_axioms=True)
        assert len(D) == target
        add_interval_masks(tuple_to_mask(C), tuple_to_mask(D), target, None, covered)
    assert sum(1 for X in itertools.combinations(range(n), 4) if tuple_to_mask(X) not in covered) == 0
    # Level 5: GLS higher-circular f_3 (m = 59), verify axioms on first 50 and every 100th
    cnt5 = 0
    for C in itertools.combinations(range(n), 5):
        Cm = tuple_to_mask(C)
        if Cm in covered:
            continue
        D = gls_top(n, C, 3, check_axioms=(cnt5 < 50 or cnt5 % 100 == 0))
        assert len(D) == target
        add_interval_masks(Cm, tuple_to_mask(D), target, None, covered)
        cnt5 += 1
    assert cnt5 == 5814
    U6 = sorted(tuple(X) for X in itertools.combinations(range(n), 6) if tuple_to_mask(X) not in covered)
    U7 = {tuple_to_mask(X) for X in itertools.combinations(range(n), 7) if tuple_to_mask(X) not in covered}
    assert len(U6) == 11628
    assert len(U7) == 43605
    with open(os.path.join(DATA_DIR, "matching_19_3_adds.json"), "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["n"] == 19 and cert["d"] == 3 and cert["num_u6"] == 11628
    adds = cert["adds"]
    assert len(adds) == 11628
    matched_u7 = set()
    for X, add_x in zip(U6, adds):
        assert 0 <= add_x < n
        Xm = tuple_to_mask(X)
        assert not ((Xm >> add_x) & 1)
        Ym = Xm | (1 << add_x)
        assert Ym in U7
        assert Ym not in matched_u7
        matched_u7.add(Ym)
        covered.add(Xm)
        covered.add(Ym)
    singletons = len(U7) - len(matched_u7)
    assert singletons == 31977
    total = sum(math.comb(19, r) for r in range(3, 8))
    assert total == 93993
    assert len(covered) + singletons == total
    return {
        "n": 19,
        "d": 3,
        "k": 4,
        "target": 7,
        "total_subsets_3_to_7": total,
        "level3_f5_intervals": 969,
        "level5_gls_f3_intervals": cnt5,
        "level6_matched_intervals": len(adds),
        "level7_singletons": singletons,
        "u6_count": len(U6),
        "u7_count": len(U7),
        "collisions": 0,
        "uncovered_below_7": 0,
    }


def verify_I_24_4():
    """Exhaustive verification of Theorem 1 boundary case I_{24,4} (k=4, d=4, eta=3)."""
    res = verify_small_exact(24, 4, 4)
    assert res["interval_counts"]["4"] == 10626
    assert res["interval_counts"]["6"] == 70840
    assert res["interval_counts"]["7"] == 161920
    assert res["total_subsets_d_to_target"] == 1269301
    return res


def verify_algebraic_thresholds():
    """Verify exact integer equivalence of Theorem 1 threshold and GLS comparison."""
    rows = []
    for k in range(3, 31):
        d_gls = k * k - k - 1
        d_ours = (k * k - 2 * k - 1 + 1) // 2  # ceil((k^2 - 2k - 1)/2)
        if d_ours < 1:
            d_ours = 1
        # Verify exact boundary: d_ours satisfies (k-1)(d+k) <= (d+1)(k+1), d_ours-1 fails (if k>=4)
        n_ok = (d_ours + 1) * k + d_ours
        assert (k - 1) * (d_ours + k) <= n_ok + 1
        if k >= 4:
            dm = d_ours - 1
            n_bad = (dm + 1) * k + dm
            assert (k - 1) * (dm + k) > n_bad + 1
        # Verify dummy-block absorption inequality for every l in 2..k-1
        for l in range(2, k):
            s = k - 2
            m = (n_ok + 1) * s + n_ok
            assert m > n_ok
            assert s * (d_ours + l + 1) <= n_ok - d_ours - l
            assert (n_ok + 1) - (s + 1) * (d_ours + l + 1) >= 0
        # Verify GLS condition exactness
        assert k * (d_gls + k) <= (d_gls + 1) * (k + 1)
        assert k * (d_gls - 1 + k) > d_gls * (k + 1)
        # Verify exact savings identity: d_gls - d_ours = floor((k^2 - 1) / 2) for k >= 4
        if k >= 4:
            assert d_gls - d_ours == (k * k - 1) // 2
        if k <= 12:
            rows.append({
                "k": k,
                "c": k + 1,
                "d_gls": d_gls,
                "d_ours": d_ours,
                "saved": d_gls - d_ours,
                "n_ours": n_ok,
                "n_gls": (d_gls + 1) * k + d_gls,
            })
    # Also verify exact quadratic equivalence for Theorem 1 general lower bound:
    # For d in 1..40, k in 3..25, n = (d+1)*k + d, let t_max be largest integer <= d+k with t*(t-d-1) <= n+1.
    # Verify t_max == min(d+k, isqrt_formula) where t*(t-d-1) <= n+1 <=> (2t - (d+1))^2 <= (d+1)^2 + 4(n+1).
    improved_pairs = 0
    for d in range(1, 41):
        for k in range(3, 26):
            n = (d + 1) * k + d
            # Our bound
            t_ours = 0
            for t in range(d + 3, d + k + 1):
                if t * (t - d - 1) <= n + 1:
                    t_ours = t
            disc_ours = (d + 1) * (d + 1) + 4 * (n + 1)
            t_formula = min(d + k, (d + 1 + math.isqrt(disc_ours)) // 2)
            assert t_ours == t_formula
            # GLS bound
            disc_gls = d * d + 4 * (n + 1)
            t_gls = max(d + 3, min(d + k, (d + math.isqrt(disc_gls)) // 2))
            assert t_ours >= t_gls
            if t_ours > t_gls:
                improved_pairs += 1
    return {"threshold_rows": rows, "improved_pairs_d1_40_k3_25": improved_pairs}


def main():
    this_file = os.path.abspath(__file__)
    ast_stats = ast_zero_float_check(this_file)
    assert ast_stats == (0, 0, 0, 0), f"AST zero-float violated: {ast_stats}"

    # Verify small exact cases (c=3, c=4) + Theorem 1 boundary (c=5, d=4)
    small = [
        verify_small_exact(8, 2, 2),
        verify_small_exact(11, 2, 3),
        verify_small_exact(15, 3, 3),
    ]
    # Note: verify_small_exact(8, 2, 2) has k=2 (no l>=2 loop)
    res_14_2 = verify_I_14_2()
    res_19_3 = verify_I_19_3()
    res_24_4 = verify_I_24_4()
    alg = verify_algebraic_thresholds()

    # Verify exact binomial identity C(n, d)*k == C(n, d+1) for n=(d+1)k+d across d=1..30, k=1..30
    for d in range(1, 31):
        for k in range(1, 31):
            n = (d + 1) * k + d
            assert math.comb(n, d) * k == math.comb(n, d + 1)

    summary = {
        "ast_verify_zero_float": list(ast_stats),
        "small_exact": small,
        "I_14_2": res_14_2,
        "I_19_3": res_19_3,
        "I_24_4": res_24_4,
        "algebraic": alg,
    }
    out_path = os.path.join(DATA_DIR, "summary.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"AST check (consts, calls, imports, true_divs) = {ast_stats}")
    print(f"I_{{14,2}}: PASS ({res_14_2['total_subsets_2_to_6']} subsets, 0 collisions, 52 orbit rules -> 728 intervals, 1729 singletons)")
    print(f"I_{{19,3}}: PASS ({res_19_3['total_subsets_3_to_7']} subsets, 0 collisions, 11628 matched intervals, 31977 singletons)")
    print(f"I_{{24,4}}: PASS ({res_24_4['total_subsets_d_to_target']} subsets, 0 collisions, {res_24_4['interval_counts']})")
    print(f"Algebraic thresholds k=3..30 & quadratic bound d=1..40, k=3..25: PASS (improved_pairs={alg['improved_pairs_d1_40_k3_25']})")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
