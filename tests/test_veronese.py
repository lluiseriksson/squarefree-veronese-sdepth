import itertools
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import verify_zero_float as vzf


def test_ast_zero_float_and_no_truediv():
    path = os.path.join(ROOT, "scripts", "verify_zero_float.py")
    assert vzf.ast_zero_float_check(path) == (0, 0, 0, 0)


def test_summary_exact_counts():
    with open(os.path.join(ROOT, "data", "summary.json"), "r", encoding="utf-8") as f:
        summary = json.load(f)
    assert summary["ast_verify_zero_float"] == [0, 0, 0, 0]

    i14 = summary["I_14_2"]
    assert i14["collisions"] == 0 and i14["uncovered_below_6"] == 0
    assert i14["total_subsets_2_to_6"] == 6461
    assert i14["level2_f5_intervals"] == 91
    assert i14["level4_f3_intervals"] == 455
    assert i14["level5_orbit_rules"] == 52
    assert i14["level5_matched_intervals"] == 728
    assert i14["level6_singletons"] == 1729
    assert i14["f5_top_orbits"] == 7

    i17 = summary["I_17_2"]
    assert i17["collisions"] == 0 and i17["uncovered_below_target"] == 0
    assert i17["target"] == 6

    i19 = summary["I_19_3"]
    assert i19["collisions"] == 0 and i19["uncovered_below_target"] == 0
    assert i19["total_subsets_d_to_target"] == 93993
    assert i19["covered_above_target_checked"] == 8190
    assert i19["interval_counts"] == {"3": 969, "5": 5814, "6": 11628, "7": 23787}

    i24 = summary["I_24_4"]
    assert i24["collisions"] == 0 and i24["uncovered_below_target"] == 0
    assert i24["total_subsets_d_to_target"] == 1269301
    assert i24["covered_above_target_checked"] == 161920
    assert i24["interval_counts"] == {"4": 10626, "6": 70840, "7": 161920, "8": 330165}


def test_block_structure_axioms_I_14_2():
    for C in itertools.combinations(range(14), 2):
        blocks, gaps = vzf.block_structure_greedy(14, C, 5, verify_axioms=True)
        assert len(gaps) == 4
        assert sum(ln for _, ln in blocks) == 10


def test_block_structure_adjacent_blocks_and_wrap():
    # Referee's empty-gap adjacent-blocks example: m=5, eta=2, A={0, 2} (0-based for {1, 3})
    blocks, gaps = vzf.block_structure_greedy(5, [0, 2], 2, verify_axioms=True)
    assert len(blocks) == 2 and gaps == [4]
    # Referee's wrapping-block counterexample to old Lemma 2.6 proof: n=5, d=1, l=0, s=1, D={0}
    top, rg, dg = vzf.hcr_top(5, [0], 1, check_axioms=True)
    assert rg == 1 and dg == 0 and len(top) == 2


def test_I_14_2_orbit_certificate_integrity():
    res = vzf.verify_I_14_2()
    assert res["level5_orbit_rules"] == 52
    assert res["level5_matched_intervals"] == 728
    assert res["level6_singletons"] == 1729


def test_I_19_3_analytical_partial_absorption():
    res = vzf.verify_I_19_3_analytical()
    assert res["real_gap_hist"]["r6_rg1"] == 3438
    assert res["real_gap_hist"]["r6_rg2"] == 8190
    assert res["covered_above_target_checked"] == 8190
    assert res["interval_counts"]["7"] == 23787


def test_small_exact_cases():
    for n, d, k, tgt in [(8, 2, 2, 4), (11, 2, 3, 5), (15, 3, 3, 6), (17, 2, 5, 6)]:
        r = vzf.verify_exact_construction(n, d, k, tgt, check_all_levels=True)
        assert r["collisions"] == 0 and r["uncovered_below_target"] == 0


def test_quadratic_threshold_savings_exact():
    for k in range(4, 40):
        d_gls = k * k - k - 1
        d_ours = ((k - 1) * (k - 2)) // 2
        s = k - 2
        t = d_ours + k
        n_ok = (d_ours + 1) * k + d_ours
        assert n_ok >= t + s * (t - 1)
        dm = d_ours - 1
        n_bad = (dm + 1) * k + dm
        assert n_bad < (dm + k) + s * (dm + k - 1)
        assert d_gls - d_ours == (k * k + k - 4) // 2


def test_c5_band_upper_bound():
    for d in range(1, 30):
        for n in range(5 * d + 4, 6 * d + 5):
            assert d + (n - d) // (d + 1) == d + 4
        assert d + (6 * d + 5 - d) // (d + 1) == d + 5


def test_data_files_present():
    for fn in ("matching_14_2.json", "summary.json"):
        p = os.path.join(ROOT, "data", fn)
        assert os.path.exists(p) and os.path.getsize(p) > 0
    assert not os.path.exists(os.path.join(ROOT, "data", "matching_19_3_adds.json"))
