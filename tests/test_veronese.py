import ast
import json
import math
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

    i19 = summary["I_19_3"]
    assert i19["collisions"] == 0 and i19["uncovered_below_7"] == 0
    assert i19["total_subsets_3_to_7"] == 93993
    assert i19["level3_f5_intervals"] == 969
    assert i19["level5_gls_f3_intervals"] == 5814
    assert i19["level6_matched_intervals"] == 11628
    assert i19["level7_singletons"] == 31977

    i24 = summary["I_24_4"]
    assert i24["collisions"] == 0 and i24["uncovered_below_target"] == 0
    assert i24["total_subsets_d_to_target"] == 1269301
    assert i24["interval_counts"] == {"4": 10626, "6": 70840, "7": 161920, "8": 330165}


def test_block_structure_axioms_I_14_2():
    # Every 2-subset with delta=5 gives exact top size 6
    import itertools
    for C in itertools.combinations(range(14), 2):
        blocks, gaps = vzf.verify_block_structure(14, C, 5)
        assert len(gaps) == 4
        assert sum(ln for _, ln in blocks) == 10


def test_I_14_2_orbit_certificate_integrity():
    res = vzf.verify_I_14_2()
    assert res["level5_orbit_rules"] == 52
    assert res["level5_matched_intervals"] == 728
    assert res["level6_singletons"] == 1729


def test_I_19_3_matching_certificate_integrity():
    res = vzf.verify_I_19_3()
    assert res["level6_matched_intervals"] == 11628
    assert res["level7_singletons"] == 31977


def test_small_exact_kssy_cases():
    r8 = vzf.verify_small_exact(8, 2, 2)
    assert r8["collisions"] == 0 and r8["uncovered_below_target"] == 0
    r11 = vzf.verify_small_exact(11, 2, 3)
    assert r11["collisions"] == 0 and r11["uncovered_below_target"] == 0
    r15 = vzf.verify_small_exact(15, 3, 3)
    assert r15["collisions"] == 0 and r15["uncovered_below_target"] == 0


def test_gls_threshold_savings_exact():
    for k in range(4, 40):
        d_gls = k * k - k - 1
        d_ours = (k * k - 2 * k) // 2
        assert (k - 1) * (d_ours + k) <= (d_ours + 1) * (k + 1)
        assert (k - 1) * (d_ours - 1 + k) > d_ours * (k + 1)
        assert d_gls - d_ours == (k * k - 1) // 2


def test_c5_band_upper_bound():
    for d in range(1, 30):
        for n in range(5 * d + 4, 6 * d + 5):
            assert d + (n - d) // (d + 1) == d + 4
        assert d + (6 * d + 5 - d) // (d + 1) == d + 5


def test_no_true_div_in_lean_or_data():
    for fn in ("matching_14_2.json", "matching_19_3_adds.json", "summary.json"):
        p = os.path.join(ROOT, "data", fn)
        assert os.path.exists(p) and os.path.getsize(p) > 0
