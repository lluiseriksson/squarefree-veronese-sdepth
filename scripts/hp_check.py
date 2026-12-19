import json
import os
import mpmath as mp

mp.mp.dps = 50
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(ROOT, "data", "summary.json"), "r", encoding="utf-8") as f:
    SUMMARY = json.load(f)

# 1. Numerical consistency check (50-digit floating-point mpmath):
#    Compare Theorem 1.1 root t_ours = (d+2 + sqrt(d^2 + 4(n-1)))/2
#    against the exact-ray GLS root (d + sqrt(d^2 + 4(n+1)))/2.
max_diff = mp.mpf("0")
for d in range(1, 51):
    for k in range(3, 31):
        n = (d + 1) * k + d
        our_real = (mp.mpf(d + 2) + mp.sqrt(mp.mpf(d * d + 4 * (n - 1)))) / 2
        gls_real = (mp.mpf(d) + mp.sqrt(mp.mpf(d * d + 4 * (n + 1)))) / 2
        res_our = abs(our_real ** 2 - (d + 2) * our_real + (d + 2 - n))
        res_gls = abs(gls_real ** 2 - d * gls_real - (n + 1))
        if res_our > max_diff:
            max_diff = res_our
        if res_gls > max_diff:
            max_diff = res_gls
        assert our_real > gls_real

# 2. Verify k-threshold roots: k_ours(d) = (3 + sqrt(8d+1))/2 vs k_gls(d) = (1 + sqrt(5+4d))/2
#    Asymptotic ratio k_ours(d) / k_gls(d) -> sqrt(2).
ratio_checks = []
for d in [10, 100, 10000, 1000000]:
    ko = (mp.mpf(3) + mp.sqrt(mp.mpf(8 * d + 1))) / 2
    kg = (mp.mpf(1) + mp.sqrt(mp.mpf(5 + 4 * d))) / 2
    assert abs(ko ** 2 - 3 * ko + 2 - 2 * d) < mp.mpf("1e-42") * max(1, d)
    assert abs(kg ** 2 - kg - 1 - d) < mp.mpf("1e-42") * max(1, d)
    ratio = ko / kg
    ratio_checks.append((d, str(ratio)[:18]))
assert abs(mp.mpf(ratio_checks[-1][1]) - mp.sqrt(2)) < mp.mpf("1e-2")

# 3. Verify exact binomial ratio C(n, d+1)/C(n, d) = (n-d)/(d+1) = k
for key in ("I_14_2", "I_17_2", "I_19_3", "I_24_4"):
    rec = SUMMARY[key]
    n, d, k = rec["n"], rec["d"], rec["k"]
    c_nd = mp.binomial(n, d)
    c_nd1 = mp.binomial(n, d + 1)
    assert abs(c_nd1 / c_nd - mp.mpf(k)) < mp.mpf("1e-45")

# 4. Verify Hilbert-depth coefficientwise nonnegativity criterion for I_{14,2}, I_{19,3}, I_{24,4}
for n, d, k in [(14, 2, 4), (19, 3, 4), (24, 4, 4)]:
    q = d + k
    for j in range(d, q + 1):
        val = sum(((-1) ** (j - i)) * mp.binomial(q - i, j - i) * mp.binomial(n, i) for i in range(d, j + 1))
        assert val >= 0
    fail = sum(((-1) ** (d + 1 - i)) * mp.binomial(q + 1 - i, d + 1 - i) * mp.binomial(n, i) for i in range(d, d + 2))
    assert fail < 0

assert max_diff < mp.mpf("1e-42")
print(f"hp_check 50-dps PASS: max_residual={mp.nstr(max_diff, 6)}, ratio(d=1e6)={ratio_checks[-1][1]} (sqrt(2)={mp.nstr(mp.sqrt(2), 16)})")
