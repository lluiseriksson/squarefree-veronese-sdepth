# Exact Stanley Depth of Squarefree Veronese Ideals

Complete unconditional resolution of the $c = 5$ case ($1 \le d \le n < 6d + 5$) and strengthened analytical quadratic threshold ($d \ge \binom{k-1}{2}$) for the Stanley depth conjecture on squarefree Veronese ideals $I_{n,d}$ (Cimpoeas 2009; Keller, Shen, Streib, and Young 2011; Ge, Lin, and Shen 2012).

Author: Lluis Eriksson  
License: MIT

## Main Results

1. **Theorem 1.1 (Unified Lower Bound, analytical):** For all integers $d \ge 1$ and $k \ge 3$ with $n = (d+1)k+d$,
   $$\min\!\left(d+k,\; \left\lfloor \frac{d+2+\sqrt{d^2+4(n-1)}}{2} \right\rfloor\right) \le \operatorname{sdepth}(I_{n,d}) \le d+k.$$
2. **Corollary 1.2 (Sufficient Quadratic Threshold, analytical):** For every $k \ge 3$ and $d \ge \binom{k-1}{2}$ (equivalently $k \le \lfloor (3+\sqrt{8d+1})/2 \rfloor$), $\operatorname{sdepth}(I_{(d+1)k+d,d}) = d+k$, improving on the Ge, Lin, and Shen (2012) threshold $d_{\mathrm{GLS}}(k) = k^2 - k - 1$ by $(k^2+k-4)/2 = \binom{k+1}{2} - 2$ dimensions for every $k \ge 4$.
3. **Theorem 1.3 (Complete Resolution of $c=5$):** For all integers $1 \le d \le n < 6d+5$, $\operatorname{sdepth}(I_{n,d}) = d + \lfloor (n-d)/(d+1) \rfloor$, and for all $n \ge 6d+5$, $d+4 \le \operatorname{sdepth}(I_{n,d}) \le d + \lfloor (n-d)/(d+1) \rfloor$. Cases $d=1$ (citing BHKTY 2010), $d=3$ ($n \ge 19$, including $I_{19,3}$ via partial dummy absorption), and $d \ge 4$ ($n \ge 5d+4$) are purely analytical; only $(d,n) \in \{(2,14),(2,15),(2,16)\}$ depend on the 52 $\mathbb{Z}_{14}$-orbit matching rules for $I_{14,2}$ (`data/matching_14_2.json`).
4. **Corollary 1.4:** $\operatorname{sdepth}(I_{14,2}) = \operatorname{sdepth}(I_{15,2}) = \operatorname{sdepth}(I_{16,2}) = 6$ (resolving the smallest open case singled out by Chen 2014), $\operatorname{sdepth}(I_{19,3}) = \dots = \operatorname{sdepth}(I_{22,3}) = 7$ (purely analytically), and $\operatorname{sdepth}(I_{n,d}) = \operatorname{hdepth}(I_{n,d})$ for all $1 \le d \le n < 6d+5$.

## Verification Layers

- `scripts/verify_zero_float.py`: exact integer verifier (syntactic AST scan `(0, 0, 0, 0)` of this script) checking every subset in every interval (including tops strictly above the target depth) for $I_{8,2}$, $I_{11,2}$, $I_{15,3}$, $I_{14,2}$ (52 $\mathbb{Z}_{14}$-orbit rules, 7 `f_5` templates, and the `3j - a_j` rule), $I_{17,2}$, $I_{19,3}$ (purely analytical partial absorption, +8,190 size-8 tops), and $I_{24,4}$ (+161,920 size-9 tops), plus exact threshold identities.
- `scripts/hp_check.py`: 50-digit floating-point `mpmath` numerical consistency checks (quadratic roots, asymptotic factor $\sqrt{2}$, binomial ratios, and Hilbert-depth sums).
- `tests/test_veronese.py`: `pytest -W error tests/` regression suite (10 tests).
- `scripts/check_tex_parity.py`: verifies verbatim parity between `paper/main.tex`, `paper/orbit_rules_14_2.tex`, `data/summary.json`, `data/matching_14_2.json`, and `lean/AuditAxioms.lean`.
- `lean/SquarefreeVeronese.lean`: pure-`Init` Lean 4.36.0 formalization (30 audited declarations, `autoImplicit=false`, `warningAsError=true`, zero `sorry`, zero `native_decide`, axioms within `{propext, Classical.choice, Quot.sound}`, verified by `lake env leanchecker --fresh SquarefreeVeronese`). Does not formalize the full circular block-structure theory, no-superset lemma, partial-absorption disjointness, main theorems about Stanley depth, or the finite $I_{14,2}$ partition.

## Reproduce

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error tests/
python scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean \
  && lake env leanchecker --fresh SquarefreeVeronese
```
