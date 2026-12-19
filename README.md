# Exact Stanley Depth of Squarefree Veronese Ideals

Complete unconditional resolution of the $c = 5$ case ($1 \le d \le n < 6d + 5$) and doubled analytical quadratic threshold ($d \ge \lfloor (k^2 - 2k)/2 \rfloor$) for the Stanley depth conjecture on squarefree Veronese ideals $I_{n,d}$ (Cimpoeas 2009; Keller, Shen, Streib, and Young 2011; Ge, Lin, and Shen 2012).

Author: Lluis Eriksson  
License: MIT

## Main Results

1. **Theorem 1 (Unified Lower Bound, analytical):** For all integers $d \ge 1$ and $k \ge 3$ with $n = (d+1)k+d$,
   $$\min\!\left(d+k,\; \left\lfloor \frac{d+1+\sqrt{(d+1)^2+4(n+1)}}{2} \right\rfloor\right) \le \operatorname{sdepth}(I_{n,d}) \le d+k.$$
   In particular, $\operatorname{sdepth}(I_{n,d}) = d+k$ holds for every $d \ge \lfloor (k^2 - 2k)/2 \rfloor$ (for $k \ge 4$), saving $\lfloor (k^2 - 1)/2 \rfloor$ dimensions over Ge, Lin, and Shen (2012).
2. **Theorem 2 (Complete Resolution of $c=5$):** For all $1 \le d \le n < 6d+5$, $\operatorname{sdepth}(I_{n,d}) = d + \lfloor (n-d)/(d+1) \rfloor$, and for all $n \ge 6d+5$, $d+4 \le \operatorname{sdepth}(I_{n,d}) \le d + \lfloor (n-d)/(d+1) \rfloor$. Cases $d=1$ and $d \ge 4$ (plus double induction) are analytical; cases $d=2$ ($I_{14,2}$) and $d=3$ ($I_{19,3}$) use exact finite matching certificates verified exhaustively without floating-point arithmetic.
3. **Corollary 3:** $\operatorname{sdepth}(I_{14,2}) = \operatorname{sdepth}(I_{15,2}) = \operatorname{sdepth}(I_{16,2}) = 6$ (resolving the smallest open case noted by Chen 2014) and $\operatorname{sdepth}(I_{19,3}) = \dots = \operatorname{sdepth}(I_{22,3}) = 7$.

## Verification Layers

- `scripts/verify_zero_float.py`: pure integer verifier (AST `(0, 0, 0, 0)`) checking all 6,461 subsets of $I_{14,2}$ (52 $\mathbb{Z}_{14}$-orbit rules), all 93,993 subsets of $I_{19,3}$ (11,628-entry certificate), all 1,269,301 subsets of $I_{24,4}$, small cases $I_{8,2}, I_{11,2}, I_{15,3}$, and threshold identities.
- `scripts/hp_check.py`: 50-digit `mpmath` checks of quadratic roots, asymptotic ratio $\sqrt{2}$, binomial ratios, and Hilbert depth sums.
- `tests/test_veronese.py`: `pytest -W error tests/` suite (9 tests).
- `scripts/check_tex_parity.py`: verifies verbatim parity between `paper/main.tex`, `paper/orbit_rules_14_2.tex`, `data/summary.json`, `data/matching_14_2.json`, and `lean/AuditAxioms.lean`.
- `lean/SquarefreeVeronese.lean`: pure-`Init` Lean 4.36.0 formalization (33 audited declarations, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, axioms within `{propext, Classical.choice, Quot.sound}`, verified by `lake env leanchecker --fresh SquarefreeVeronese`). Does not formalize the full finite partitions of $I_{14,2}$, $I_{19,3}$, or $I_{24,4}$.

## Reproduce

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error tests/
python scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh SquarefreeVeronese
```
