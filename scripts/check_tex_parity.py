import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    with open(os.path.join(ROOT, "data", "summary.json"), "r", encoding="utf-8") as f:
        summary = json.load(f)
    with open(os.path.join(ROOT, "data", "matching_14_2.json"), "r", encoding="utf-8") as f:
        rules = json.load(f)
    with open(os.path.join(ROOT, "paper", "main.tex"), "r", encoding="utf-8") as f:
        tex = f.read()
    with open(os.path.join(ROOT, "paper", "orbit_rules_14_2.tex"), "r", encoding="utf-8") as f:
        orbit_tex = f.read()
    with open(os.path.join(ROOT, "lean", "AuditAxioms.lean"), "r", encoding="utf-8") as f:
        audit = f.read()

    # 1. Check author spelling and banned dashes/characters
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex and "Llu\\'is" not in tex
    assert "—" not in tex and "–" not in tex
    # Exclude LaTeX options/comments/verbatim/command flags like --fresh
    prose_lines = []
    in_verb = False
    for line in tex.splitlines():
        if "\\begin{verbatim}" in line:
            in_verb = True
            continue
        if "\\end{verbatim}" in line:
            in_verb = False
            continue
        if in_verb or line.strip().startswith("%"):
            continue
        cleaned = line.replace("leanchecker --fresh", "leanchecker FRESH")
        assert "--" not in cleaned, f"Found '--' in prose line: {line}"
        prose_lines.append(line)

    # 2. Check no hardcoded 40-char git commit SHAs
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded git commit SHA found in main.tex"

    # 3. Check no "axiom-free" claim
    assert "axiom-free" not in tex.lower()
    assert "axiom free" not in tex.lower()

    # 4. Parse Table 1 (tab:thresholds) real cells against summary.json
    m_t1 = re.search(r"\\label\{tab:thresholds\}(.*?)\\end\{tabular\}", tex, re.S)
    assert m_t1, "Table 1 not found"
    t1_rows = []
    for line in m_t1.group(1).splitlines():
        line = line.strip()
        if re.match(r"^\d+\s*&", line):
            cells = [c.strip().rstrip("\\").strip() for c in line.split("&")]
            t1_rows.append([int(c) for c in cells])
    expected_t1 = [r for r in summary["algebraic"]["threshold_rows"] if 4 <= r["k"] <= 10]
    assert len(t1_rows) == len(expected_t1) == 7
    for got, exp in zip(t1_rows, expected_t1):
        assert got == [exp["k"], exp["c"], exp["d_gls"], exp["d_ours"], exp["saved"], exp["n_gls"], exp["n_ours"]], (
            f"Table 1 mismatch: {got} vs {exp}"
        )

    # 5. Parse Table 2 (tab:exact-cases) real cells against summary.json
    m_t2 = re.search(r"\\label\{tab:exact-cases\}(.*?)\\end\{tabular\}", tex, re.S)
    assert m_t2, "Table 2 not found"
    def norm_int(s):
        return int(s.replace("{", "").replace("}", "").replace(",", "").strip())
    t2_map = {}
    for line in m_t2.group(1).splitlines():
        line = line.strip()
        if line.startswith("$I_{"):
            cells = [c.strip().rstrip("\\").strip() for c in line.split("&")]
            t2_map[cells[0]] = [norm_int(cells[1]), norm_int(cells[2]), norm_int(cells[3]), norm_int(cells[4]), norm_int(cells[5])]
    assert len(t2_map) == 6
    assert t2_map["$I_{14,2}$"] == [4, 6, 6461, 91, 1729]
    assert t2_map["$I_{19,3}$"] == [4, 7, 93993, 969, 31977]
    assert t2_map["$I_{24,4}$"] == [4, 8, 1269301, 10626, 330165]
    for s in summary["small_exact"]:
        key = f"$I_{{{s['n']},{s['d']}}}$"
        assert t2_map[key] == [
            s["k"], s["target"], s["total_subsets_d_to_target"],
            s["interval_counts"][str(s["d"])], s["interval_counts"][str(s["target"])]
        ], f"Table 2 mismatch for {key}: {t2_map[key]} vs {s}"

    # 6. Parse Table 3 (tab:lean) declarations verbatim against AuditAxioms.lean
    audit_decls = re.findall(r"#print axioms SquarefreeVeronese\.([A-Za-z0-9_]+)", audit)
    m_t3 = re.search(r"\\label\{tab:lean\}(.*?)\\end\{tabular\}", tex, re.S)
    assert m_t3, "Table 3 (tab:lean) not found"
    tex_decls = []
    for line in m_t3.group(1).splitlines():
        m = re.match(r"^\s*\\texttt\{([^}]+)\}\s*&", line)
        if m:
            tex_decls.append(m.group(1).replace("\\_", "_"))
    assert len(audit_decls) == 33
    assert tex_decls == audit_decls, f"Lean declaration list mismatch!\nTeX: {tex_decls}\nAudit: {audit_decls}"

    # 7. Parse orbit_rules_14_2.tex verbatim against data/matching_14_2.json
    parsed_rules = {}
    for m in re.finditer(r"(\d+)\s*&\s*\$\\\{([\d,]+)\\\}\$\s*&\s*\$(\d+)\$", orbit_tex):
        idx = int(m.group(1))
        xs = [int(v) for v in m.group(2).split(",")]
        ax = int(m.group(3))
        parsed_rules[idx] = [xs, ax]
    assert len(parsed_rules) == 52
    for i in range(52):
        assert parsed_rules[i + 1] == rules[i], f"Orbit rule {i+1} mismatch"

    print(f"check_tex_parity PASS: Table 1 (7 rows), Table 2 (6 rows), Table 3 ({len(tex_decls)} Lean decls), Appendix A (52 orbit rules)")


if __name__ == "__main__":
    main()
