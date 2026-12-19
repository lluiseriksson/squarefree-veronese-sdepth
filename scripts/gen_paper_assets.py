import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rules = json.load(open(os.path.join(ROOT, "data", "matching_14_2.json"), "r", encoding="utf-8"))
assert len(rules) == 52

lines = []
# Format as 2 columns of 26 rows so it fits cleanly on 1 page!
lines.append(r"\begin{tabular}{@{}rll@{\hspace{1.4em}}rll@{}}")
lines.append(r"\toprule")
lines.append(r"\# & $X$ & $x$ & \# & $X$ & $x$ \\")
lines.append(r"\midrule")
for i in range(26):
    x1, a1 = rules[i]
    x2, a2 = rules[i + 26]
    s1 = "\\{" + ",".join(str(v) for v in x1) + "\\}"
    s2 = "\\{" + ",".join(str(v) for v in x2) + "\\}"
    lines.append(f"{i+1} & ${s1}$ & ${a1}$ & {i+27} & ${s2}$ & ${a2}$ \\\\")
lines.append(r"\bottomrule")
lines.append(r"\end{tabular}")

out_path = os.path.join(ROOT, "paper", "orbit_rules_14_2.tex")
with open(out_path, "w", encoding="utf-8") as f:
    f.write("\n".join(lines) + "\n")
print(f"Wrote {out_path} ({len(rules)} rules)")
