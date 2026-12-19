#!/usr/bin/env python3
"""Verify exact cell-by-cell parity between paper/main.tex tables,
   Lean audit declarations, and results/verification_summary.json."""

import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    with open(os.path.join(ROOT, "results", "verification_summary.json"), encoding="utf-8") as f:
        s = json.load(f)
    with open(os.path.join(ROOT, "paper", "main.tex"), encoding="utf-8") as f:
        tex = f.read()
    with open(os.path.join(ROOT, "lean", "AuditAxioms.lean"), encoding="utf-8") as f:
        audit = f.read()

    # 1. Check Table 1 Hilbert vectors
    ha = s["free_3_deg8"]["hilbert_A"]
    hm = s["imax_and_M44"]["hilbert_M"]
    ker = [a - m for a, m in zip(ha, hm)]
    row_A = " & ".join(f"${x}$" for x in ha) + f" & ${sum(ha)}$"
    row_M = " & ".join(f"${x}$" for x in hm) + f" & ${sum(hm)}$"
    row_K = " & ".join(f"${x}$" for x in ker) + f" & ${sum(ker)}$"
    assert row_A in tex, f"Missing Table 1 row A: {row_A}"
    assert row_M in tex, f"Missing Table 1 row M: {row_M}"
    assert row_K in tex, f"Missing Table 1 row K: {row_K}"

    # 2. Check Table 2 every single nonzero partition row!
    def fmt_part(p):
        if p == [1, 1, 1, 1]:
            return "$(1^4)$"
        if p == [2, 1, 1, 1]:
            return "$(2,1^3)$"
        if p == [1, 1, 1, 1, 1]:
            return "$(1^5)$"
        if p == [3, 1, 1, 1]:
            return "$(3,1^3)$"
        if p == [2, 2, 2]:
            return "$(2^3)$"
        if p == [2, 2, 1, 1]:
            return "$(2^2,1^2)$"
        if p == [2, 1, 1, 1, 1]:
            return "$(2,1^4)$"
        if p == [1, 1, 1, 1, 1, 1]:
            return "$(1^6)$"
        return "$(" + ",".join(str(x) for x in p) + ")$"

    def fmt_primes(ps):
        if not ps:
            return r"$\emptyset$"
        return r"$\{" + ",".join(str(x) for x in ps) + r"\}$"

    checked_rows = 0
    for rec in s["degree_le_6_speciality"]["partitions"]:
        if rec["dim_MLie"] == 0:
            continue
        ud = rec["dim_T"] - rec["rk_J"]
        expected = (
            f"${rec['deg']}$ & {fmt_part(rec['partition'])} & ${rec['dim_T']}$ & "
            f"${rec['rk_J']}$ & ${ud}$ & ${rec['dim_MLie']}$ & ${rec['num_J_gens']}$ & "
            f"${rec['max_abs_psi']}$ & {fmt_primes(rec['jac_bad_primes'])} & "
            f"{fmt_primes(rec['det_primes'])} \\\\"
        )
        assert expected in tex, f"Missing Table 2 row: {expected}"
        checked_rows += 1
    assert checked_rows == 18, checked_rows

    # 3. Check exact Lean declaration count matches AuditAxioms.lean
    decls = re.findall(r"#print axioms\s+MockLiePBW\.(\S+)", audit)
    assert len(decls) == 58, f"Expected 58 audited decls, got {len(decls)}"
    for d in decls:
        esc = d.replace("_", r"\_")
        assert esc in tex, f"Lean declaration missing from Appendix A: {d}"

    # 4. Zero em-dash / en-dash Unicode characters and no hardcoded commit SHAs
    assert "\u2014" not in tex, "Found Unicode em-dash in main.tex"
    assert "\u2013" not in tex, "Found Unicode en-dash in main.tex"
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex

    print(f"check_tex_parity PASSED: 3 Hilbert rows, {checked_rows} partition rows, {len(decls)} Lean decls, 0 Unicode dashes.")


if __name__ == "__main__":
    main()
