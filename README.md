# mock-lie-pbw-glennie-minimality

Complete unconditional resolution of Zusmanovich's PBW conjecture (Conjecture 2.1, *Linear Algebra Appl.* 518 (2017), 79-96, `arXiv:1608.05861v3`) for mock-Lie (Jacobi-Jordan) algebras in all dimensions and all ordered bases, complete characteristic-3 classification, minimality of dimension 44 for all mock-Lie algebras violating Glennie's identity $G_8$ (Question 4.1, with no nilpotency-index hypothesis), and exact degree-6 universal speciality over every field of characteristic $\neq 2, 3$ (Question 4.2).

Author: Lluis Eriksson (MIT License).

## Verification Layers

1. **Exact zero-float verifier:** `python verify_zero_float.py` (pure integer and `Fraction` arithmetic; AST zero-float verified) -> `results/verification_summary.json`.
2. **High-precision cross-check:** `python hp_check.py` (50-digit `mpmath`).
3. **Automated test suite:** `python -m pytest -W error -v` (8 tests).
4. **TeX-to-JSON-to-Lean parity:** `python scripts/check_tex_parity.py`.
5. **Lean 4.36.0 pure-`Init` proof:** `cd lean && lake build && lake env lean -DwarningAsError=true MockLiePBW.lean && lake env leanchecker --fresh MockLiePBW && lake env lean -DwarningAsError=true AuditAxioms.lean` (58 audited declarations, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, zero `sorry`, zero `native_decide`).
6. **Integrity:** `sha256sum -c SHA256SUMS` (LF endings enforced by `.gitattributes`).

## Scope Note

Lean formalizes the abstract-field, all-dimension proof of Theorem 1 (`conj-pbw`), the core characteristic-3 lemmas of Theorem 1', and the structural bridge theorems of Theorems 2 and 3. The finite matrix tables ($A = F_3/F_3^9$, $I_{\max}(\phi_3)$, $G_8 = -96 e_{(3,3,2)}$, the six $\mathbb{Z}[t]$ transvections, $U(\mathfrak{M})_{(3,3,2)} = 0$, and the 29 exact $\mathbb{Z}$-dual certificates for $1 \le d \le 6$) are verified by `verify_zero_float.py` and `pytest`, not inside Lean.
