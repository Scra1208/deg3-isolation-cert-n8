# `deg3-isolation-cert-n8`

[日本語版 README はこちら (README.ja.md)](README.ja.md) | [Detailed Explainer (EN)](docs/EXPLAINER_EN.md) | [詳細解説 (JA)](docs/EXPLAINER_JA.md)

Pure **Lean 4 (`v4.36.0`, zero Mathlib)** formalizations and standalone exact-arithmetic verification of two zero-search algebraic theorems on real degree $\le 3$ Boolean functions $f : \{0,1\}^N \to \{0,1\}$:

1. **Theorem 1 — All-$N$ Sensitivity-6 Isolation** ([`Deg3Isolation.lean`](Deg3Isolation.lean), 102 theorems):
   For **every** $N \in \mathbb{N}$ and every Boolean function $f : \{0,1\}^N \to \{0,1\}$ with $\deg_{\mathbb{R}}(f) \le 3$, if $s(f) = 6$ then no 7th relevant variable can exist:
   $$\deg_{\mathbb{R}}(f) \le 3 \;\land\; s(f) = 6 \implies \mathrm{rel}(f) = 6 \;\land\; C(f) \le 6 \;\land\; D(f) = 6.$$
2. **Theorem 2 — Exact $n = 8$ Certificate Complexity Bound** ([`Deg3CertN8.lean`](Deg3CertN8.lean), 103 theorems):
   For **every** Boolean function $f : \{0,1\}^8 \to \{0,1\}$ with $\deg_{\mathbb{R}}(f) \le 3$ and every input $x_0 \in \{0,1\}^8$, there exists a certificate of size $\le 6$ ($C(f) \le 6$), proved purely algebraically without search.

## Contents

| File | Description |
|---|---|
| [`Deg3Isolation.lean`](Deg3Isolation.lean) | Pure Lean 4 proofs of Theorem 1 (all-$N$ sensitivity-6 isolation, $\mathrm{rel}(f)=6$, $C(f)\le 6$, $D(f)=6$), block-collapse equality, and $B_3 \le 6$ (102 theorems) |
| [`Deg3CertN8.lean`](Deg3CertN8.lean) | Self-contained pure Lean 4 proof of Theorem 2 ($C(f) \le 6$ for all degree $\le 3$ Boolean functions on $n=8$) (103 theorems) |
| [`verify.py`](verify.py) | Standalone Python 3 stdlib verifier: checks all 6 integer level-sum identities, runs `lake build`, and audits `#print axioms` on all 205 theorems |
| [`lakefile.toml`](lakefile.toml) | Lean 4 package definition (zero external dependencies) |
| [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.36.0` |
| [`docs/EXPLAINER_EN.md`](docs/EXPLAINER_EN.md) | Detailed English mathematical explainer |
| [`docs/EXPLAINER_JA.md`](docs/EXPLAINER_JA.md) | Detailed Japanese mathematical explainer |

## Prior-Art Credit & Scope

- **Self-contained prerequisites**: Classical Nisan–Szegedy (1994) block-collapse equivalence (`block_sensitivity_eq_sensitivity_max`: $\max_{\deg_{\mathbb{R}} \le d} \mathrm{bs}(f) = \max_{\deg_{\mathbb{R}} \le d} s(f)$) and the tight sensitivity bound $B_3 = \max_{\deg_{\mathbb{R}} \le 3} s(f) = 6$ (`deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7`) are formalized here as self-contained prerequisites, crediting Nisan–Szegedy (1994), Kushilevitz (1995), Tarannikov–Kirienko (2000), Chiarelli–Hatami–Saks (2020), and Zichao Wei's Lean 4 `DegreeSensitivity` (`PALOMAR-2026-11-26-000003`).
- **Möbius-integrality equivalence**: Because multilinear monomials form a basis of $\mathbb{R}^{\{0,1\}^N}$, every Boolean function $f : \{0,1\}^N \to \{0,1\}$ has integer multilinear coefficients $c_S = \sum_{T \subseteq S}(-1)^{|S|-|T|}f(\mathbf{1}_T) \in \mathbb{Z}$, so `BoolHasDegLe d f` over `Int` is mathematically equivalent to $\deg_{\mathbb{R}}(f) \le d$.
- **Open follow-up**: Exact values of $C_3 = \max_{\deg_{\mathbb{R}}\le 3} C(f)$ and $D_3 = \max_{\deg_{\mathbb{R}}\le 3} D(f)$ for $n = 9, 10$ (where $s(f) \le 5$) remain open.

## Quick Verification

```bash
lake build
python3 verify.py
```

Both Lean 4 modules use **only** the standard Lean axioms `[Classical.choice, Quot.sound, propext]` with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
