# Extremal Sensitivity-6 Isolation (All $N$) and Exact $n=8$ Certificate Bound $C(f) \le 6$ for Real Degree $\le 3$ Boolean Functions

- **Lean 4 Modules**:
  - [`Deg3Isolation.lean`](../Deg3Isolation.lean) — 102 theorems (pure Lean 4 `v4.36.0` standard library only; zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only: `[Classical.choice, Quot.sound, propext]`)
  - [`Deg3CertN8.lean`](../Deg3CertN8.lean) — 103 theorems (pure Lean 4 `v4.36.0` standard library only; zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only: `[Classical.choice, Quot.sound, propext]`)
- **Standalone Verifier**: [`verify.py`](../verify.py) (exact integer identities + `lake build` + `#print axioms` audit on all 205 theorems)

## Plain-Language Overview

Every Boolean function $f : \{0,1\}^N \to \{0,1\}$ has a unique multilinear polynomial representation over $\mathbb{R}$ (whose coefficients are automatically exact integers via Möbius inversion). Its real polynomial degree $\deg_{\mathbb{R}}(f)$ governs fundamental query complexity measures: sensitivity $s(f)$, block sensitivity $\mathrm{bs}(f)$, certificate complexity $C(f)$, deterministic decision-tree depth $D(f)$, and number of relevant variables $\mathrm{rel}(f)$.

At degree $d = 3$, it is known that $\max s(f) = 6$ (attained by Kushilevitz's $f_6$) while $\max \mathrm{rel}(f) = 10$ (Tarannikov–Kirienko 2000; Chiarelli–Hatami–Saks 2020; Krotov–Valyuzhenich 2024). This repository formalizes two main zero-search algebraic theorems—together with self-contained proofs of the block-collapse reduction and $B_3 \le 6$—in pure Lean 4:

1. **Theorem 1 — Extremal Sensitivity-6 Isolation for ALL $N \in \mathbb{N}$ (`Deg3Isolation.lean`)**:
   For **every** $N \in \mathbb{N}$ and **every** Boolean function $f : \{0,1\}^N \to \{0,1\}$ with $\deg_{\mathbb{R}}(f) \le 3$, if $f$ attains maximum sensitivity $s(f) = 6$ at some input $x_0$ along 6 distinct coordinates `idx : Fin 6 -> Fin N`, then **no 7th relevant variable can exist**: every coordinate outside $\mathrm{range}(\mathrm{idx})$ is completely irrelevant (`deg3_sensitivity6_isolation`, `deg3_sensitivity6_irrelevant`, `deg3_sensitivity6_relevant_iff`). Consequently:
   - $\mathrm{rel}(f) = 6$,
   - $C(f) \le 6$ (`deg3_sensitivity6_cert_le_6`), and
   - $D(f) = 6$ (`deg3_sensitivity6_dtree_eq_6`, both explicit depth-6 decision tree construction and matching lower bound).

   *Proof highlight*: First on $n = 7$ (`deg3_isolation_n7`), exact integer cubic level-sum identities on $\{0,1\}^6$ ($15 S_0 - 8 S_1 + 3 S_2 - S_4 + 3 S_6 = 0$ and $9 S_0 - 5 S_1 + 2 S_2 - S_4 + S_5 = 0$) uniquely pin the $x_6=0$ slice on weights $\{0,1,2,4,5,6\}$, which forces sign constraints on the degree-$\le 2$ discrete derivative $h(u) = g(u,1) - g(u,0)$. Two exact quadratic identities ($5 T_0 - T_2 + T_4 - 5 T_6 = 0$ and $-45 T_0 + 20 T_1 - 6 T_2 + T_4 = 0$) force $h = 0$ on all weights $\le 2$, and exact degree-2 Möbius inversion (`hasDegLe_two_eq_zero_of_weight_le_two`) forces $h \equiv 0$. For arbitrary $N$ (`deg3_sensitivity6_restrict_zero`), collapsing all true coordinates outside $\mathrm{range}(\mathrm{idx})$ of any input $x$ into a single 7th variable preserves $\deg_{\mathbb{R}} \le 3$ and sensitivity 6, reducing all-$N$ isolation in one step to $n = 7$.

2. **Theorem 2 — Exact $n = 8$ Certificate Complexity Bound $C(f) \le 6$ (`Deg3CertN8.lean`)**:
   For **every** Boolean function $f : \{0,1\}^8 \to \{0,1\}$ with $\deg_{\mathbb{R}}(f) \le 3$ and **every** input $x_0 \in \{0,1\}^8$, there exists a certificate of size $\le 6$ (`deg3_cert_le_6_n8`).

   *Proof highlight (zero search)*: After recentering to $x_0 = 0^8, f(0^8) = 0$, if no size-6 certificate exists then every distinct pair in the insensitive set $U = \{i : f(e_i) = 0\}$ must satisfy $f(e_a \lor e_b) = 1$ (`cert_le_6_of_zero_pair`). Partitioning into $S$ and $U$ with $|S| + |U| = 8$:
   - $|S| \ge 7$ contradicts `deg3_no_sensitivity_7`;
   - $|S| = 6, |U| = 2$ contradicts Theorem 1 (`deg3_sensitivity6_restrict_zero`);
   - $|U| \ge 4$ (`deg3_n8_case_U_ge_4`) contradicts the exact 4-variable cubic alternating sum $S_0 - S_1 + S_2 - S_3 + S_4 = 0$ (`deg3_alt_sum_4`);
   - $|S| = 5, |U| = 3$ (`deg3_n8_case_S5_U3_canonical`) collapses each of the 3 pairs in $U$ into a 7-variable sensitivity-6 function, applies Theorem 1 (`deg3_isolation_n7`) three times to obtain exact symmetry on $U$, and evaluates `deg3_alt_sum_4` on $(x_0, u_0, u_1, u_2)$ to derive $4 - 2 b_1 = 0$ for $b_1 \in \{0,1\}$, contradiction.

## Prior-Art Credit, Integrality Equivalence & Exact Scope

- **Self-Contained Classical Prerequisites**:
  - **Block-Collapse Reduction (`Deg3Isolation.lean`)**: The classical Nisan–Szegedy (1994) block-collapse equivalence `block_collapse_preserves_deg` and `block_sensitivity_eq_sensitivity_max` ($\forall d, b$, $\max_{\deg_{\mathbb{R}} \le d} \mathrm{bs}(f) = \max_{\deg_{\mathbb{R}} \le d} s(f)$) is formalized here in pure Lean 4 as a self-contained prerequisite.
  - **Tight Sensitivity Bound $B_3 = 6$**: The upper bound $\max_{\deg_{\mathbb{R}}\le 3} s(f) = 6$ (`deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7`) builds on Nisan–Szegedy (1994), Kushilevitz's $f_6$ (1995), Tarannikov–Kirienko (2000), Chiarelli–Hatami–Saks (2020), and Zichao Wei's Lean 4 formalization `DegreeSensitivity` (`PALOMAR-2026-11-26-000003`, which established $B_2=3, B_3=6, B_4=9$ and upper bounds for $d \le 9$). Here $B_3 \le 6$ is included as a self-contained prerequisite via `deg3_level_id_7` ($10 S_0 - 4 S_1 + S_2 - S_6 + 4 S_7 = 0$).
- **Related Literature**: See also Wellens (*Discrete Analysis*, 2022) on complexity measure recurrences, Krotov–Valyuzhenich (*Discrete Mathematics*, 2024, arXiv:2311.05566) on degree-3 functions and $R_3 = 10$, Pinho (2026) on degree-three local-weight caps, and Kayal–Laplante–Larroque–Prūsis–Vihrovs (2026, arXiv:2609.26757) on certification complexity.
- **Möbius-Integrality Equivalence (`BoolHasDegLe` $\iff \deg_{\mathbb{R}}(f) \le d$)**: Because the multilinear monomials form a basis of $\mathbb{R}^{\{0,1\}^N}$, every Boolean function $f : \{0,1\}^N \to \{0,1\}$ has a unique real multilinear expansion $f(x) = \sum_S c_S \prod_{i \in S} x_i$ whose coefficients $c_S = \sum_{T \subseteq S} (-1)^{|S|-|T|} f(\mathbf{1}_T)$ are automatically exact integers ($\in \mathbb{Z}$). Thus our pure-`Int` formalization `BoolHasDegLe d f` is 100% mathematically equivalent to real polynomial degree $\deg_{\mathbb{R}}(f) \le d$.
- **Exact Scope & Open Follow-ups**: Theorem 1 holds for **all** $N \in \mathbb{N}$ whenever $s(f) = 6$; Theorem 2 holds for **all** real degree $\le 3$ Boolean functions on $n = 8$ variables. Exact values of $C_3 = \max_{\deg_{\mathbb{R}}\le 3} C(f)$ and $D_3 = \max_{\deg_{\mathbb{R}}\le 3} D(f)$ on $n = 9, 10$ (when $s(f) \le 5$) remain open follow-up problems.

## Key Formalized Lean 4 Theorems

| File | Theorem | Statement |
|---|---|---|
| `Deg3Isolation.lean` | `block_sensitivity_eq_sensitivity_max` | $\forall d, b$, $\exists$ deg $\le d$ with $\mathrm{bs} \ge b \iff \exists$ deg $\le d$ with $s \ge b$ |
| `Deg3Isolation.lean` | `deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7` | $\forall N$, no deg $\le 3$ Boolean function has $s \ge 7$ or $\mathrm{bs} \ge 7$ |
| `Deg3Isolation.lean` | `deg3_isolation_n7` | $n = 7$ core sensitivity-6 isolation |
| `Deg3Isolation.lean` | `deg3_sensitivity6_isolation`, `deg3_sensitivity6_irrelevant` | $\forall N$, deg $\le 3 \land s(f) = 6 \implies$ all outside vars irrelevant |
| `Deg3Isolation.lean` | `deg3_sensitivity6_relevant_iff`, `deg3_sensitivity6_cert_le_6` | $\forall N$, deg $\le 3 \land s(f) = 6 \implies \mathrm{rel}(f) = 6 \land C(f) \le 6$ |
| `Deg3Isolation.lean` | `deg3_sensitivity6_dtree_eq_6` | $\forall N$, deg $\le 3 \land s(f) = 6 \implies D(f) = 6$ |
| `Deg3CertN8.lean` | `deg3_alt_sum_4` | Exact 4-variable cubic alternating sum $S_0 - S_1 + S_2 - S_3 + S_4 = 0$ |
| `Deg3CertN8.lean` | `deg3_cert_le_6_n8` | $\forall f : \{0,1\}^8 \to \{0,1\}$, $\deg_{\mathbb{R}}(f) \le 3 \implies C(f) \le 6$ |

## Reproduce Locally

```bash
# 1. Build both Lean 4 libraries (requires Lean 4 v4.36.0 via elan)
lake build

# 2. Run exact integer identity checks + automated Lean 4 kernel & axiom audit
python3 verify.py
```
