# 実次数 3 以下のブール関数に対する極値感度 6 孤立定理（全 $N$）と $n=8$ 厳密証明書複雑度上界 $C(f) \le 6$

- **Lean 4 モジュール**:
  - [`Deg3Isolation.lean`](../Deg3Isolation.lean)（102 定理、純粋 Lean 4 `v4.36.0` 標準ライブラリのみ、Mathlib 不使用、`sorry`・`native_decide`・カスタム公理なし、標準公理 `[Classical.choice, Quot.sound, propext]` のみ）
  - [`Deg3CertN8.lean`](../Deg3CertN8.lean)（103 定理、純粋 Lean 4 `v4.36.0` 標準ライブラリのみ、Mathlib 不使用、`sorry`・`native_decide`・カスタム公理なし、標準公理 `[Classical.choice, Quot.sound, propext]` のみ）
- **独立検証スクリプト**: [`verify.py`](../verify.py)（厳密整数恒等式チェック＋ `lake build` ＋全 205 定理の `#print axioms` 監査）

## 概要（やさしい解説）

任意のブール関数 $f : \{0,1\}^N \to \{0,1\}$ は実数上の多重線形多項式として一意に表現でき（メビウス反転によりすべての係数は厳密な整数となります）、その実多項式次数 $\deg_{\mathbb{R}}(f)$ は感度 $s(f)$・ブロック感度 $\mathrm{bs}(f)$・証明書複雑度 $C(f)$・決定木深さ $D(f)$・本質変数数 $\mathrm{rel}(f)$ といった基本的なクエリ複雑度指標を強く制約します。

次数 $d = 3$ においては、最大感度が $\max s(f) = 6$（Kushilevitz の $f_6$ で達成）である一方、最大本質変数数は $\max \mathrm{rel}(f) = 10$（Tarannikov–Kirienko 2000; Chiarelli–Hatami–Saks 2020; Krotov–Valyuzhenich 2024）であることが知られています。本リポジトリでは、探索を一切使わない純粋代数的な 2 つの主定理を（古典的なブロック縮約等価性および $B_3 \le 6$ の自己完結した形式化とともに）純粋 Lean 4 カーネル上で完全に形式化・機械検証しました。

1. **定理 1 — 全 $N \in \mathbb{N}$ に対する極値感度 6 孤立定理 (`Deg3Isolation.lean`)**:
   **任意の**変数数 $N \in \mathbb{N}$ と実次数 $\deg_{\mathbb{R}}(f) \le 3$ の任意のブール関数 $f : \{0,1\}^N \to \{0,1\}$ に対し、ある入力 $x_0$ で 6 個の相異なる敏感座標 `idx : Fin 6 -> Fin N`（すなわち最大感度 $s(f) = 6$）を持つならば、**7 番目の本質変数は存在し得ません**。`idx` の像の外にあるすべての変数は完全に無関係となります（`deg3_sensitivity6_isolation`, `deg3_sensitivity6_irrelevant`, `deg3_sensitivity6_relevant_iff`）。その結果として直ちに以下が従います：
   - $\mathrm{rel}(f) = 6$、
   - $C(f) \le 6$（`deg3_sensitivity6_cert_le_6`）、
   - $D(f) = 6$（`deg3_sensitivity6_dtree_eq_6`：深さ 6 の決定木の明示的構成と一致する下界の双方を証明）。

   *証明の要点*: まず $n = 7$ の核心部（`deg3_isolation_n7`）では、6 変数 3 次レベル和の整数恒等式（$15 S_0 - 8 S_1 + 3 S_2 - S_4 + 3 S_6 = 0$ および $9 S_0 - 5 S_1 + 2 S_2 - S_4 + S_5 = 0$）により $x_6=0$ スライスの重み $\{0,1,2,4,5,6\}$ の値が完全に固定され、次数 $\le 2$ の離散微分 $h(u) = g(u,1) - g(u,0)$ の符号が確定します。続いて 2 本の 2 次レベル和恒等式（$5 T_0 - T_2 + T_4 - 5 T_6 = 0$, $-45 T_0 + 20 T_1 - 6 T_2 + T_4 = 0$）が重み $\le 2$ で $h = 0$ を強制し、2 次メビウス反転（`hasDegLe_two_eq_zero_of_weight_le_two`）により $h \equiv 0$ が確定します。一般の $N$（`deg3_sensitivity6_restrict_zero`）では、任意の入力 $x$ について 6 個の敏感座標の外で `true` となる座標をすべて単一の第 7 変数に縮約することで、次数 $\le 3$ と感度 6 を保ったまま $n=7$ へ 1 ステップで帰着します。

2. **定理 2 — $n = 8$ 厳密証明書複雑度上界 $C(f) \le 6$ (`Deg3CertN8.lean`)**:
   8 変数かつ実次数 $\deg_{\mathbb{R}}(f) \le 3$ の**すべての**ブール関数 $f : \{0,1\}^8 \to \{0,1\}$ と**すべての**入力 $x_0 \in \{0,1\}^8$ に対し、サイズ 6 以下の証明書が存在します（`deg3_cert_le_6_n8`）。

   *証明の要点（探索ゼロ）*: $x_0 = 0^8, f(0^8) = 0$ に正規化し、サイズ 6 の証明書が存在しないと仮定すると、非敏感座標集合 $U = \{i : f(e_i)=0\}$ の任意の相異なる 2 変数組について $f(e_a \lor e_b) = 1$ が必要となります（`cert_le_6_of_zero_pair`）。$|S| + |U| = 8$ の全場合分けにより：
   - $|S| \ge 7$ は `deg3_no_sensitivity_7` と矛盾、
   - $|S| = 6, |U| = 2$ は定理 1（`deg3_sensitivity6_restrict_zero`）と矛盾、
   - $|U| \ge 4$（`deg3_n8_case_U_ge_4`）は 4 変数 3 次交代和恒等式 $S_0 - S_1 + S_2 - S_3 + S_4 = 0$（`deg3_alt_sum_4`）と矛盾、
   - $|S| = 5, |U| = 3$（`deg3_n8_case_S5_U3_canonical`）では $U$ 内の 3 通りのペア縮約すべてに定理 1（`deg3_isolation_n7`）を適用して $U$ 上の完全な対称性を導き、$(x_0, u_0, u_1, u_2)$ 上の 4 変数制限に `deg3_alt_sum_4` を適用して $4 - 2 b_1 = 0$（$b_1 \in \{0,1\}$）という矛盾を得ます。

## 先行研究へのクレジット・整数係数同値性・主張範囲

- **自己完結的に収録した古典・既知の前提補題**:
  - **ブロック縮約等価性 (`Deg3Isolation.lean`)**: Nisan–Szegedy (1994) 型のブロック縮約による `block_collapse_preserves_deg` および `block_sensitivity_eq_sensitivity_max`（任意の $d, b$ に対し $\max_{\deg_{\mathbb{R}} \le d} \mathrm{bs}(f) = \max_{\deg_{\mathbb{R}} \le d} s(f)$）を純粋 Lean 4 で自己完結的に形式化しています。
  - **最大感度上界 $B_3 = 6$**: $\max_{\deg_{\mathbb{R}}\le 3} s(f) = 6$（`deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7`）は Nisan–Szegedy (1994)、Kushilevitz の $f_6$ (1995)、Tarannikov–Kirienko (2000)、Chiarelli–Hatami–Saks (2020)、および Zichao Wei 氏の Lean 4 研究 `DegreeSensitivity`（`PALOMAR-2026-11-26-000003`：$B_2=3, B_3=6, B_4=9$ および $d \le 9$ の上界）に連なる既知結果であり、本リポジトリでは 7 変数恒等式 `deg3_level_id_7`（$10 S_0 - 4 S_1 + S_2 - S_6 + 4 S_7 = 0$）による自己完結した前提補題として収録しています。
- **関連文献**: Wellens (*Discrete Analysis*, 2022)、Krotov–Valyuzhenich (*Discrete Mathematics*, 2024, arXiv:2311.05566)、Pinho (2026, 3 次局所重み上界)、Kayal–Laplante–Larroque–Prūsis–Vihrovs (2026, arXiv:2609.26757)。
- **メビウス整数性による厳密同値性（`BoolHasDegLe` $\iff \deg_{\mathbb{R}}(f) \le d$）**: 多重線形単項式は $\mathbb{R}^{\{0,1\}^N}$ の基底をなすため、任意のブール関数 $f : \{0,1\}^N \to \{0,1\}$ の一意な実多重線形展開 $f(x) = \sum_S c_S \prod_{i \in S} x_i$ の係数は $c_S = \sum_{T \subseteq S} (-1)^{|S|-|T|} f(\mathbf{1}_T) \in \mathbb{Z}$ と自動的に厳密整数となります。したがって純粋整数係数で定義された `BoolHasDegLe d f` は実多項式次数 $\deg_{\mathbb{R}}(f) \le d$ と 100% 数学的に同値です。
- **厳密な主張範囲と今後の課題**: 定理 1 は $s(f) = 6$ を満たす**すべての** $N \in \mathbb{N}$ に適用され、定理 2 は $n = 8$ 変数の**すべての**実次数 $\le 3$ ブール関数に適用されます。$n = 9, 10$（$s(f) \le 5$）における $C_3 = \max_{\deg_{\mathbb{R}}\le 3} C(f)$ および $D_3 = \max_{\deg_{\mathbb{R}}\le 3} D(f)$ の厳密値決定は今後の未解決課題です。

## 主な形式化定理一覧

| ファイル | 定理名 | 内容 |
|---|---|---|
| `Deg3Isolation.lean` | `block_sensitivity_eq_sensitivity_max` | 任意の $d, b$ で $\mathrm{bs} \ge b$ と $s \ge b$ の達成可能性が同値 |
| `Deg3Isolation.lean` | `deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7` | 全 $N$ で次数 $\le 3$ ならば $s(f) \le 6$ かつ $\mathrm{bs}(f) \le 6$ |
| `Deg3Isolation.lean` | `deg3_isolation_n7` | $n = 7$ における感度 6 孤立の核心定理 |
| `Deg3Isolation.lean` | `deg3_sensitivity6_isolation`, `deg3_sensitivity6_irrelevant` | 全 $N$ で次数 $\le 3 \land s(f)=6 \implies$ 残り全変数が無関係 |
| `Deg3Isolation.lean` | `deg3_sensitivity6_relevant_iff`, `deg3_sensitivity6_cert_le_6` | 全 $N$ で次数 $\le 3 \land s(f)=6 \implies \mathrm{rel}(f)=6 \land C(f) \le 6$ |
| `Deg3Isolation.lean` | `deg3_sensitivity6_dtree_eq_6` | 全 $N$ で次数 $\le 3 \land s(f)=6 \implies D(f)=6$ |
| `Deg3CertN8.lean` | `deg3_alt_sum_4` | 4 変数 3 次交代和 $S_0 - S_1 + S_2 - S_3 + S_4 = 0$ |
| `Deg3CertN8.lean` | `deg3_cert_le_6_n8` | 全 8 変数次数 $\le 3$ ブール関数で $C(f) \le 6$ |

## ローカル再現手順

```bash
# 1. 両 Lean 4 ライブラリをビルド（elan 経由で Lean 4 v4.36.0 が必要）
lake build

# 2. 厳密整数恒等式チェックと全定理の Lean 4 カーネル・公理監査を実行
python3 verify.py
```
