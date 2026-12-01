# `deg3-isolation-cert-n8`

[English README (README.md)](README.md) | [詳細解説 (JA)](docs/EXPLAINER_JA.md) | [Detailed Explainer (EN)](docs/EXPLAINER_EN.md)

実多項式次数 $\deg_{\mathbb{R}}(f) \le 3$ のブール関数 $f : \{0,1\}^N \to \{0,1\}$ に対する 2 つの探索ゼロ代数的定理の、純粋 **Lean 4（`v4.36.0`、Mathlib 不使用）** による形式化と独立した厳密検証パッケージです。

1. **定理 1 — 全 $N$ に対する感度 6 孤立定理** ([`Deg3Isolation.lean`](Deg3Isolation.lean)、102 定理):
   **任意の** $N \in \mathbb{N}$ と $\deg_{\mathbb{R}}(f) \le 3$ を満たす任意のブール関数 $f : \{0,1\}^N \to \{0,1\}$ に対し、$s(f) = 6$ ならば 7 番目の本質変数は存在し得ません：
   $$\deg_{\mathbb{R}}(f) \le 3 \;\land\; s(f) = 6 \implies \mathrm{rel}(f) = 6 \;\land\; C(f) \le 6 \;\land\; D(f) = 6.$$
2. **定理 2 — $n = 8$ 厳密証明書複雑度上界 $C(f) \le 6$** ([`Deg3CertN8.lean`](Deg3CertN8.lean)、103 定理):
   $\deg_{\mathbb{R}}(f) \le 3$ を満たす**すべての** 8 変数ブール関数 $f : \{0,1\}^8 \to \{0,1\}$ とすべての入力 $x_0 \in \{0,1\}^8$ に対し、サイズ 6 以下の証明書が存在します（$C(f) \le 6$、探索ゼロ）。

## ファイル構成

| ファイル | 内容 |
|---|---|
| [`Deg3Isolation.lean`](Deg3Isolation.lean) | 定理 1（全 $N$ 感度 6 孤立定理、$\mathrm{rel}(f)=6$, $C(f)\le 6$, $D(f)=6$）、ブロック縮約等価性、$B_3 \le 6$ の純粋 Lean 4 証明（102 定理） |
| [`Deg3CertN8.lean`](Deg3CertN8.lean) | 定理 2（$n=8$ での $C(f) \le 6$）の自己完結した純粋 Lean 4 証明（103 定理） |
| [`verify.py`](verify.py) | Python 3 標準ライブラリのみによる独立検証スクリプト（6 本の整数恒等式チェック、`lake build`、全 205 定理の `#print axioms` 監査） |
| [`lakefile.toml`](lakefile.toml) | Lean 4 パッケージ設定（外部依存ゼロ） |
| [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.36.0` |
| [`docs/EXPLAINER_JA.md`](docs/EXPLAINER_JA.md) | 日本語による詳細な数学解説 |
| [`docs/EXPLAINER_EN.md`](docs/EXPLAINER_EN.md) | 英語による詳細な数学解説 |

## 先行研究クレジットと範囲

- **自己完結した前提補題**: 古典的な Nisan–Szegedy (1994) ブロック縮約等価性（`block_sensitivity_eq_sensitivity_max`: $\max_{\deg_{\mathbb{R}} \le d} \mathrm{bs}(f) = \max_{\deg_{\mathbb{R}} \le d} s(f)$）および最大感度上界 $B_3 = \max_{\deg_{\mathbb{R}} \le 3} s(f) = 6$（`deg3_no_sensitivity_7`, `deg3_no_block_sensitivity_7`）を自己完結した前提補題として収録しています。$B_3 = 6$ については Nisan–Szegedy (1994)、Kushilevitz (1995)、Tarannikov–Kirienko (2000)、Chiarelli–Hatami–Saks (2020)、および Zichao Wei 氏の Lean 4 研究 `DegreeSensitivity`（`PALOMAR-2026-11-26-000003`）にクレジットを明記しています。
- **メビウス整数性による同値性**: 多重線形単項式が $\mathbb{R}^{\{0,1\}^N}$ の基底をなすため、すべてのブール関数 $f$ の展開係数 $c_S = \sum_{T \subseteq S}(-1)^{|S|-|T|}f(\mathbf{1}_T) \in \mathbb{Z}$ は厳密整数となり、整数係数による `BoolHasDegLe d f` は $\deg_{\mathbb{R}}(f) \le d$ と完全に同値です。
- **今後の未解決課題**: $n = 9, 10$（$s(f) \le 5$）における $C_3 = \max_{\deg_{\mathbb{R}}\le 3} C(f)$ および $D_3 = \max_{\deg_{\mathbb{R}}\le 3} D(f)$ の厳密値決定は未解決の継続課題です。

## 再現・検証手順

```bash
lake build
python3 verify.py
```

両 Lean 4 モジュールは標準公理 `[Classical.choice, Quot.sound, propext]` のみを使用し、`sorry`・`admit`・`native_decide`・カスタム公理を一切含みません。
