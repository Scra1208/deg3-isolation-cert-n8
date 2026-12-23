# deg3-isolation-cert-n8 (v4.0.0)

実次数 `deg_R(f) <= 3` のブール関数に対する `n = 8, 9, 10` の証明書複雑度・孤立定理の純粋 Lean 4 (`v4.36.0`、Mathlib 不使用・外部依存ゼロ) 形式化リポジトリです。

## 検証済み定理サマリ（全 278 定理・`VERIFIED_EXACT: PASS`）

- `Deg3Isolation.lean` (**102** 定理・`v1.0.0` とバイト一致): `s = 6` 孤立定理・基本代数補題
- `Deg3CertN8.lean` (**103** 定理・`v1.0.0` とバイト一致): `n = 8` の `C(f) <= 6`
- `Deg3CertN9.lean` (**48** 定理): `n = 9` の `C(f) <= 6` 完全証明
- `Deg3CertN10.lean` (**6** 定理): `n = 10` の `C(f) <= 7`・`|S|=5,|U|=5` の `C(f) <= 6`・`s<=5` 証人関数 (`C=6, D=6`)
- `Deg3CertN10S4U6.lean` (**19** 定理): `n = 10, |S| = 4, |U| = 6` の `C(f) <= 6` 完全証明 (`deg3_cert_le_6_n10_S4_U6`)

全定理が標準公理 `[Classical.choice, Quot.sound, propext]` のみに依存し、`sorry` / `admit` / `native_decide` / カスタム公理はゼロです。

## 未形式化の残課題（率直な現状）

- `n = 10, |S| <= 3, |U| >= 7` における `C(f) <= 6`: 未形式化（`3K2`, `3K2+e` は OR-Tools SAT で `INFEASIBLE` を確認済み。一般ケースの Lean 形式化には 7 頂点グラフの完全分類と LP/Farkas 証明書群が必要）。
- `s(f) <= 5` 下での `D(f) <= 6` (`n = 8, 9, 10`): 一般上界は未形式化。

再現監査: `lake build && python3 verify.py`
