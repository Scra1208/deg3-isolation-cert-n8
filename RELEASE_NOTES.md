# Release Notes — v4.0.0 (Pure Lean 4 `v4.36.0`)

## Summary

- **Closed `n = 10, |S| = 4, |U| = 6` (`C(f) <= 6`)** in `Deg3CertN10S4U6.lean` (`19` theorems, zero `sorry`/`admit`/`native_decide`, standard axioms `[Classical.choice, Quot.sound, propext]` only).
- **Full repository audit**: `lake build && python3 verify.py` passes cleanly (`VERIFIED_EXACT: PASS`), totaling **278 verified theorems** across 5 Lean modules.
- **Unchanged original assets**: `Deg3Isolation.lean` (`90,572 B`) and `Deg3CertN8.lean` (`124,943 B`) are byte-for-byte identical to `v1.0.0`.

## Module Breakdown

| Module | Theorems | Lines | Axioms | Status |
|---|---:|---:|---|---|
| `Deg3Isolation.lean` | 102 | 2,174 | `[Classical.choice, Quot.sound, propext]` | Byte-identical to v1.0.0 |
| `Deg3CertN8.lean` | 103 | 2,723 | `[Classical.choice, Quot.sound, propext]` | Byte-identical to v1.0.0 |
| `Deg3CertN9.lean` | 48 | 4,230 | `[Classical.choice, Quot.sound, propext]` | Complete `C(f) <= 6` on `n = 9` |
| `Deg3CertN10.lean` | 6 | 1,879 | `[Classical.choice, Quot.sound, propext]` | `C(f) <= 7`, `S5/U5`, `s<=5` witness |
| `Deg3CertN10S4U6.lean` | 19 | 3,505 | `[Classical.choice, Quot.sound, propext]` | **Complete `C(f) <= 6` on `n = 10, |S|=4, |U|=6`** |
| **Total** | **278** | **14,511** | Standard axioms only | `VERIFIED_EXACT: PASS` |

## New Theorems Closed in `Deg3CertN10S4U6.lean` (v3.0.0 → v4.0.0)

- `u6_no_disj_edges_has_zero_4` (**A1 complete**): reduces any 6-vertex graph without two disjoint edges to the formalized triangle or star Farkas certificates.
- `u6_a2_zero4_of_no_bridge` (**A2 `be=[]`, `[(0,2)]` complete**).
- `u6_a2_zero4_of_bridge_04` (**A2 `be=[(0,4)]` complete**, 8-eq Farkas cert + `-alt(1,2,3,4)`).
- `u6_disj_forces_has_zero_4` (**A2 complete**, all 12 off-block edges dispatched by involutions).
- `deg3_n10_S4_U6_disj_forces` (lifts `deg3_n9_S4_U5_disj_forces` + 7-variable `deg3_sensitivity6_isolation` + `deg3_sens6_weight2_one`).
- `deg3_cert_le_6_n10_S4_U6` (**Main Theorem**: every `f : {0,1}^10 -> {0,1}` with `deg_R(f) <= 3`, `f(0)=0`, `|S|=4`, `|U|=6` has a certificate of size `<= 6` at `0`).

## Open / Unformalized Boundaries (Stated Candidly)

1. **`n = 10, |S| <= 3, |U| >= 7` (`C(f) <= 6`)**: Not yet formalized in Lean 4. Unconstrained `u7` (`n=7, deg<=3, u(0)=u(e_i)=0`, no zero 4-subcube) returns `UNKNOWN` in OR-Tools SAT (10s timeout), while fixed graphs `3K2` and `3K2+e` are verified `INFEASIBLE`. A complete zero-`sorry` Lean proof requires full 7-vertex graph classification and LP/Farkas certificates.
2. **`D(f) <= 6` under `s(f) <= 5` on `n = 8, 9, 10`**: Not yet formalized as a general upper bound in Lean 4. The concrete witness `fWitness10` (`s<=5, C=6, D=6`) is verified in `Deg3CertN10.lean`.

## Verification Command

```bash
lake build && python3 verify.py
```
