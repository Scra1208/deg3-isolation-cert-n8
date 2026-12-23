# deg3-isolation-cert-n8 (v4.0.0)

Pure Lean 4 (`v4.36.0`, stdlib only, zero Mathlib) formalization of certificate complexity and isolation bounds for real-degree `<= 3` Boolean functions on `n = 8, 9, 10`.

## Verified Theorem Summary (278 Theorems, `VERIFIED_EXACT: PASS`)

- `Deg3Isolation.lean` (**102** theorems, byte-identical to `v1.0.0`): `s = 6` isolation theorem and core algebraic identities.
- `Deg3CertN8.lean` (**103** theorems, byte-identical to `v1.0.0`): `C(f) <= 6` on `n = 8`.
- `Deg3CertN9.lean` (**48** theorems): complete `C(f) <= 6` on `n = 9`.
- `Deg3CertN10.lean` (**6** theorems): `C(f) <= 7`, `|S|=5,|U|=5` `C(f) <= 6`, and `s <= 5` witness (`C=6, D=6`).
- `Deg3CertN10S4U6.lean` (**19** theorems): complete `deg3_cert_le_6_n10_S4_U6` (`C(f) <= 6` on `n = 10, |S| = 4, |U| = 6`).

All modules depend solely on standard Lean axioms `[Classical.choice, Quot.sound, propext]`, with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Open Boundaries

- `n = 10, |S| <= 3, |U| >= 7` (`C(f) <= 6` upper bound): unformalized (`3K2`, `3K2+e` verified `INFEASIBLE` in OR-Tools SAT; full 7-vertex graph classification remains open).
- `D(f) <= 6` under `s(f) <= 5` (`n = 8, 9, 10`): unformalized upper bound.

See `RELEASE_NOTES.md` for details. Run `lake build && python3 verify.py` to reproduce the full audit.
