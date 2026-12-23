import Deg3Isolation
import Deg3CertN9

/-!
# n = 10 Real-Degree <= 3 Boolean Functions: Partial Bounds & Tight Witness

This module formalizes in pure Lean 4 (stdlib only, zero Mathlib, zero `sorry`,
zero `native_decide`, standard axioms `[Classical.choice, Quot.sound, propext]` only):

1. `deg3_cert_le_7_n10`:
   Unconditional upper bound `C(f) <= 7` for EVERY real-degree `<= 3` Boolean function
   on `n = 10` variables (via restriction to `n = 9` and `deg3_cert_le_6_n9`).
2. `deg3_cert_le_6_n10_of_s6`:
   For `n = 10`, if `s(f, x0) >= 6` then `C(f, x0) <= 6` (direct corollary of
   `deg3_sensitivity6_cert_le_6`).
3. `deg3_cert_le_6_n10_S5_U5`:
   Zero-search algebraic proof that for `n = 10` at `0^10` with `|S| = 5` sensitive
   coordinates and `|U| = 5` insensitive coordinates, `C(f, 0^10) <= 6`.
4. `deg3_witness_s5_c6_d6_n10`:
   Explicit degree-3 Boolean function `fWitness10` (lifted from `fWitness7`) proving
   the tight lower bounds `C_3(n=10) >= 6` and `D_3(n=10) >= 6` even under `s(f) <= 5`.
-/

namespace Deg3CertN10

/-! ## Section 1: Unconditional `C(f) <= 7` and `s >= 6 => C <= 6` on `Fin 10` -/

/-- Unconditional upper bound `C(f) <= 7` on `Fin 10` via `deg3_cert_le_6_n9`. -/
theorem deg3_cert_le_7_n10 (f : (Fin 10 -> Bool) -> Bool)
    (hf : BoolHasDegLe 3 f) (x0 : Fin 10 -> Bool) :
    ∃ S : List (Fin 10), S.length <= 7 ∧ IsCertificate f x0 S := by
  let phi : Fin 10 -> SubstVal 9 := fun k =>
    if h : k.val < 9 then SubstVal.var ⟨k.val, h⟩
    else if x0 9 then SubstVal.constTrue else SubstVal.constFalse
  let g : (Fin 9 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hg : BoolHasDegLe 3 g := hasDegLe_subst phi hf
  let x0_9 : Fin 9 -> Bool := fun i => x0 ⟨i.val, by omega⟩
  rcases deg3_cert_le_6_n9 g hg x0_9 with ⟨S9, hlen9, hcert9⟩
  let S10 : List (Fin 10) := (9 : Fin 10) :: S9.map (fun i => ⟨i.val, by omega⟩)
  refine ⟨S10, ?_, ?_⟩
  · simp only [S10, List.length_cons, List.length_map]
    omega
  · intro y hy
    have hy9 : y 9 = x0 9 := hy 9 (List.mem_cons_self ..)
    let y9 : Fin 9 -> Bool := fun i => y ⟨i.val, by omega⟩
    have hagree9 : ∀ i ∈ S9, y9 i = x0_9 i := by
      intro i hi
      exact hy ⟨i.val, by omega⟩ (List.mem_cons_of_mem 9 (List.mem_map.mpr ⟨i, hi, rfl⟩))
    have hgy : g y9 = g x0_9 := hcert9 y9 hagree9
    have heq_y : (fun k => evalSubstVal (phi k) y9) = y := by
      funext k
      simp only [phi]
      split
      · rfl
      · rename_i hk
        have hk9 : k = 9 := Fin.ext (by omega)
        subst hk9
        cases hx9 : x0 9 <;> simp [evalSubstVal, hy9, hx9]
    have heq_x0 : (fun k => evalSubstVal (phi k) x0_9) = x0 := by
      funext k
      simp only [phi]
      split
      · rfl
      · rename_i hk
        have hk9 : k = 9 := Fin.ext (by omega)
        subst hk9
        cases hx9 : x0 9 <;> simp [evalSubstVal]
    dsimp only [g] at hgy
    rw [heq_y, heq_x0] at hgy
    exact hgy

/-- Corollary of Theorem 1 (`deg3_sensitivity6_cert_le_6`): on `Fin 10`,
    if `f` has sensitivity `>= 6` at `x0`, then `C(f, x) <= 6` for every `x`. -/
theorem deg3_cert_le_6_n10_of_s6 (f : (Fin 10 -> Bool) -> Bool)
    (x0 : Fin 10 -> Bool) (idx : Fin 6 -> Fin 10)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hsens : SensitiveCoords f x0 idx) (x : Fin 10 -> Bool) :
    ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f x S :=
  deg3_sensitivity6_cert_le_6 x0 idx hf hinj hsens x

/-! ## Section 2: Zero-Search Algebraic Proof of `C(f, 0^10) <= 6` for `|S| = 5, |U| = 5` -/

private def mk4 (b0 b1 b2 b3 : Bool) : Fin 4 -> Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

/-- Explicit 16-point alternating sum identity for a degree-`<= 3` Boolean function on `Fin 4`. -/
private theorem deg3_alt_sum_4_explicit {g : (Fin 4 -> Bool) -> Bool} (hg : BoolHasDegLe 3 g) :
    boolToInt (g (mk4 false false false false))
    - (boolToInt (g (mk4 true false false false)) + boolToInt (g (mk4 false true false false))
       + boolToInt (g (mk4 false false true false)) + boolToInt (g (mk4 false false false true)))
    + (boolToInt (g (mk4 true true false false)) + boolToInt (g (mk4 true false true false))
       + boolToInt (g (mk4 true false false true)) + boolToInt (g (mk4 false true true false))
       + boolToInt (g (mk4 false true false true)) + boolToInt (g (mk4 false false true true)))
    - (boolToInt (g (mk4 true true true false)) + boolToInt (g (mk4 true true false true))
       + boolToInt (g (mk4 true false true true)) + boolToInt (g (mk4 false true true true)))
    + boolToInt (g (mk4 true true true true)) = 0 := by
  have h := deg3_alt_sum_4 hg
  have hcongr : ∀ (a b c d : Bool) (y : Fin 4 -> Bool),
      y 0 = a -> y 1 = b -> y 2 = c -> y 3 = d ->
      boolToInt (g y) = boolToInt (g (mk4 a b c d)) := by
    intro a b c d y h0 h1 h2 h3
    have hy : y = mk4 a b c d := by
      funext i
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
      | ⟨3, _⟩ => exact h3
    rw [hy]
  have hc4 : ∀ (b0 b1 b2 b3 : Bool),
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (fun i : Fin 0 => Fin.elim0 i)))) = mk4 b0 b1 b2 b3 := by
    intro b0 b1 b2 b3; funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  simp only [sumLevel] at h
  simp only [hc4] at h
  omega

/-- Embedding 4 coordinates `a, b, c, d : Fin 10`, with optional 5th coordinate fixed to `true`. -/
private def embed4 (a b c d : Fin 10) (extra : Option (Fin 10)) (y : Fin 4 -> Bool) : Fin 10 -> Bool :=
  fun k =>
    if k = a then y 0
    else if k = b then y 1
    else if k = c then y 2
    else if k = d then y 3
    else match extra with
      | some e => decide (k = e)
      | none => false

private theorem embed4_deg_le_3 {f : (Fin 10 -> Bool) -> Bool} (hf : BoolHasDegLe 3 f)
    (a b c d : Fin 10) (extra : Option (Fin 10)) :
    BoolHasDegLe 3 (fun y : Fin 4 -> Bool => f (embed4 a b c d extra y)) := by
  let phi : Fin 10 -> SubstVal 4 := fun k =>
    if k = a then SubstVal.var 0
    else if k = b then SubstVal.var 1
    else if k = c then SubstVal.var 2
    else if k = d then SubstVal.var 3
    else match extra with
      | some e => if k = e then SubstVal.constTrue else SubstVal.constFalse
      | none => SubstVal.constFalse
  have hsub := hasDegLe_subst phi hf
  refine hasDegLe_congr hsub (fun y => ?_)
  show boolToInt (f (fun k => evalSubstVal (phi k) y)) = boolToInt (f (embed4 a b c d extra y))
  congr 2; funext k
  dsimp only [phi, embed4]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · cases extra with
          | none => rfl
          | some e =>
            by_cases hke : k = e <;> simp [hke, evalSubstVal]

private theorem embed4_none_0000 {a b c d : Fin 10} :
    embed4 a b c d none (mk4 false false false false) = (fun _ => false) := by
  funext k; dsimp only [embed4, mk4]
  repeat (first | rfl | split)

private theorem embed4_none_1000 {a b c d : Fin 10} :
    embed4 a b c d none (mk4 true false false false) = unitVec 10 a := by
  funext k; dsimp only [embed4, mk4, unitVec]
  by_cases hka : k = a
  · subst hka; simp
  · simp only [hka, ↓reduceIte, decide_false]
    repeat (first | rfl | split)

private theorem embed4_none_0100 {a b c d : Fin 10} (hab : a ≠ b) :
    embed4 a b c d none (mk4 false true false false) = unitVec 10 b := by
  funext k; dsimp only [embed4, mk4, unitVec]
  by_cases hkb : k = b
  · subst hkb; simp [Ne.symm hab]
  · simp only [hkb, decide_false, ↓reduceIte]
    repeat (first | rfl | split)

private theorem embed4_none_0010 {a b c d : Fin 10} (hac : a ≠ c) (hbc : b ≠ c) :
    embed4 a b c d none (mk4 false false true false) = unitVec 10 c := by
  funext k; dsimp only [embed4, mk4, unitVec]
  by_cases hkc : k = c
  · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
  · simp only [hkc, decide_false, ↓reduceIte]
    repeat (first | rfl | split)

private theorem embed4_none_0001 {a b c d : Fin 10} (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 false false false true) = unitVec 10 d := by
  funext k; dsimp only [embed4, mk4, unitVec]
  by_cases hkd : k = d
  · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  · simp only [hkd, decide_false, ↓reduceIte]
    repeat (first | rfl | split)

private theorem embed4_none_1100 {a b c d : Fin 10} (hab : a ≠ b) :
    embed4 a b c d none (mk4 true true false false) = pairVec 10 a b := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · simp only [hka, hkb, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_1010 {a b c d : Fin 10} (hac : a ≠ c) (hbc : b ≠ c) :
    embed4 a b c d none (mk4 true false true false) = pairVec 10 a c := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · simp only [hka, hkc, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_1001 {a b c d : Fin 10} (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 true false false true) = pairVec 10 a d := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkd : k = d
    · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    · simp only [hka, hkd, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_0110 {a b c d : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    embed4 a b c d none (mk4 false true true false) = pairVec 10 b c := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hkb : k = b
  · subst hkb; simp [Ne.symm hab]
  · by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · simp only [hkb, hkc, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_0101 {a b c d : Fin 10}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 false true false true) = pairVec 10 b d := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hkb : k = b
  · subst hkb; simp [Ne.symm hab]
  · by_cases hkd : k = d
    · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    · simp only [hkb, hkd, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_0011 {a b c d : Fin 10}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 false false true true) = pairVec 10 c d := by
  funext k; dsimp only [embed4, mk4, pairVec]
  by_cases hkc : k = c
  · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
  · by_cases hkd : k = d
    · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    · simp only [hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
      repeat (first | rfl | split)

private theorem embed4_none_1110 {a b c d : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    embed4 a b c d none (mk4 true true true false) = tripleVec 10 a b c := by
  funext k; dsimp only [embed4, mk4, tripleVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · by_cases hkc : k = c
      · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
      · simp only [hka, hkb, hkc, ↓reduceIte, decide_false, Bool.or_false]
        split <;> rfl

private theorem embed4_none_1101 {a b c d : Fin 10}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 true true false true) = tripleVec 10 a b d := by
  funext k; dsimp only [embed4, mk4, tripleVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · by_cases hkd : k = d
      · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
      · simp only [hka, hkb, hkd, ↓reduceIte, decide_false, Bool.or_false]
        split <;> rfl

private theorem embed4_none_1011 {a b c d : Fin 10}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 true false true true) = tripleVec 10 a c d := by
  funext k; dsimp only [embed4, mk4, tripleVec]
  by_cases hka : k = a
  · subst hka; simp
  · by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · by_cases hkd : k = d
      · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
      · simp only [hka, hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
        split <;> rfl

private theorem embed4_none_0111 {a b c d : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    embed4 a b c d none (mk4 false true true true) = tripleVec 10 b c d := by
  funext k; dsimp only [embed4, mk4, tripleVec]
  by_cases hkb : k = b
  · subst hkb; simp [Ne.symm hab]
  · by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · by_cases hkd : k = d
      · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
      · simp only [hkb, hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
        split <;> rfl

private theorem pairVec_symm_10 (x y : Fin 10) : pairVec 10 x y = pairVec 10 y x := by
  funext k; simp only [pairVec, Bool.or_comm]

private theorem tripleVec_perm_10 (x y z x' y' z' : Fin 10)
    (hiff : ∀ k, (k = x ∨ k = y ∨ k = z) ↔ (k = x' ∨ k = y' ∨ k = z')) :
    tripleVec 10 x y z = tripleVec 10 x' y' z' := by
  funext k; simp only [tripleVec]
  by_cases hL : k = x ∨ k = y ∨ k = z
  · have hR := (hiff k).mp hL
    rcases hL with rfl | rfl | rfl <;> rcases hR with h | h | h <;> simp [h]
  · have hR : ¬(k = x' ∨ k = y' ∨ k = z') := fun h => hL ((hiff k).mpr h)
    have hx : k ≠ x := fun h => hL (Or.inl h)
    have hy : k ≠ y := fun h => hL (Or.inr (Or.inl h))
    have hz : k ≠ z := fun h => hL (Or.inr (Or.inr h))
    have hx' : k ≠ x' := fun h => hR (Or.inl h)
    have hy' : k ≠ y' := fun h => hR (Or.inr (Or.inl h))
    have hz' : k ≠ z' := fun h => hR (Or.inr (Or.inr h))
    simp [hx, hy, hz, hx', hy', hz']

/-- If `f` is `false` on `0`, all singletons, all pairs, and all triples of 4 distinct
    insensitive coordinates `{a, b, c, d} = {5..9} \ {v}`, then `[0, 1, 2, 3, 4, v]`
    is a size-6 certificate for `f` at `0^10`. -/
private theorem cert_le_6_of_zero_quad_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    {v a b c d : Fin 10}
    (hcover : ∀ k : Fin 10, k.val ≥ 5 -> k = v ∨ k = a ∨ k = b ∨ k = c ∨ k = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : f (unitVec 10 a) = false) (hb : f (unitVec 10 b) = false)
    (hc : f (unitVec 10 c) = false) (hd : f (unitVec 10 d) = false)
    (hab0 : f (pairVec 10 a b) = false) (hac0 : f (pairVec 10 a c) = false)
    (had0 : f (pairVec 10 a d) = false) (hbc0 : f (pairVec 10 b c) = false)
    (hbd0 : f (pairVec 10 b d) = false) (hcd0 : f (pairVec 10 c d) = false)
    (habc0 : f (tripleVec 10 a b c) = false) (habd0 : f (tripleVec 10 a b d) = false)
    (hacd0 : f (tripleVec 10 a c d) = false) (hbcd0 : f (tripleVec 10 b c d) = false) :
    ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  let g : (Fin 4 -> Bool) -> Bool := fun y => f (embed4 a b c d none y)
  have hg : BoolHasDegLe 3 g := embed4_deg_le_3 hf a b c d none
  have halt := deg3_alt_sum_4_explicit hg
  dsimp only [g] at halt
  rw [embed4_none_0000, embed4_none_1000, embed4_none_0100 hab, embed4_none_0010 hac hbc,
      embed4_none_0001 had hbd hcd, embed4_none_1100 hab, embed4_none_1010 hac hbc,
      embed4_none_1001 had hbd hcd, embed4_none_0110 hab hac hbc, embed4_none_0101 hab had hbd hcd,
      embed4_none_0011 hac had hbc hbd hcd, embed4_none_1110 hab hac hbc,
      embed4_none_1101 hab had hbd hcd, embed4_none_1011 hac had hbc hbd hcd,
      embed4_none_0111 hab hac had hbc hbd hcd] at halt
  rw [hf0, ha, hb, hc, hd, hab0, hac0, had0, hbc0, hbd0, hcd0, habc0, habd0, hacd0, hbcd0] at halt
  have h1111 : f (embed4 a b c d none (mk4 true true true true)) = false := by
    cases hv : f (embed4 a b c d none (mk4 true true true true)) with
    | false => rfl
    | true => rw [hv] at halt; simp [boolToInt] at halt
  refine ⟨[0, 1, 2, 3, 4, v], by simp, ?_⟩
  intro x hx
  rw [hf0]
  have hx0 : x 0 = false := hx 0 (by simp)
  have hx1 : x 1 = false := hx 1 (by simp)
  have hx2 : x 2 = false := hx 2 (by simp)
  have hx3 : x 3 = false := hx 3 (by simp)
  have hx4 : x 4 = false := hx 4 (by simp)
  have hxv : x v = false := hx v (by simp)
  have hxeq : x = embed4 a b c d none (mk4 (x a) (x b) (x c) (x d)) := by
    funext k
    dsimp only [embed4, mk4]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · by_cases hkc : k = c
        · subst hkc; simp [hka, hkb]
        · by_cases hkd : k = d
          · subst hkd; simp [hka, hkb, hkc]
          · simp only [hka, hkb, hkc, hkd, ↓reduceIte]
            by_cases hk5 : k.val ≥ 5
            · rcases hcover k hk5 with rfl | rfl | rfl | rfl | rfl
              · exact hxv
              · exact absurd rfl hka
              · exact absurd rfl hkb
              · exact absurd rfl hkc
              · exact absurd rfl hkd
            · match k with
              | ⟨0, _⟩ => exact hx0
              | ⟨1, _⟩ => exact hx1
              | ⟨2, _⟩ => exact hx2
              | ⟨3, _⟩ => exact hx3
              | ⟨4, _⟩ => exact hx4
              | ⟨n + 5, _⟩ => exact False.elim (hk5 (Nat.le_add_left 5 n))
  rw [hxeq]
  cases x a <;> cases x b <;> cases x c <;> cases x d
  · rw [embed4_none_0000]; exact hf0
  · rw [embed4_none_0001 had hbd hcd]; exact hd
  · rw [embed4_none_0010 hac hbc]; exact hc
  · rw [embed4_none_0011 hac had hbc hbd hcd]; exact hcd0
  · rw [embed4_none_0100 hab]; exact hb
  · rw [embed4_none_0101 hab had hbd hcd]; exact hbd0
  · rw [embed4_none_0110 hab hac hbc]; exact hbc0
  · rw [embed4_none_0111 hab hac had hbc hbd hcd]; exact hbcd0
  · rw [embed4_none_1000]; exact ha
  · rw [embed4_none_1001 had hbd hcd]; exact had0
  · rw [embed4_none_1010 hac hbc]; exact hac0
  · rw [embed4_none_1011 hac had hbc hbd hcd]; exact hacd0
  · rw [embed4_none_1100 hab]; exact hab0
  · rw [embed4_none_1101 hab had hbd hcd]; exact habd0
  · rw [embed4_none_1110 hab hac hbc]; exact habc0
  · exact h1111

/-- Edge isolation on `Fin 10`: collapsing `{a, b}` when `f(pairVec 10 a b) = true` yields
    sensitivity 6 on `Fin 9`, so `deg3_sensitivity6_isolation` forces `f = false` when
    `x 0..4 = false, x a = x b = false` and `f = true` when `x 0..4 = false, x a = x b = true`. -/
private theorem edge_iso_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    {a b : Fin 10} (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hab : a ≠ b)
    (hedge : f (pairVec 10 a b) = true) :
    (∀ x : Fin 10 -> Bool,
      (∀ i : Fin 5, x ⟨i.val, by omega⟩ = false) -> x a = false -> x b = false -> f x = false) ∧
    (∀ x : Fin 10 -> Bool,
      (∀ i : Fin 5, x ⟨i.val, by omega⟩ = false) -> x a = true -> x b = true -> f x = true) := by
  let rest : List (Fin 10) := (List.finRange 10).filter (fun k => decide (k.val ≥ 5 ∧ k ≠ a ∧ k ≠ b))
  let phi : Fin 10 -> SubstVal 9 := fun k =>
    if h : k.val < 5 then SubstVal.var ⟨k.val, by omega⟩
    else if k = a ∨ k = b then SubstVal.var 5
    else match rest.idxOf? k with
      | some idx => if hidx : idx < 3 then SubstVal.var ⟨6 + idx, by omega⟩ else SubstVal.constFalse
      | none => SubstVal.constFalse
  let g : (Fin 9 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hg : BoolHasDegLe 3 g := hasDegLe_subst phi hf
  have hphi_zero : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]
    split
    · rfl
    · split
      · rfl
      · cases rest.idxOf? k with
        | none => rfl
        | some idx => dsimp only; split <;> rfl
  have hg0 : g (fun _ => false) = false := by
    dsimp only [g]; rw [hphi_zero]; exact hf0
  have hsens : SensitiveCoords g (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩) := by
    intro j
    rw [hg0]
    have hflip : flipBit (fun _ : Fin 9 => false) ⟨j.val, by omega⟩ = unitVec 9 ⟨j.val, by omega⟩ := by
      funext m; simp only [flipBit, unitVec]; by_cases hm : m = ⟨j.val, by omega⟩ <;> simp [hm]
    rw [hflip]
    by_cases hj5 : j.val < 5
    · have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨j.val, by omega⟩)) =
          unitVec 10 ⟨j.val, by omega⟩ := by
        funext k; dsimp only [phi, unitVec]
        split
        · simp only [evalSubstVal]
          by_cases hkj : k.val = j.val
          · have h2 : k = ⟨j.val, by omega⟩ := Fin.ext hkj
            simp [unitVec, h2]
          · have h2 : k ≠ ⟨j.val, by omega⟩ := fun h => hkj (congrArg Fin.val h)
            have hne9 : (⟨k.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => hkj (congrArg Fin.val h)
            simp [unitVec, h2, hne9]
        · rename_i hk5
          have hne : k ≠ ⟨j.val, by omega⟩ := fun h => hk5 (by have := congrArg Fin.val h; dsimp at this; omega)
          rw [show (decide (k = ⟨j.val, by omega⟩)) = false by simp [hne]]
          split
          · simp only [evalSubstVal]
            have h5j : (5 : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [unitVec, h5j]
          · cases rest.idxOf? k with
            | none => rfl
            | some idx =>
              dsimp only
              split
              · rename_i hidx
                simp only [evalSubstVal, unitVec]
                have h6j : (⟨6 + idx, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                exact decide_eq_false h6j
              · rfl
      dsimp only [g]; rw [heq, hs ⟨j.val, hj5⟩]; decide
    · have hj_eq : j.val = 5 := by omega
      have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨j.val, by omega⟩)) = pairVec 10 a b := by
        funext k; dsimp only [phi, unitVec, pairVec]
        split
        · simp only [evalSubstVal]
          have hka : k ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hkb : k ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hkj : (⟨k.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [unitVec, hka, hkb, hkj]
        · split
          · rename_i hkab
            simp only [evalSubstVal]
            have h5j : (5 : Fin 9) = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rcases hkab with rfl | rfl <;> simp [unitVec, h5j]
          · rename_i hkab
            have hka : k ≠ a := fun h => hkab (Or.inl h)
            have hkb : k ≠ b := fun h => hkab (Or.inr h)
            rw [show (decide (k = a) || decide (k = b)) = false by simp [hka, hkb]]
            cases rest.idxOf? k with
            | none => rfl
            | some idx =>
              dsimp only
              split
              · rename_i hidx
                simp only [evalSubstVal, unitVec]
                have h6j : (⟨6 + idx, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                exact decide_eq_false h6j
              · rfl
      dsimp only [g]; rw [heq, hedge]; decide
  have hinj : Function.Injective (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 9)) :=
    fun i j hij => Fin.ext (congrArg (Fin.val : Fin 9 -> Nat) hij)
  have hiso := deg3_sensitivity6_isolation (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩)
    hg hinj hsens
  have hrest_len : rest.length = 3 := by
    have h5 : ((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).length = 5 := by decide
    have hsplit : ((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).length =
        rest.length +
        (((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).filter
          (fun k => decide (k = a ∨ k = b))).length := by
      have h1 : rest = ((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).filter
          (fun k => !(decide (k = a ∨ k = b))) := by
        simp only [rest, List.filter_filter]
        congr 1; funext k
        by_cases h5k : k.val ≥ 5 <;> by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [h5k, hka, hkb]
      rw [h1]
      have hfc := filter_compl_length (fun k => decide (k = a ∨ k = b))
        ((List.finRange 10).filter (fun k => decide (k.val ≥ 5)))
      rw [← hfc, Nat.add_comm]
    have hab_len : (((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).filter
        (fun k => decide (k = a ∨ k = b))).length = 2 := by
      let L := ((List.finRange 10).filter (fun k => decide (k.val ≥ 5))).filter
        (fun k => decide (k = a ∨ k = b))
      have hndL : L.Nodup := nodup_filter _ _ (nodup_filter _ _ (List.nodup_finRange 10))
      have hmemL : ∀ k : Fin 10, k ∈ L ↔ k = a ∨ k = b := by
        intro k
        simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · intro h; rcases h with rfl | rfl
          · exact ⟨ha5, Or.inl rfl⟩
          · exact ⟨hb5, Or.inr rfl⟩
      have hge2 : 2 ≤ L.length := by
        have hma : a ∈ L := (hmemL a).mpr (Or.inl rfl)
        have hmb : b ∈ L := (hmemL b).mpr (Or.inr rfl)
        have hmb' : b ∈ L.erase a := (List.mem_erase_of_ne (Ne.symm hab)).mpr hmb
        have hpos1 : 0 < L.length := List.length_pos_of_mem hma
        have hpos2 : 0 < (L.erase a).length := List.length_pos_of_mem hmb'
        rw [List.length_erase_of_mem hma] at hpos2
        omega
      have hle2 : L.length ≤ 2 := by
        have hsub : ∀ {M : List (Fin 10)}, M.Nodup -> (∀ k ∈ M, k = a ∨ k = b) -> M.length ≤ 2 := by
          intro M hM hall
          cases M with
          | nil => simp
          | cons x1 M1 =>
            cases M1 with
            | nil => simp
            | cons x2 M2 =>
              cases M2 with
              | nil => simp
              | cons x3 M3 =>
                exfalso
                have hx1 := hall x1 (by simp)
                have hx2 := hall x2 (by simp)
                have hx3 := hall x3 (by simp)
                have h12 : x1 ≠ x2 := by
                  intro h; rw [List.nodup_cons] at hM; exact hM.1 (by simp [h])
                have h13 : x1 ≠ x3 := by
                  intro h; rw [List.nodup_cons] at hM; exact hM.1 (by simp [h])
                have h23 : x2 ≠ x3 := by
                  intro h; rw [List.nodup_cons] at hM; have hM1 := hM.2
                  rw [List.nodup_cons] at hM1; exact hM1.1 (by simp [h])
                rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> rcases hx3 with rfl | rfl <;>
                  first | exact h12 rfl | exact h13 rfl | exact h23 rfl
        exact hsub hndL (fun k hk => (hmemL k).mp hk)
      exact Nat.le_antisymm hle2 hge2
    rw [h5, hab_len] at hsplit
    omega
  have hrealize : ∀ (x : Fin 10 -> Bool), x a = x b ->
      ∃ y : Fin 9 -> Bool,
        (∀ i : Fin 5, y ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩) ∧
        y 5 = x a ∧
        (fun k => evalSubstVal (phi k) y) = x := by
    intro x hxab
    let y : Fin 9 -> Bool := fun j =>
      if h5 : j.val < 5 then x ⟨j.val, by omega⟩
      else if j.val = 5 then x a
      else x (rest[j.val - 6]'(by omega))
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i; simp [y, i.isLt]
    · dsimp only [y]; rfl
    · funext k; dsimp only [phi]
      split
      · rename_i hk5; simp [evalSubstVal, y, hk5]
      · rename_i hk5
        split
        · rename_i hkab
          simp only [evalSubstVal, y]
          rcases hkab with rfl | rfl
          · rfl
          · exact hxab
        · rename_i hkab
          have hka : k ≠ a := fun h => hkab (Or.inl h)
          have hkb : k ≠ b := fun h => hkab (Or.inr h)
          have hmem : k ∈ rest := by
            simp only [rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨by omega, hka, hkb⟩
          have hidx_eq : ∃ idx, rest.idxOf? k = some idx ∧ ∃ (hidx : idx < 3), rest[idx]'(hrest_len ▸ hidx) = k := by
            cases hq : rest.idxOf? k with
            | none =>
              exfalso
              exact (List.idxOf?_eq_none_iff.mp hq) hmem
            | some idx =>
              have hspec := List.idxOf?_eq_some_iff.mp hq
              rcases hspec with ⟨hlt, hget, _⟩
              exact ⟨idx, rfl, hrest_len ▸ hlt, hget⟩
          rcases hidx_eq with ⟨idx, hq, hlt, hget⟩
          rw [hq]
          simp only [hlt, ↓reduceDIte, evalSubstVal, y]
          have hnot5 : ¬ (6 + idx < 5) := by omega
          have hne5 : ¬ (6 + idx = 5) := by omega
          simp only [hnot5, hne5, ↓reduceDIte, ↓reduceIte]
          have hsub : 6 + idx - 6 = idx := by omega
          simp only [hsub]
          exact congrArg x hget
  constructor
  · intro x hx0 hxa hxb
    rcases hrealize x (by rw [hxa, hxb]) with ⟨y, hy0, hy5, hyeq⟩
    have hgy : g y = g (fun _ => false) := hiso y (fun _ => false) (fun j => by
      by_cases hj5 : j.val < 5
      · rw [hy0 ⟨j.val, hj5⟩, hx0 ⟨j.val, hj5⟩]
      · have hj_eq : j.val = 5 := by omega
        have h5 : (⟨j.val, by omega⟩ : Fin 9) = 5 := Fin.ext hj_eq
        rw [h5, hy5, hxa])
    dsimp only [g] at hgy
    rw [hyeq, hphi_zero, hf0] at hgy
    exact hgy
  · intro x hx0 hxa hxb
    rcases hrealize x (by rw [hxa, hxb]) with ⟨y, hy0, hy5, hyeq⟩
    have hgy : g y = g (unitVec 9 5) := hiso y (unitVec 9 5) (fun j => by
      by_cases hj5 : j.val < 5
      · rw [hy0 ⟨j.val, hj5⟩, hx0 ⟨j.val, hj5⟩]
        simp only [unitVec]
        have hne : (⟨j.val, by omega⟩ : Fin 9) ≠ 5 := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      · have hj_eq : j.val = 5 := by omega
        have h5 : (⟨j.val, by omega⟩ : Fin 9) = 5 := Fin.ext hj_eq
        rw [h5, hy5, hxa]; simp [unitVec])
    have hg5 : g (unitVec 9 5) = true := by
      have h5 : g (flipBit (fun _ : Fin 9 => false) 5) ≠ false := by
        have := hsens 5; rw [hg0] at this; exact this
      have hflip5 : flipBit (fun _ : Fin 9 => false) 5 = unitVec 9 5 := by
        funext m; simp only [flipBit, unitVec]; by_cases hm : m = 5 <;> simp [hm]
      rw [hflip5] at h5
      cases hv : g (unitVec 9 5) with
      | true => rfl
      | false => rw [hv] at h5; exact absurd rfl h5
    dsimp only [g] at hgy
    rw [hyeq] at hgy
    exact hgy.trans hg5

/-- Restricting `f` to `0..4` and 4 distinct insensitive coordinates `a, b, c, d >= 5`
    cannot have every 3-subset of `{a,b,c,d}` non-zero, by `deg3_n9_case_S5_U4_canonical`. -/
private theorem no_all_nonzero_quad_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    {a b c d : Fin 10}
    (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hc5 : c.val ≥ 5) (hd5 : d.val ≥ 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : f (pairVec 10 a b) = true ∨ f (pairVec 10 a c) = true ∨
          f (pairVec 10 b c) = true ∨ f (tripleVec 10 a b c) = true)
    (h2 : f (pairVec 10 a b) = true ∨ f (pairVec 10 a d) = true ∨
          f (pairVec 10 b d) = true ∨ f (tripleVec 10 a b d) = true)
    (h3 : f (pairVec 10 a c) = true ∨ f (pairVec 10 a d) = true ∨
          f (pairVec 10 c d) = true ∨ f (tripleVec 10 a c d) = true)
    (h4 : f (pairVec 10 b c) = true ∨ f (pairVec 10 b d) = true ∨
          f (pairVec 10 c d) = true ∨ f (tripleVec 10 b c d) = true) : False := by
  let phi : Fin 10 -> SubstVal 9 := fun k =>
    if h : k.val < 5 then SubstVal.var ⟨k.val, by omega⟩
    else if k = a then SubstVal.var 5
    else if k = b then SubstVal.var 6
    else if k = c then SubstVal.var 7
    else if k = d then SubstVal.var 8
    else SubstVal.constFalse
  let F : (Fin 9 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hF_deg : BoolHasDegLe 3 F := hasDegLe_subst phi hf
  have hphi_zero : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]
    repeat (first | rfl | split)
  have hF0 : F (fun _ => false) = false := by dsimp only [F]; rw [hphi_zero]; exact hf0
  let mapU : Fin 4 -> Fin 10
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hmapU_ge5 : ∀ i : Fin 4, (mapU i).val ≥ 5 := fun i => by
    match i with | ⟨0, _⟩ => exact ha5 | ⟨1, _⟩ => exact hb5 | ⟨2, _⟩ => exact hc5 | ⟨3, _⟩ => exact hd5
  have hmapU_inj : Function.Injective mapU := fun i j hij => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij hab | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij hac
    | ⟨0, _⟩, ⟨3, _⟩ => exact absurd hij had | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Ne.symm hab)
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij hbc | ⟨1, _⟩, ⟨3, _⟩ => exact absurd hij hbd
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij (Ne.symm hac) | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij (Ne.symm hbc)
    | ⟨2, _⟩, ⟨3, _⟩ => exact absurd hij hcd | ⟨3, _⟩, ⟨0, _⟩ => exact absurd hij (Ne.symm had)
    | ⟨3, _⟩, ⟨1, _⟩ => exact absurd hij (Ne.symm hbd) | ⟨3, _⟩, ⟨2, _⟩ => exact absurd hij (Ne.symm hcd)
  have hphi_S : ∀ i : Fin 5,
      (fun k => evalSubstVal (phi k) (unitVec 9 ⟨i.val, by omega⟩)) = unitVec 10 ⟨i.val, by omega⟩ := by
    intro i; funext k; dsimp only [phi, unitVec]
    split
    · simp only [evalSubstVal]
      by_cases hki : k.val = i.val
      · have h2 : k = ⟨i.val, by omega⟩ := Fin.ext hki
        simp [unitVec, h2]
      · have h1 : (⟨k.val, by omega⟩ : Fin 9) ≠ ⟨i.val, by omega⟩ := fun h => hki (congrArg Fin.val h)
        have h2 : k ≠ ⟨i.val, by omega⟩ := fun h => hki (congrArg Fin.val h)
        simp [unitVec, h1, h2]
    · rename_i hk5
      have hne : k ≠ ⟨i.val, by omega⟩ := fun h => hk5 (by have := congrArg Fin.val h; dsimp at this; omega)
      simp only [hne, decide_false]
      have h5 : (5 : Fin 9) ≠ ⟨i.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h6 : (6 : Fin 9) ≠ ⟨i.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h7 : (7 : Fin 9) ≠ ⟨i.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h8 : (8 : Fin 9) ≠ ⟨i.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      split
      · simp [evalSubstVal, unitVec, h5]
      · split
        · simp [evalSubstVal, unitVec, h6]
        · split
          · simp [evalSubstVal, unitVec, h7]
          · split
            · simp [evalSubstVal, unitVec, h8]
            · rfl
  have hphi_U_eval : ∀ (y : Fin 9 -> Bool), (∀ i : Fin 5, y ⟨i.val, by omega⟩ = false) ->
      ∀ (k : Fin 10), evalSubstVal (phi k) y =
        if k = a then y 5 else if k = b then y 6 else if k = c then y 7 else if k = d then y 8 else false := by
    intro y hy0 k; dsimp only [phi]
    split
    · rename_i hk5
      have hka : k ≠ a := fun h => by have := congrArg Fin.val h; omega
      have hkb : k ≠ b := fun h => by have := congrArg Fin.val h; omega
      have hkc : k ≠ c := fun h => by have := congrArg Fin.val h; omega
      have hkd : k ≠ d := fun h => by have := congrArg Fin.val h; omega
      simp only [evalSubstVal, hka, hkb, hkc, hkd, ↓reduceIte]
      exact hy0 ⟨k.val, hk5⟩
    · by_cases hka : k = a
      · subst hka; simp [evalSubstVal]
      · by_cases hkb : k = b
        · subst hkb; simp [Ne.symm hab, evalSubstVal]
        · by_cases hkc : k = c
          · subst hkc; simp [Ne.symm hac, Ne.symm hbc, evalSubstVal]
          · by_cases hkd : k = d
            · subst hkd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, evalSubstVal]
            · simp [hka, hkb, hkc, hkd, evalSubstVal]
  have hphi_U1 : ∀ i : Fin 4,
      (fun k => evalSubstVal (phi k) (unitVec 9 ⟨5 + i.val, by omega⟩)) = unitVec 10 (mapU i) := by
    intro i; funext k
    rw [hphi_U_eval _ (fun m => by
      simp only [unitVec]
      have hne : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + i.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hne])]
    match i with
    | ⟨0, _⟩ =>
      by_cases hka : k = a
      · subst hka; simp [mapU, unitVec]
      · by_cases hkb : k = b
        · subst hkb; simp [mapU, unitVec, hka]
        · by_cases hkc : k = c
          · subst hkc; simp [mapU, unitVec, hka, hkb]
          · by_cases hkd : k = d
            · subst hkd; simp [mapU, unitVec, hka, hkb, hkc]
            · simp [mapU, unitVec, hka, hkb, hkc, hkd]
    | ⟨1, _⟩ =>
      by_cases hka : k = a
      · subst hka; simp [mapU, unitVec, hab]
      · by_cases hkb : k = b
        · subst hkb; simp [mapU, unitVec, hka]
        · by_cases hkc : k = c
          · subst hkc; simp [mapU, unitVec, hka, hkb]
          · by_cases hkd : k = d
            · subst hkd; simp [mapU, unitVec, hka, hkb, hkc]
            · simp [mapU, unitVec, hka, hkb, hkc, hkd]
    | ⟨2, _⟩ =>
      by_cases hka : k = a
      · subst hka; simp [mapU, unitVec, hac]
      · by_cases hkb : k = b
        · subst hkb; simp [mapU, unitVec, hka, hbc]
        · by_cases hkc : k = c
          · subst hkc; simp [mapU, unitVec, hka, hkb]
          · by_cases hkd : k = d
            · subst hkd; simp [mapU, unitVec, hka, hkb, hkc]
            · simp [mapU, unitVec, hka, hkb, hkc, hkd]
    | ⟨3, _⟩ =>
      by_cases hka : k = a
      · subst hka; simp [mapU, unitVec, had]
      · by_cases hkb : k = b
        · subst hkb; simp [mapU, unitVec, hka, hbd]
        · by_cases hkc : k = c
          · subst hkc; simp [mapU, unitVec, hka, hkb, hcd]
          · by_cases hkd : k = d
            · subst hkd; simp [mapU, unitVec, hka, hkb, hkc]
            · simp [mapU, unitVec, hka, hkb, hkc, hkd]
  have hphi_pair : ∀ (i j : Fin 4),
      (fun k => evalSubstVal (phi k) (pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩)) =
      pairVec 10 (mapU i) (mapU j) := by
    intro i j; funext k
    rw [hphi_U_eval _ (fun m => by
      simp only [pairVec]
      have h1' : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + i.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2' : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + j.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1', h2'])]
    have hEq : ∀ (t : Fin 4),
        pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + t.val, by omega⟩ =
        (decide (t = i) || decide (t = j)) := by
      intro t; simp only [pairVec]
      have hi : ((⟨5 + t.val, by omega⟩ : Fin 9) = ⟨5 + i.val, by omega⟩) ↔ t = i :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h => by subst h; rfl⟩
      have hj : ((⟨5 + t.val, by omega⟩ : Fin 9) = ⟨5 + j.val, by omega⟩) ↔ t = j :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h => by subst h; rfl⟩
      simp [hi, hj]
    by_cases hka : k = a
    · subst hka; simp only [↓reduceIte, pairVec]
      have h0 : pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ 5 = (decide ((0 : Fin 4) = i) || decide ((0 : Fin 4) = j)) := hEq 0
      simp only [pairVec] at h0; rw [h0]
      have ha_eq : ∀ t : Fin 4, (k = mapU t) ↔ (0 : Fin 4) = t := fun t =>
        ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
      simp [ha_eq]
    · by_cases hkb : k = b
      · subst hkb; simp only [hka, ↓reduceIte, pairVec]
        have h1' : pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ 6 = (decide ((1 : Fin 4) = i) || decide ((1 : Fin 4) = j)) := hEq 1
        simp only [pairVec] at h1'; rw [h1']
        have hb_eq : ∀ t : Fin 4, (k = mapU t) ↔ (1 : Fin 4) = t := fun t =>
          ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
        simp [hb_eq]
      · by_cases hkc : k = c
        · subst hkc; simp only [hka, hkb, ↓reduceIte, pairVec]
          have h2' : pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ 7 = (decide ((2 : Fin 4) = i) || decide ((2 : Fin 4) = j)) := hEq 2
          simp only [pairVec] at h2'; rw [h2']
          have hc_eq : ∀ t : Fin 4, (k = mapU t) ↔ (2 : Fin 4) = t := fun t =>
            ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
          simp [hc_eq]
        · by_cases hkd : k = d
          · subst hkd; simp only [hka, hkb, hkc, ↓reduceIte, pairVec]
            have h3' : pairVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ 8 = (decide ((3 : Fin 4) = i) || decide ((3 : Fin 4) = j)) := hEq 3
            simp only [pairVec] at h3'; rw [h3']
            have hd_eq : ∀ t : Fin 4, (k = mapU t) ↔ (3 : Fin 4) = t := fun t =>
              ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
            simp [hd_eq]
          · simp only [hka, hkb, hkc, hkd, ↓reduceIte, pairVec]
            have hki : k ≠ mapU i := by
              match i with | ⟨0, _⟩ => exact hka | ⟨1, _⟩ => exact hkb | ⟨2, _⟩ => exact hkc | ⟨3, _⟩ => exact hkd
            have hkj : k ≠ mapU j := by
              match j with | ⟨0, _⟩ => exact hka | ⟨1, _⟩ => exact hkb | ⟨2, _⟩ => exact hkc | ⟨3, _⟩ => exact hkd
            simp [hki, hkj]
  have hphi_triple : ∀ (i j l : Fin 4),
      (fun k => evalSubstVal (phi k)
        (tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩)) =
      tripleVec 10 (mapU i) (mapU j) (mapU l) := by
    intro i j l; funext k
    rw [hphi_U_eval _ (fun m => by
      simp only [tripleVec]
      have h1' : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + i.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2' : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + j.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h3' : (⟨m.val, by omega⟩ : Fin 9) ≠ ⟨5 + l.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1', h2', h3'])]
    have hEq : ∀ (t : Fin 4),
        tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩ ⟨5 + t.val, by omega⟩ =
        (decide (t = i) || decide (t = j) || decide (t = l)) := by
      intro t; simp only [tripleVec]
      have hi : ((⟨5 + t.val, by omega⟩ : Fin 9) = ⟨5 + i.val, by omega⟩) ↔ t = i :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h => by subst h; rfl⟩
      have hj : ((⟨5 + t.val, by omega⟩ : Fin 9) = ⟨5 + j.val, by omega⟩) ↔ t = j :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h => by subst h; rfl⟩
      have hl : ((⟨5 + t.val, by omega⟩ : Fin 9) = ⟨5 + l.val, by omega⟩) ↔ t = l :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h => by subst h; rfl⟩
      simp [hi, hj, hl]
    by_cases hka : k = a
    · subst hka; simp only [↓reduceIte, tripleVec]
      have h0 : tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩ 5 = (decide ((0 : Fin 4) = i) || decide ((0 : Fin 4) = j) || decide ((0 : Fin 4) = l)) := hEq 0
      simp only [tripleVec] at h0; rw [h0]
      have ha_eq : ∀ t : Fin 4, (k = mapU t) ↔ (0 : Fin 4) = t := fun t =>
        ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
      simp [ha_eq]
    · by_cases hkb : k = b
      · subst hkb; simp only [hka, ↓reduceIte, tripleVec]
        have h1' : tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩ 6 = (decide ((1 : Fin 4) = i) || decide ((1 : Fin 4) = j) || decide ((1 : Fin 4) = l)) := hEq 1
        simp only [tripleVec] at h1'; rw [h1']
        have hb_eq : ∀ t : Fin 4, (k = mapU t) ↔ (1 : Fin 4) = t := fun t =>
          ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
        simp [hb_eq]
      · by_cases hkc : k = c
        · subst hkc; simp only [hka, hkb, ↓reduceIte, tripleVec]
          have h2' : tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩ 7 = (decide ((2 : Fin 4) = i) || decide ((2 : Fin 4) = j) || decide ((2 : Fin 4) = l)) := hEq 2
          simp only [tripleVec] at h2'; rw [h2']
          have hc_eq : ∀ t : Fin 4, (k = mapU t) ↔ (2 : Fin 4) = t := fun t =>
            ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
          simp [hc_eq]
        · by_cases hkd : k = d
          · subst hkd; simp only [hka, hkb, hkc, ↓reduceIte, tripleVec]
            have h3' : tripleVec 9 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ⟨5 + l.val, by omega⟩ 8 = (decide ((3 : Fin 4) = i) || decide ((3 : Fin 4) = j) || decide ((3 : Fin 4) = l)) := hEq 3
            simp only [tripleVec] at h3'; rw [h3']
            have hd_eq : ∀ t : Fin 4, (k = mapU t) ↔ (3 : Fin 4) = t := fun t =>
              ⟨fun h => hmapU_inj h, fun h => by subst h; rfl⟩
            simp [hd_eq]
          · simp only [hka, hkb, hkc, hkd, ↓reduceIte, tripleVec]
            have hki : k ≠ mapU i := by
              match i with | ⟨0, _⟩ => exact hka | ⟨1, _⟩ => exact hkb | ⟨2, _⟩ => exact hkc | ⟨3, _⟩ => exact hkd
            have hkj : k ≠ mapU j := by
              match j with | ⟨0, _⟩ => exact hka | ⟨1, _⟩ => exact hkb | ⟨2, _⟩ => exact hkc | ⟨3, _⟩ => exact hkd
            have hkl : k ≠ mapU l := by
              match l with | ⟨0, _⟩ => exact hka | ⟨1, _⟩ => exact hkb | ⟨2, _⟩ => exact hkc | ⟨3, _⟩ => exact hkd
            simp [hki, hkj, hkl]
  have hFS : ∀ i : Fin 5, F (unitVec 9 ⟨i.val, by omega⟩) = true := fun i => by
    dsimp only [F]; rw [hphi_S i]; exact hs i
  have hFU : ∀ i : Fin 4, F (unitVec 9 ⟨5 + i.val, by omega⟩) = false := fun i => by
    dsimp only [F]; rw [hphi_U1 i]
    have hge := hmapU_ge5 i
    have heq : mapU i = ⟨5 + ((mapU i).val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hu ⟨(mapU i).val - 5, by omega⟩
  have hcheck : ∀ (u v w : Fin 10),
      (f (pairVec 10 u v) = true ∨ f (pairVec 10 u w) = true ∨
       f (pairVec 10 v w) = true ∨ f (tripleVec 10 u v w) = true) ->
      (∀ p q r : Fin 10,
        (p = u ∨ p = v ∨ p = w) -> (q = u ∨ q = v ∨ q = w) -> (r = u ∨ r = v ∨ r = w) ->
        p ≠ q -> p ≠ r -> q ≠ r ->
        f (pairVec 10 p q) = true ∨ f (pairVec 10 p r) = true ∨
        f (pairVec 10 q r) = true ∨ f (tripleVec 10 p q r) = true) := by
    intro u v w huvw p q r hp hq hr hpq hpr hqr
    have hperm : tripleVec 10 p q r = tripleVec 10 u v w := tripleVec_perm_10 p q r u v w (fun k => by
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · rintro (rfl | rfl | rfl) <;>
        (rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
          first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr | simp))
    rw [hperm]
    rcases huvw with he | he | he | ht
    · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr
              | exact Or.inl he | exact Or.inl (by rw [pairVec_symm_10]; exact he)
              | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he))
              | exact Or.inr (Or.inr (Or.inl he)) | exact Or.inr (Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he)))
    · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr
              | exact Or.inl he | exact Or.inl (by rw [pairVec_symm_10]; exact he)
              | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he))
              | exact Or.inr (Or.inr (Or.inl he)) | exact Or.inr (Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he)))
    · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr
              | exact Or.inl he | exact Or.inl (by rw [pairVec_symm_10]; exact he)
              | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he))
              | exact Or.inr (Or.inr (Or.inl he)) | exact Or.inr (Or.inr (Or.inl (by rw [pairVec_symm_10]; exact he)))
    · exact Or.inr (Or.inr (Or.inr ht))
  have hF_no : ∀ x y z : Fin 9, x.val ≥ 5 -> y.val ≥ 5 -> z.val ≥ 5 ->
      x ≠ y -> x ≠ z -> y ≠ z ->
      F (pairVec 9 x y) = true ∨ F (pairVec 9 x z) = true ∨
      F (pairVec 9 y z) = true ∨ F (tripleVec 9 x y z) = true := by
    intro x y z hx5 hy5 hz5 hxy hxz hyz
    let xi : Fin 4 := ⟨x.val - 5, by omega⟩
    let yi : Fin 4 := ⟨y.val - 5, by omega⟩
    let zi : Fin 4 := ⟨z.val - 5, by omega⟩
    have hx_eq : x = ⟨5 + xi.val, by omega⟩ := Fin.ext (by dsimp [xi]; omega)
    have hy_eq : y = ⟨5 + yi.val, by omega⟩ := Fin.ext (by dsimp [yi]; omega)
    have hz_eq : z = ⟨5 + zi.val, by omega⟩ := Fin.ext (by dsimp [zi]; omega)
    rw [hx_eq, hy_eq, hz_eq]
    dsimp only [F]
    rw [hphi_pair xi yi, hphi_pair xi zi, hphi_pair yi zi, hphi_triple xi yi zi]
    have hxy' : xi ≠ yi := fun h => hxy (by rw [hx_eq, hy_eq]; exact Fin.ext (by simp [h]))
    have hxz' : xi ≠ zi := fun h => hxz (by rw [hx_eq, hz_eq]; exact Fin.ext (by simp [h]))
    have hyz' : yi ≠ zi := fun h => hyz (by rw [hy_eq, hz_eq]; exact Fin.ext (by simp [h]))
    have hne_pq : mapU xi ≠ mapU yi := fun h => hxy' (hmapU_inj h)
    have hne_pr : mapU xi ≠ mapU zi := fun h => hxz' (hmapU_inj h)
    have hne_qr : mapU yi ≠ mapU zi := fun h => hyz' (hmapU_inj h)
    have hne_val_xy : xi.val ≠ yi.val := fun h => hxy' (Fin.ext h)
    have hne_val_xz : xi.val ≠ zi.val := fun h => hxz' (Fin.ext h)
    have hne_val_yz : yi.val ≠ zi.val := fun h => hyz' (Fin.ext h)
    rcases (show xi = 0 ∨ xi = 1 ∨ xi = 2 ∨ xi = 3 by
      match xi with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp | ⟨3, _⟩ => simp) with hxi | hxi | hxi | hxi <;>
    rcases (show yi = 0 ∨ yi = 1 ∨ yi = 2 ∨ yi = 3 by
      match yi with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp | ⟨3, _⟩ => simp) with hyi | hyi | hyi | hyi <;>
    rcases (show zi = 0 ∨ zi = 1 ∨ zi = 2 ∨ zi = 3 by
      match zi with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp | ⟨3, _⟩ => simp) with hzi | hzi | hzi | hzi <;>
    (try (rw [hxi, hyi] at hne_val_xy; exact absurd rfl hne_val_xy)) <;>
    (try (rw [hxi, hzi] at hne_val_xz; exact absurd rfl hne_val_xz)) <;>
    (try (rw [hyi, hzi] at hne_val_yz; exact absurd rfl hne_val_yz)) <;>
    (rw [hxi, hyi, hzi]; dsimp only [mapU]; first
      | exact hcheck a b c h1 _ _ _ (by simp) (by simp) (by simp) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]) (by simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc])
      | exact hcheck a b d h2 _ _ _ (by simp) (by simp) (by simp) (by simp [hab, had, hbd, Ne.symm hab, Ne.symm had, Ne.symm hbd]) (by simp [hab, had, hbd, Ne.symm hab, Ne.symm had, Ne.symm hbd]) (by simp [hab, had, hbd, Ne.symm hab, Ne.symm had, Ne.symm hbd])
      | exact hcheck a c d h3 _ _ _ (by simp) (by simp) (by simp) (by simp [hac, had, hcd, Ne.symm hac, Ne.symm had, Ne.symm hcd]) (by simp [hac, had, hcd, Ne.symm hac, Ne.symm had, Ne.symm hcd]) (by simp [hac, had, hcd, Ne.symm hac, Ne.symm had, Ne.symm hcd])
      | exact hcheck b c d h4 _ _ _ (by simp) (by simp) (by simp) (by simp [hbc, hbd, hcd, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]) (by simp [hbc, hbd, hcd, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]) (by simp [hbc, hbd, hcd, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]))
  exact deg3_n9_case_S5_U4_canonical hF_deg hF0
    (hFS 0) (hFS 1) (hFS 2) (hFS 3) (hFS 4)
    (hFU 0) (hFU 1) (hFU 2) (hFU 3) hF_no

/-- Star-plus-triple impossibility: if `w, a, b, c >= 5` are pairwise distinct,
    `{a, b, c}` has no edges and `f(tripleVec 10 a b c) = true`, and `f(pairVec 10 w a) = true`,
    then `False` (by `deg3_alt_sum_4_explicit`, `edge_iso_10`, and `no_all_nonzero_quad_10`). -/
private theorem no_star_with_triple_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    {w a b c : Fin 10}
    (hw5 : w.val ≥ 5) (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hc5 : c.val ≥ 5)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab0 : f (pairVec 10 a b) = false) (hac0 : f (pairVec 10 a c) = false)
    (hbc0 : f (pairVec 10 b c) = false)
    (habc : f (tripleVec 10 a b c) = true)
    (hwa1 : f (pairVec 10 w a) = true) : False := by
  have hw0 : f (unitVec 10 w) = false := by
    have heq : w = ⟨5 + (w.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hu ⟨w.val - 5, by omega⟩
  have ha0 : f (unitVec 10 a) = false := by
    have heq : a = ⟨5 + (a.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hu ⟨a.val - 5, by omega⟩
  have hb0 : f (unitVec 10 b) = false := by
    have heq : b = ⟨5 + (b.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hu ⟨b.val - 5, by omega⟩
  have hc0 : f (unitVec 10 c) = false := by
    have heq : c = ⟨5 + (c.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hu ⟨c.val - 5, by omega⟩
  have hiso_wa := (edge_iso_10 hf hf0 hs hw5 ha5 hwa hwa1).2
  have h_wab : f (tripleVec 10 w a b) = true := hiso_wa (tripleVec 10 w a b)
    (fun i => by
      simp only [tripleVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ w := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3])
    (by simp [tripleVec]) (by simp [tripleVec])
  have h_wac : f (tripleVec 10 w a c) = true := hiso_wa (tripleVec 10 w a c)
    (fun i => by
      simp only [tripleVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ w := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3])
    (by simp [tripleVec]) (by simp [tripleVec])
  have h_wabc : f (embed4 w a b c none (mk4 true true true true)) = true :=
    hiso_wa (embed4 w a b c none (mk4 true true true true))
      (fun i => by
        dsimp only [embed4, mk4]
        have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ w := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ a := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h4 : (⟨i.val, by omega⟩ : Fin 10) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2, h3, h4])
      (by simp [embed4, mk4]) (by simp [embed4, mk4, Ne.symm hwa])
  have halt := deg3_alt_sum_4_explicit (embed4_deg_le_3 hf w a b c none)
  rw [embed4_none_0000, embed4_none_1000, embed4_none_0100 hwa, embed4_none_0010 hwb hab,
      embed4_none_0001 hwc hac hbc, embed4_none_1100 hwa, embed4_none_1010 hwb hab,
      embed4_none_1001 hwc hac hbc, embed4_none_0110 hwa hwb hab, embed4_none_0101 hwa hwc hac hbc,
      embed4_none_0011 hwb hwc hab hac hbc, embed4_none_1110 hwa hwb hab,
      embed4_none_1101 hwa hwc hac hbc, embed4_none_1011 hwb hwc hab hac hbc,
      embed4_none_0111 hwa hwb hwc hab hac hbc] at halt
  rw [hf0, hw0, ha0, hb0, hc0, hwa1, hab0, hac0, hbc0, h_wab, h_wac, habc, h_wabc] at halt
  cases hwb_v : f (pairVec 10 w b) with
  | false =>
    cases hwc_v : f (pairVec 10 w c) with
    | false =>
      rw [hwb_v, hwc_v] at halt
      cases f (tripleVec 10 w b c) <;> (simp [boolToInt] at halt) <;> omega
    | true =>
      have hiso_wc := (edge_iso_10 hf hf0 hs hw5 hc5 hwc hwc_v).2
      have h_wbc : f (tripleVec 10 w b c) = true := hiso_wc (tripleVec 10 w b c)
        (fun i => by
          simp only [tripleVec]
          have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ w := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2, h3])
        (by simp [tripleVec]) (by simp [tripleVec])
      rw [hwb_v, hwc_v, h_wbc] at halt
      simp [boolToInt] at halt
  | true =>
    cases hwc_v : f (pairVec 10 w c) with
    | false =>
      have hiso_wb := (edge_iso_10 hf hf0 hs hw5 hb5 hwb hwb_v).2
      have h_wbc : f (tripleVec 10 w b c) = true := hiso_wb (tripleVec 10 w b c)
        (fun i => by
          simp only [tripleVec]
          have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ w := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2, h3])
        (by simp [tripleVec]) (by simp [tripleVec])
      rw [hwb_v, hwc_v, h_wbc] at halt
      simp [boolToInt] at halt
    | true =>
      exact no_all_nonzero_quad_10 hf hf0 hs hu hw5 ha5 hb5 hc5 hwa hwb hwc hab hac hbc
        (Or.inl hwa1) (Or.inl hwa1) (Or.inl hwb_v) (Or.inr (Or.inr (Or.inr habc)))

/-- When there are no edges in `{5..9}`, no two triples sharing 2 elements can both be `true`. -/
private theorem no_two_triples_share2_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    (hno_edge : ∀ x y : Fin 10, x.val ≥ 5 -> y.val ≥ 5 -> x ≠ y -> f (pairVec 10 x y) = false)
    {a b c d : Fin 10}
    (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hc5 : c.val ≥ 5) (hd5 : d.val ≥ 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : f (tripleVec 10 a b c) = true) (h2 : f (tripleVec 10 a b d) = true) : False := by
  have ha0 : f (unitVec 10 a) = false := by
    rw [show a = ⟨5 + (a.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨a.val - 5, by omega⟩
  have hb0 : f (unitVec 10 b) = false := by
    rw [show b = ⟨5 + (b.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨b.val - 5, by omega⟩
  have hc0 : f (unitVec 10 c) = false := by
    rw [show c = ⟨5 + (c.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨c.val - 5, by omega⟩
  have hd0 : f (unitVec 10 d) = false := by
    rw [show d = ⟨5 + (d.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨d.val - 5, by omega⟩
  have halt := deg3_alt_sum_4_explicit (embed4_deg_le_3 hf a b c d none)
  rw [embed4_none_0000, embed4_none_1000, embed4_none_0100 hab, embed4_none_0010 hac hbc,
      embed4_none_0001 had hbd hcd, embed4_none_1100 hab, embed4_none_1010 hac hbc,
      embed4_none_1001 had hbd hcd, embed4_none_0110 hab hac hbc, embed4_none_0101 hab had hbd hcd,
      embed4_none_0011 hac had hbc hbd hcd, embed4_none_1110 hab hac hbc,
      embed4_none_1101 hab had hbd hcd, embed4_none_1011 hac had hbc hbd hcd,
      embed4_none_0111 hab hac had hbc hbd hcd] at halt
  rw [hf0, ha0, hb0, hc0, hd0,
      hno_edge a b ha5 hb5 hab, hno_edge a c ha5 hc5 hac, hno_edge a d ha5 hd5 had,
      hno_edge b c hb5 hc5 hbc, hno_edge b d hb5 hd5 hbd, hno_edge c d hc5 hd5 hcd,
      h1, h2] at halt
  cases f (tripleVec 10 a c d) <;> cases f (tripleVec 10 b c d) <;>
    cases f (embed4 a b c d none (mk4 true true true true)) <;> (simp [boolToInt] at halt) <;> omega

/-- When there are no edges in `{5..9}`, no two triples sharing 1 element can both be `true`. -/
private theorem no_two_triples_share1_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    (hno_edge : ∀ x y : Fin 10, x.val ≥ 5 -> y.val ≥ 5 -> x ≠ y -> f (pairVec 10 x y) = false)
    {d a b c e : Fin 10}
    (hd5 : d.val ≥ 5) (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hc5 : c.val ≥ 5) (he5 : e.val ≥ 5)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hde : d ≠ e)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (h1 : f (tripleVec 10 d a b) = true) (h2 : f (tripleVec 10 d c e) = true) : False := by
  -- Every other triple containing `d` shares 2 elements with either `{d,a,b}` or `{d,c,e}`, so is `false`!
  have h_dac : f (tripleVec 10 d a c) = false := by
    cases hv : f (tripleVec 10 d a c) with
    | false => rfl
    | true => exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hd5 ha5 hb5 hc5 hda hdb hdc hab hac hbc h1 hv)
  have h_dae : f (tripleVec 10 d a e) = false := by
    cases hv : f (tripleVec 10 d a e) with
    | false => rfl
    | true => exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hd5 ha5 hb5 he5 hda hdb hde hab hae hbe h1 hv)
  have h_dbc : f (tripleVec 10 d b c) = false := by
    cases hv : f (tripleVec 10 d b c) with
    | false => rfl
    | true =>
      have h1' : f (tripleVec 10 d b a) = true := by
        rw [tripleVec_perm_10 d b a d a b (fun k => by simp only [or_comm])]; exact h1
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hd5 hb5 ha5 hc5 hdb hda hdc (Ne.symm hab) hbc hac h1' hv)
  have h_dbe : f (tripleVec 10 d b e) = false := by
    cases hv : f (tripleVec 10 d b e) with
    | false => rfl
    | true =>
      have h1' : f (tripleVec 10 d b a) = true := by
        rw [tripleVec_perm_10 d b a d a b (fun k => by simp only [or_comm])]; exact h1
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hd5 hb5 ha5 he5 hdb hda hde (Ne.symm hab) hbe hae h1' hv)
  -- Also the 4 triples not containing `d` share 2 elements with `{d,a,b}` or `{d,c,e}`, so are `false`!
  have h_abc : f (tripleVec 10 a b c) = false := by
    cases hv : f (tripleVec 10 a b c) with
    | false => rfl
    | true =>
      have h1' : f (tripleVec 10 a b d) = true := by
        rw [tripleVec_perm_10 a b d d a b (fun k => by simp only [or_comm, or_left_comm])]; exact h1
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge ha5 hb5 hc5 hd5 hab hac (Ne.symm hda) hbc (Ne.symm hdb) (Ne.symm hdc) hv h1')
  have h_abe : f (tripleVec 10 a b e) = false := by
    cases hv : f (tripleVec 10 a b e) with
    | false => rfl
    | true =>
      have h1' : f (tripleVec 10 a b d) = true := by
        rw [tripleVec_perm_10 a b d d a b (fun k => by simp only [or_comm, or_left_comm])]; exact h1
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge ha5 hb5 he5 hd5 hab hae (Ne.symm hda) hbe (Ne.symm hdb) (Ne.symm hde) hv h1')
  have h_ace : f (tripleVec 10 a c e) = false := by
    cases hv : f (tripleVec 10 a c e) with
    | false => rfl
    | true =>
      have h2' : f (tripleVec 10 c e d) = true := by
        rw [tripleVec_perm_10 c e d d c e (fun k => by simp only [or_comm, or_left_comm])]; exact h2
      have hv' : f (tripleVec 10 c e a) = true := by
        rw [tripleVec_perm_10 c e a a c e (fun k => by simp only [or_comm, or_left_comm])]; exact hv
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hc5 he5 hd5 ha5 hce (Ne.symm hdc) (Ne.symm hac) (Ne.symm hde) (Ne.symm hae) hda h2' hv')
  have h_bce : f (tripleVec 10 b c e) = false := by
    cases hv : f (tripleVec 10 b c e) with
    | false => rfl
    | true =>
      have h2' : f (tripleVec 10 c e d) = true := by
        rw [tripleVec_perm_10 c e d d c e (fun k => by simp only [or_comm, or_left_comm])]; exact h2
      have hv' : f (tripleVec 10 c e b) = true := by
        rw [tripleVec_perm_10 c e b b c e (fun k => by simp only [or_comm, or_left_comm])]; exact hv
      exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hc5 he5 hd5 hb5 hce (Ne.symm hdc) (Ne.symm hbc) (Ne.symm hde) (Ne.symm hbe) hdb h2' hv')
  -- Helper: for any 4-subset `{p,q,r,s}` of `{5..9}` with `S3 = 1`, `f` at the 4-tuple is `true`!
  have hquad_true : ∀ (p q r s : Fin 10),
      p.val ≥ 5 -> q.val ≥ 5 -> r.val ≥ 5 -> s.val ≥ 5 ->
      p ≠ q -> p ≠ r -> p ≠ s -> q ≠ r -> q ≠ s -> r ≠ s ->
      f (tripleVec 10 p q r) = true -> f (tripleVec 10 p q s) = false ->
      f (tripleVec 10 p r s) = false -> f (tripleVec 10 q r s) = false ->
      f (embed4 p q r s none (mk4 true true true true)) = true := by
    intro p q r s hp5 hq5 hr5 hs5 hpq hpr hps hqr hqs hrs t1 t2 t3 t4
    have hp0 : f (unitVec 10 p) = false := by
      rw [show p = ⟨5 + (p.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨p.val - 5, by omega⟩
    have hq0 : f (unitVec 10 q) = false := by
      rw [show q = ⟨5 + (q.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨q.val - 5, by omega⟩
    have hr0 : f (unitVec 10 r) = false := by
      rw [show r = ⟨5 + (r.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨r.val - 5, by omega⟩
    have hs0 : f (unitVec 10 s) = false := by
      rw [show s = ⟨5 + (s.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨s.val - 5, by omega⟩
    have halt := deg3_alt_sum_4_explicit (embed4_deg_le_3 hf p q r s none)
    rw [embed4_none_0000, embed4_none_1000, embed4_none_0100 hpq, embed4_none_0010 hpr hqr,
        embed4_none_0001 hps hqs hrs, embed4_none_1100 hpq, embed4_none_1010 hpr hqr,
        embed4_none_1001 hps hqs hrs, embed4_none_0110 hpq hpr hqr, embed4_none_0101 hpq hps hqs hrs,
        embed4_none_0011 hpr hps hqr hqs hrs, embed4_none_1110 hpq hpr hqr,
        embed4_none_1101 hpq hps hqs hrs, embed4_none_1011 hpr hps hqr hqs hrs,
        embed4_none_0111 hpq hpr hps hqr hqs hrs] at halt
    rw [hf0, hp0, hq0, hr0, hs0,
        hno_edge p q hp5 hq5 hpq, hno_edge p r hp5 hr5 hpr, hno_edge p s hp5 hs5 hps,
        hno_edge q r hq5 hr5 hqr, hno_edge q s hq5 hs5 hqs, hno_edge r s hr5 hs5 hrs,
        t1, t2, t3, t4] at halt
    cases hv : f (embed4 p q r s none (mk4 true true true true)) with
    | true => rfl
    | false => rw [hv] at halt; simp [boolToInt] at halt
  have hq_dabc := hquad_true d a b c hd5 ha5 hb5 hc5 hda hdb hdc hab hac hbc h1 h_dac h_dbc h_abc
  have hq_dabe := hquad_true d a b e hd5 ha5 hb5 he5 hda hdb hde hab hae hbe h1 h_dae h_dbe h_abe
  have hq_dcea := hquad_true d c e a hd5 hc5 he5 ha5 hdc hde hda hce (Ne.symm hac) (Ne.symm hae) h2
    (by rw [tripleVec_perm_10 d c a d a c (fun k => by simp only [or_comm])]; exact h_dac)
    (by rw [tripleVec_perm_10 d e a d a e (fun k => by simp only [or_comm])]; exact h_dae)
    (by rw [tripleVec_perm_10 c e a a c e (fun k => by simp only [or_comm, or_left_comm])]; exact h_ace)
  have hq_dceb := hquad_true d c e b hd5 hc5 he5 hb5 hdc hde hdb hce (Ne.symm hbc) (Ne.symm hbe) h2
    (by rw [tripleVec_perm_10 d c b d b c (fun k => by simp only [or_comm])]; exact h_dbc)
    (by rw [tripleVec_perm_10 d e b d b e (fun k => by simp only [or_comm])]; exact h_dbe)
    (by rw [tripleVec_perm_10 c e b b c e (fun k => by simp only [or_comm, or_left_comm])]; exact h_bce)
  -- Now apply `deg3_alt_sum_4_explicit` on the 4-subcube `x_d = true` over `{a, b, c, e}`!
  have halt := deg3_alt_sum_4_explicit (embed4_deg_le_3 hf a b c e (some d))
  -- Identify all 15 points of `embed4 a b c e (some d)` of weight <= 3!
  have he_0000 : embed4 a b c e (some d) (mk4 false false false false) = unitVec 10 d := by
    funext k; dsimp only [embed4, mk4, unitVec]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb, hdc, hde]
    · simp only [hkd, decide_false]
      repeat (first | rfl | split)
  have he_1000 : embed4 a b c e (some d) (mk4 true false false false) = pairVec 10 d a := by
    funext k; dsimp only [embed4, mk4, pairVec]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkd : k = d
      · subst hkd; simp [hda, hdb, hdc, hde]
      · simp only [hka, hkd, ↓reduceIte, decide_false, Bool.or_false]
        repeat (first | rfl | split)
  have he_0100 : embed4 a b c e (some d) (mk4 false true false false) = pairVec 10 d b := by
    funext k; dsimp only [embed4, mk4, pairVec]
    by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · by_cases hkd : k = d
      · subst hkd; simp [hda, hdb, hdc, hde]
      · simp only [hkb, hkd, ↓reduceIte, decide_false, Bool.or_false]
        repeat (first | rfl | split)
  have he_0010 : embed4 a b c e (some d) (mk4 false false true false) = pairVec 10 d c := by
    funext k; dsimp only [embed4, mk4, pairVec]
    by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · by_cases hkd : k = d
      · subst hkd; simp [hda, hdb, hdc, hde]
      · simp only [hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
        repeat (first | rfl | split)
  have he_0001 : embed4 a b c e (some d) (mk4 false false false true) = pairVec 10 d e := by
    funext k; dsimp only [embed4, mk4, pairVec]
    by_cases hke : k = e
    · subst hke; simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce]
    · by_cases hkd : k = d
      · subst hkd; simp [hda, hdb, hdc, hde]
      · simp only [hke, hkd, ↓reduceIte, decide_false, Bool.or_false]
        repeat (first | rfl | split)
  have he_1100 : embed4 a b c e (some d) (mk4 true true false false) = tripleVec 10 d a b := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hka, hkb, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_1010 : embed4 a b c e (some d) (mk4 true false true false) = tripleVec 10 d a c := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkc : k = c
      · subst hkc; simp [hka, Ne.symm hbc]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hka, hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_1001 : embed4 a b c e (some d) (mk4 true false false true) = tripleVec 10 d a e := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hke : k = e
      · subst hke; simp [hka, Ne.symm hbe, Ne.symm hce]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hka, hke, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_0110 : embed4 a b c e (some d) (mk4 false true true false) = tripleVec 10 d b c := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · by_cases hkc : k = c
      · subst hkc; simp [Ne.symm hac, hkb]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hkb, hkc, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_0101 : embed4 a b c e (some d) (mk4 false true false true) = tripleVec 10 d b e := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hkb : k = b
    · subst hkb; simp [Ne.symm hab]
    · by_cases hke : k = e
      · subst hke; simp [Ne.symm hae, hkb, Ne.symm hce]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hkb, hke, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_0011 : embed4 a b c e (some d) (mk4 false false true true) = tripleVec 10 d c e := by
    funext k; dsimp only [embed4, mk4, tripleVec]
    by_cases hkc : k = c
    · subst hkc; simp [Ne.symm hac, Ne.symm hbc]
    · by_cases hke : k = e
      · subst hke; simp [Ne.symm hae, Ne.symm hbe, hkc]
      · by_cases hkd : k = d
        · subst hkd; simp [hda, hdb, hdc, hde]
        · simp only [hkc, hke, hkd, ↓reduceIte, decide_false, Bool.or_false]
          repeat (first | rfl | split)
  have he_1110 : embed4 a b c e (some d) (mk4 true true true false) =
      embed4 d a b c none (mk4 true true true true) := by
    funext k; dsimp only [embed4, mk4]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb, hdc, hde]
    · by_cases hka : k = a
      · subst hka; simp [hkd]
      · by_cases hkb : k = b
        · subst hkb; simp [hkd, hka]
        · by_cases hkc : k = c
          · subst hkc; simp [hkd, hka, hkb]
          · simp only [hkd, hka, hkb, hkc, ↓reduceIte, decide_false]
            split <;> rfl
  have he_1101 : embed4 a b c e (some d) (mk4 true true false true) =
      embed4 d a b e none (mk4 true true true true) := by
    funext k; dsimp only [embed4, mk4]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb, hdc, hde]
    · by_cases hka : k = a
      · subst hka; simp [hkd]
      · by_cases hkb : k = b
        · subst hkb; simp [hkd, hka]
        · by_cases hke : k = e
          · subst hke; simp [hkd, hka, hkb, Ne.symm hce]
          · simp only [hkd, hka, hkb, hke, ↓reduceIte, decide_false]
            split <;> rfl
  have he_1011 : embed4 a b c e (some d) (mk4 true false true true) =
      embed4 d c e a none (mk4 true true true true) := by
    funext k; dsimp only [embed4, mk4]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb, hdc, hde]
    · by_cases hka : k = a
      · subst hka; simp [hkd, hac, hae]
      · by_cases hkc : k = c
        · subst hkc; simp [hkd, hka, Ne.symm hbc]
        · by_cases hke : k = e
          · subst hke; simp [hkd, hka, hkc, Ne.symm hbe]
          · simp only [hkd, hka, hkc, hke, ↓reduceIte, decide_false]
            split <;> rfl
  have he_0111 : embed4 a b c e (some d) (mk4 false true true true) =
      embed4 d c e b none (mk4 true true true true) := by
    funext k; dsimp only [embed4, mk4]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb, hdc, hde]
    · by_cases hkb : k = b
      · subst hkb; simp [hkd, Ne.symm hab, hbc, hbe]
      · by_cases hkc : k = c
        · subst hkc; simp [hkd, Ne.symm hac, hkb]
        · by_cases hke : k = e
          · subst hke; simp [hkd, Ne.symm hae, hkb, hkc]
          · simp only [hkd, hkb, hkc, hke, ↓reduceIte, decide_false]
            split <;> rfl
  have hd0 : f (unitVec 10 d) = false := by
    rw [show d = ⟨5 + (d.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨d.val - 5, by omega⟩
  rw [he_0000, he_1000, he_0100, he_0010, he_0001,
      he_1100, he_1010, he_1001, he_0110, he_0101, he_0011,
      he_1110, he_1101, he_1011, he_0111] at halt
  rw [hd0, hno_edge d a hd5 ha5 hda, hno_edge d b hd5 hb5 hdb,
      hno_edge d c hd5 hc5 hdc, hno_edge d e hd5 he5 hde,
      h1, h_dac, h_dae, h_dbc, h_dbe, h2,
      hq_dabc, hq_dabe, hq_dcea, hq_dceb] at halt
  cases f (embed4 a b c e (some d) (mk4 true true true true)) <;> (simp [boolToInt] at halt) <;> omega

/-- Helper: given a star centered at `w` (so `{a, b, c, d} = {5..9} \ {w}` has NO edges)
    and at least one edge `{w, u}` with `u ∈ {a, b, c, d}`, `[0, 1, 2, 3, 4, w]` is a
    size-6 certificate at `0^10`. -/
private theorem cert_le_6_of_star_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    {w a b c d : Fin 10}
    (hw5 : w.val ≥ 5) (ha5 : a.val ≥ 5) (hb5 : b.val ≥ 5) (hc5 : c.val ≥ 5) (hd5 : d.val ≥ 5)
    (hcover : ∀ k : Fin 10, k.val ≥ 5 -> k = w ∨ k = a ∨ k = b ∨ k = c ∨ k = d)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (hwd : w ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab0 : f (pairVec 10 a b) = false) (hac0 : f (pairVec 10 a c) = false)
    (had0 : f (pairVec 10 a d) = false) (hbc0 : f (pairVec 10 b c) = false)
    (hbd0 : f (pairVec 10 b d) = false) (hcd0 : f (pairVec 10 c d) = false)
    (hwa1 : f (pairVec 10 w a) = true) :
    ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  have ha0 : f (unitVec 10 a) = false := by
    rw [show a = ⟨5 + (a.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨a.val - 5, by omega⟩
  have hb0 : f (unitVec 10 b) = false := by
    rw [show b = ⟨5 + (b.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨b.val - 5, by omega⟩
  have hc0 : f (unitVec 10 c) = false := by
    rw [show c = ⟨5 + (c.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨c.val - 5, by omega⟩
  have hd0 : f (unitVec 10 d) = false := by
    rw [show d = ⟨5 + (d.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨d.val - 5, by omega⟩
  have hiso0 := (edge_iso_10 hf hf0 hs hw5 ha5 hwa hwa1).1
  -- `{b, c, d}` has `x_w = x_a = false`, so `f(tripleVec 10 b c d) = false` directly by isolation!
  have hbcd0 : f (tripleVec 10 b c d) = false := hiso0 (tripleVec 10 b c d)
    (fun i => by
      simp only [tripleVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ b := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ c := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : (⟨i.val, by omega⟩ : Fin 10) ≠ d := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3])
    (by simp [tripleVec, hwb, hwc, hwd]) (by simp [tripleVec, hab, hac, had])
  -- The remaining 3 triples `{a,b,c}`, `{a,b,d}`, `{a,c,d}` cannot be `true` by `no_star_with_triple_10`!
  have habc0 : f (tripleVec 10 a b c) = false := by
    cases hv : f (tripleVec 10 a b c) with
    | false => rfl
    | true => exact False.elim (no_star_with_triple_10 hf hf0 hs hu hw5 ha5 hb5 hc5 hwa hwb hwc hab hac hbc hab0 hac0 hbc0 hv hwa1)
  have habd0 : f (tripleVec 10 a b d) = false := by
    cases hv : f (tripleVec 10 a b d) with
    | false => rfl
    | true => exact False.elim (no_star_with_triple_10 hf hf0 hs hu hw5 ha5 hb5 hd5 hwa hwb hwd hab had hbd hab0 had0 hbd0 hv hwa1)
  have hacd0 : f (tripleVec 10 a c d) = false := by
    cases hv : f (tripleVec 10 a c d) with
    | false => rfl
    | true => exact False.elim (no_star_with_triple_10 hf hf0 hs hu hw5 ha5 hc5 hd5 hwa hwc hwd hac had hcd hac0 had0 hcd0 hv hwa1)
  exact cert_le_6_of_zero_quad_10 hf hf0 hcover hab hac had hbc hbd hcd
    ha0 hb0 hc0 hd0 hab0 hac0 had0 hbc0 hbd0 hcd0 habc0 habd0 hacd0 hbcd0

/-- Helper: given any edge `f(pairVec 10 u v) = true` among `{u, v, x, y, z} = {5..9}`,
    `C(f, 0^10) <= 6` (proving the edge graph is a star at `u` or `v`, then applying `cert_le_6_of_star_10`). -/
private theorem cert_le_6_of_edge_10 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false)
    {u v x y z : Fin 10}
    (hu5 : u.val ≥ 5) (hv5 : v.val ≥ 5) (hx5 : x.val ≥ 5) (hy5 : y.val ≥ 5) (hz5 : z.val ≥ 5)
    (hcover : ∀ k : Fin 10, k.val ≥ 5 -> k = u ∨ k = v ∨ k = x ∨ k = y ∨ k = z)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (huv1 : f (pairVec 10 u v) = true) :
    ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  have hiso0 := (edge_iso_10 hf hf0 hs hu5 hv5 huv huv1).1
  -- By isolation on `{u, v}`, all pairs in `{x, y, z}` are `false`!
  have hxy0 : f (pairVec 10 x y) = false := hiso0 (pairVec 10 x y)
    (fun i => by
      simp only [pairVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ x := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ y := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2])
    (by simp [pairVec, hux, huy]) (by simp [pairVec, hvx, hvy])
  have hxz0 : f (pairVec 10 x z) = false := hiso0 (pairVec 10 x z)
    (fun i => by
      simp only [pairVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ x := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ z := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2])
    (by simp [pairVec, hux, huz]) (by simp [pairVec, hvx, hvz])
  have hyz0 : f (pairVec 10 y z) = false := hiso0 (pairVec 10 y z)
    (fun i => by
      simp only [pairVec]
      have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ y := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ z := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2])
    (by simp [pairVec, huy, huz]) (by simp [pairVec, hvy, hvz])
  -- Helper: no triangle `{u, v, w}` (since `no_all_nonzero_quad_10` on `{u, v, w, q}` fails!)
  have hno_tri : ∀ (w q : Fin 10),
      w.val ≥ 5 -> q.val ≥ 5 -> u ≠ w -> u ≠ q -> v ≠ w -> v ≠ q -> w ≠ q ->
      f (pairVec 10 u w) = true -> f (pairVec 10 v w) = true -> False := by
    intro w q hw5 hq5 huw huq hvw hvq hwq huw1 hvw1
    exact no_all_nonzero_quad_10 hf hf0 hs hu hu5 hv5 hw5 hq5 huv huw huq hvw hvq hwq
      (Or.inl huv1) (Or.inl huv1) (Or.inl huw1) (Or.inl hvw1)
  -- Helper: no disjoint edges `{u, p}` and `{v, q}` for `p ≠ q`!
  have hno_disj : ∀ (p q : Fin 10),
      p.val ≥ 5 -> q.val ≥ 5 -> u ≠ p -> u ≠ q -> v ≠ p -> v ≠ q -> p ≠ q ->
      f (pairVec 10 u p) = true -> f (pairVec 10 v q) = true -> False := by
    intro p q hp5 hq5 hup huq hvp hvq hpq hup1 hvq1
    have h0 := (edge_iso_10 hf hf0 hs hu5 hp5 hup hup1).1 (pairVec 10 v q)
      (fun i => by
        simp only [pairVec]
        have h1 : (⟨i.val, by omega⟩ : Fin 10) ≠ v := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨i.val, by omega⟩ : Fin 10) ≠ q := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, h2])
      (by simp [pairVec, huv, huq]) (by simp [pairVec, Ne.symm hvp, hpq])
    rw [hvq1] at h0; exact Bool.noConfusion h0
  cases hvx_v : f (pairVec 10 v x) with
  | false =>
    cases hvy_v : f (pairVec 10 v y) with
    | false =>
      cases hvz_v : f (pairVec 10 v z) with
      | false =>
        -- Star centered at `u`!
        exact cert_le_6_of_star_10 hf hf0 hs hu hu5 hv5 hx5 hy5 hz5 hcover
          huv hux huy huz hvx hvy hvz hxy hxz hyz
          hvx_v hvy_v hvz_v hxy0 hxz0 hyz0 huv1
      | true =>
        -- `v` has edge `(v, z)`, so `u` cannot have edges to `x, y, z` -> star centered at `v`!
        have hux0 : f (pairVec 10 u x) = false := by
          cases hv : f (pairVec 10 u x) with
          | false => rfl
          | true => exact False.elim (hno_disj x z hx5 hz5 hux huz hvx hvz hxz hv hvz_v)
        have huy0 : f (pairVec 10 u y) = false := by
          cases hv : f (pairVec 10 u y) with
          | false => rfl
          | true => exact False.elim (hno_disj y z hy5 hz5 huy huz hvy hvz hyz hv hvz_v)
        have huz0 : f (pairVec 10 u z) = false := by
          cases hv : f (pairVec 10 u z) with
          | false => rfl
          | true => exact False.elim (hno_tri z x hz5 hx5 huz hux hvz hvx (Ne.symm hxz) hv hvz_v)
        exact cert_le_6_of_star_10 hf hf0 hs hu hv5 hu5 hx5 hy5 hz5
          (fun k hk => by rcases hcover k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
          (Ne.symm huv) hvx hvy hvz hux huy huz hxy hxz hyz
          hux0 huy0 huz0 hxy0 hxz0 hyz0 (by rw [pairVec_symm_10]; exact huv1)
    | true =>
      have hux0 : f (pairVec 10 u x) = false := by
        cases hv : f (pairVec 10 u x) with
        | false => rfl
        | true => exact False.elim (hno_disj x y hx5 hy5 hux huy hvx hvy hxy hv hvy_v)
      have huy0 : f (pairVec 10 u y) = false := by
        cases hv : f (pairVec 10 u y) with
        | false => rfl
        | true => exact False.elim (hno_tri y x hy5 hx5 huy hux hvy hvx (Ne.symm hxy) hv hvy_v)
      have huz0 : f (pairVec 10 u z) = false := by
        cases hv : f (pairVec 10 u z) with
        | false => rfl
        | true => exact False.elim (hno_disj z y hz5 hy5 huz huy hvz hvy (Ne.symm hyz) hv hvy_v)
      exact cert_le_6_of_star_10 hf hf0 hs hu hv5 hu5 hx5 hy5 hz5
        (fun k hk => by rcases hcover k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
        (Ne.symm huv) hvx hvy hvz hux huy huz hxy hxz hyz
        hux0 huy0 huz0 hxy0 hxz0 hyz0 (by rw [pairVec_symm_10]; exact huv1)
  | true =>
    have hux0 : f (pairVec 10 u x) = false := by
      cases hv : f (pairVec 10 u x) with
      | false => rfl
      | true => exact False.elim (hno_tri x y hx5 hy5 hux huy hvx hvy hxy hv hvx_v)
    have huy0 : f (pairVec 10 u y) = false := by
      cases hv : f (pairVec 10 u y) with
      | false => rfl
      | true => exact False.elim (hno_disj y x hy5 hx5 huy hux hvy hvx (Ne.symm hxy) hv hvx_v)
    have huz0 : f (pairVec 10 u z) = false := by
      cases hv : f (pairVec 10 u z) with
      | false => rfl
      | true => exact False.elim (hno_disj z x hz5 hx5 huz hux hvz hvx (Ne.symm hxz) hv hvx_v)
    exact cert_le_6_of_star_10 hf hf0 hs hu hv5 hu5 hx5 hy5 hz5
      (fun k hk => by rcases hcover k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (Ne.symm huv) hvx hvy hvz hux huy huz hxy hxz hyz
      hux0 huy0 huz0 hxy0 hxz0 hyz0 (by rw [pairVec_symm_10]; exact huv1)

/-- Main Partial Theorem for `n = 10` (`|S| = 5, |U| = 5` — Zero Search!):
    For any degree-`<= 3` Boolean function `f : (Fin 10 -> Bool) -> Bool` with
    `f(0^10) = false`, `f(unitVec 10 i) = true` for `i = 0..4`, and `f(unitVec 10 j) = false`
    for `j = 5..9`, there exists a certificate `S` of length `<= 6` at `0^10`. -/
theorem deg3_cert_le_6_n10_S5_U5 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (hs : ∀ i : Fin 5, f (unitVec 10 ⟨i.val, by omega⟩) = true)
    (hu : ∀ j : Fin 5, f (unitVec 10 ⟨5 + j.val, by omega⟩) = false) :
    ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  have hcov56789 : ∀ k : Fin 10, k.val ≥ 5 -> k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    intro k hk; match k with
    | ⟨5, _⟩ => simp | ⟨6, _⟩ => simp | ⟨7, _⟩ => simp | ⟨8, _⟩ => simp | ⟨9, _⟩ => simp
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => omega
  -- First check if any of the 10 pairs in `{5,6,7,8,9}` is `true`.
  by_cases h56 : f (pairVec 10 5 6) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 5) (v := 6) (x := 7) (y := 8) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcov56789 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h56
  by_cases h57 : f (pairVec 10 5 7) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 5) (v := 7) (x := 6) (y := 8) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h57
  by_cases h58 : f (pairVec 10 5 8) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 5) (v := 8) (x := 6) (y := 7) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h58
  by_cases h59 : f (pairVec 10 5 9) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 5) (v := 9) (x := 6) (y := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h59
  by_cases h67 : f (pairVec 10 6 7) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 6) (v := 7) (x := 5) (y := 8) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h67
  by_cases h68 : f (pairVec 10 6 8) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 6) (v := 8) (x := 5) (y := 7) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h68
  by_cases h69 : f (pairVec 10 6 9) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 6) (v := 9) (x := 5) (y := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h69
  by_cases h78 : f (pairVec 10 7 8) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 7) (v := 8) (x := 5) (y := 6) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h78
  by_cases h79 : f (pairVec 10 7 9) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 7) (v := 9) (x := 5) (y := 6) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h79
  by_cases h89 : f (pairVec 10 8 9) = true
  · exact cert_le_6_of_edge_10 hf hf0 hs hu (u := 8) (v := 9) (x := 5) (y := 6) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h89
  -- All 10 pairs in `{5..9}` are `false`!
  have e56 : f (pairVec 10 5 6) = false := Bool.eq_false_iff.mpr h56
  have e57 : f (pairVec 10 5 7) = false := Bool.eq_false_iff.mpr h57
  have e58 : f (pairVec 10 5 8) = false := Bool.eq_false_iff.mpr h58
  have e59 : f (pairVec 10 5 9) = false := Bool.eq_false_iff.mpr h59
  have e67 : f (pairVec 10 6 7) = false := Bool.eq_false_iff.mpr h67
  have e68 : f (pairVec 10 6 8) = false := Bool.eq_false_iff.mpr h68
  have e69 : f (pairVec 10 6 9) = false := Bool.eq_false_iff.mpr h69
  have e78 : f (pairVec 10 7 8) = false := Bool.eq_false_iff.mpr h78
  have e79 : f (pairVec 10 7 9) = false := Bool.eq_false_iff.mpr h79
  have e89 : f (pairVec 10 8 9) = false := Bool.eq_false_iff.mpr h89
  have hno_edge : ∀ x y : Fin 10, x.val ≥ 5 -> y.val ≥ 5 -> x ≠ y -> f (pairVec 10 x y) = false := by
    intro x y hx hy hxy
    rcases hcov56789 x hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hcov56789 y hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy
            | exact e56 | exact (by rw [pairVec_symm_10]; exact e56)
            | exact e57 | exact (by rw [pairVec_symm_10]; exact e57)
            | exact e58 | exact (by rw [pairVec_symm_10]; exact e58)
            | exact e59 | exact (by rw [pairVec_symm_10]; exact e59)
            | exact e67 | exact (by rw [pairVec_symm_10]; exact e67)
            | exact e68 | exact (by rw [pairVec_symm_10]; exact e68)
            | exact e69 | exact (by rw [pairVec_symm_10]; exact e69)
            | exact e78 | exact (by rw [pairVec_symm_10]; exact e78)
            | exact e79 | exact (by rw [pairVec_symm_10]; exact e79)
            | exact e89 | exact (by rw [pairVec_symm_10]; exact e89)
  -- Helper: if ANY triple `{a, b, c}` in `{a, b, c, d, e} = {5..9}` is `true`, then EVERY triple
  -- in `{b, c, d, e}` is `false`, so `cert_le_6_of_zero_quad_10` with `v = a` gives `C <= 6`!
  have hcert_of_triple : ∀ (a b c d e : Fin 10),
      a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 -> d.val ≥ 5 -> e.val ≥ 5 ->
      (∀ k : Fin 10, k.val ≥ 5 -> k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e) ->
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      f (tripleVec 10 a b c) = true ->
      ∃ S : List (Fin 10), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
    intro a b c d e ha5 hb5 hc5 hd5 he5 hcov hab hac had hae hbc hbd hbe hcd hce hde habc
    have hb0 : f (unitVec 10 b) = false := by
      rw [show b = ⟨5 + (b.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨b.val - 5, by omega⟩
    have hc0 : f (unitVec 10 c) = false := by
      rw [show c = ⟨5 + (c.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨c.val - 5, by omega⟩
    have hd0 : f (unitVec 10 d) = false := by
      rw [show d = ⟨5 + (d.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨d.val - 5, by omega⟩
    have he0 : f (unitVec 10 e) = false := by
      rw [show e = ⟨5 + (e.val - 5), by omega⟩ from Fin.ext (by dsimp; omega)]; exact hu ⟨e.val - 5, by omega⟩
    have hbcd0 : f (tripleVec 10 b c d) = false := by
      cases hv : f (tripleVec 10 b c d) with
      | false => rfl
      | true =>
        have h1' : f (tripleVec 10 b c a) = true := by
          rw [tripleVec_perm_10 b c a a b c (fun k => by simp only [or_comm, or_left_comm])]; exact habc
        exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hb5 hc5 ha5 hd5 hbc (Ne.symm hab) hbd (Ne.symm hac) hcd had h1' hv)
    have hbce0 : f (tripleVec 10 b c e) = false := by
      cases hv : f (tripleVec 10 b c e) with
      | false => rfl
      | true =>
        have h1' : f (tripleVec 10 b c a) = true := by
          rw [tripleVec_perm_10 b c a a b c (fun k => by simp only [or_comm, or_left_comm])]; exact habc
        exact False.elim (no_two_triples_share2_10 hf hf0 hu hno_edge hb5 hc5 ha5 he5 hbc (Ne.symm hab) hbe (Ne.symm hac) hce hae h1' hv)
    have hbde0 : f (tripleVec 10 b d e) = false := by
      cases hv : f (tripleVec 10 b d e) with
      | false => rfl
      | true =>
        have h1' : f (tripleVec 10 b a c) = true := by
          rw [tripleVec_perm_10 b a c a b c (fun k => by simp only [or_left_comm])]; exact habc
        exact False.elim (no_two_triples_share1_10 hf hf0 hu hno_edge hb5 ha5 hc5 hd5 he5
          (Ne.symm hab) hbc hbd hbe hac had hae hcd hce hde h1' hv)
    have hcde0 : f (tripleVec 10 c d e) = false := by
      cases hv : f (tripleVec 10 c d e) with
      | false => rfl
      | true =>
        have h1' : f (tripleVec 10 c a b) = true := by
          rw [tripleVec_perm_10 c a b a b c (fun k => by simp only [or_comm, or_left_comm])]; exact habc
        exact False.elim (no_two_triples_share1_10 hf hf0 hu hno_edge hc5 ha5 hb5 hd5 he5
          (Ne.symm hac) (Ne.symm hbc) hcd hce hab had hae hbd hbe hde h1' hv)
    exact cert_le_6_of_zero_quad_10 hf hf0 hcov hbc hbd hbe hcd hce hde
      hb0 hc0 hd0 he0
      (hno_edge b c hb5 hc5 hbc) (hno_edge b d hb5 hd5 hbd) (hno_edge b e hb5 he5 hbe)
      (hno_edge c d hc5 hd5 hcd) (hno_edge c e hc5 he5 hce) (hno_edge d e hd5 he5 hde)
      hbcd0 hbce0 hbde0 hcde0
  -- Check the 4 triples in `{6,7,8,9}`: if all `false`, `[0..4, 5]` certifies! Otherwise apply `hcert_of_triple`!
  cases t678 : f (tripleVec 10 6 7 8) with
  | true =>
    exact hcert_of_triple 6 7 8 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) t678
  | false =>
    cases t679 : f (tripleVec 10 6 7 9) with
    | true =>
      exact hcert_of_triple 6 7 9 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) t679
    | false =>
      cases t689 : f (tripleVec 10 6 8 9) with
      | true =>
        exact hcert_of_triple 6 8 9 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) t689
      | false =>
        cases t789 : f (tripleVec 10 7 8 9) with
        | true =>
          exact hcert_of_triple 7 8 9 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun k hk => by rcases hcov56789 k hk with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) t789
        | false =>
          exact cert_le_6_of_zero_quad_10 hf hf0 hcov56789
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (hu 1) (hu 2) (hu 3) (hu 4)
            e67 e68 e69 e78 e79 e89 t678 t679 t689 t789

/-! ## Section 3: Explicit Tight Lower Bound Witness on `Fin 10` (`s <= 5, C >= 6, D >= 6`) -/

/-- Lift of `fWitness7` to `Fin 10` (coordinates `7, 8, 9` are irrelevant). -/
def fWitness10 (x : Fin 10 -> Bool) : Bool :=
  fWitness7 (fun i => x ⟨i.val, by omega⟩)

theorem fWitness10_deg_le_3 : BoolHasDegLe 3 fWitness10 := by
  let phi : Fin 7 -> SubstVal 10 := fun i => SubstVal.var ⟨i.val, by omega⟩
  have hsub := hasDegLe_subst phi fWitness7_deg_le_3
  exact hasDegLe_congr hsub (fun x => rfl)

theorem fWitness10_sens_le_5 (x : Fin 10 -> Bool) :
    ((List.finRange 10).filter (fun i => decide (fWitness10 (flipBit x i) ≠ fWitness10 x))).length <= 5 := by
  let x7 : Fin 7 -> Bool := fun i => x ⟨i.val, by omega⟩
  have h7 := fWitness7_sens_le_5 x7
  have hmap : ((List.finRange 10).filter (fun i => decide (fWitness10 (flipBit x i) ≠ fWitness10 x))) =
      ((List.finRange 7).filter (fun i => decide (fWitness7 (flipBit x7 i) ≠ fWitness7 x7))).map
        (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 10)) := by
    have h789 : ∀ k : Fin 10, k.val ≥ 7 -> fWitness10 (flipBit x k) = fWitness10 x := by
      intro k hk
      dsimp only [fWitness10]
      congr 1; funext i
      have hne : (⟨i.val, by omega⟩ : Fin 10) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [flipBit, hne]
    have hlt : ∀ i : Fin 7, fWitness10 (flipBit x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩) =
        fWitness7 (flipBit x7 i) := by
      intro i; dsimp only [fWitness10]; congr 1; funext j
      simp only [flipBit, x7]
      by_cases h : j = i
      · subst h; simp
      · have hne : (⟨j.val, by omega⟩ : Fin 10) ≠ ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ := fun heq =>
          h (Fin.ext (congrArg (Fin.val : Fin 10 -> Nat) heq))
        simp [h, hne]
    have hfilter_map : ∀ (L : List (Fin 7)) (p : Fin 7 -> Bool) (q : Fin 10 -> Bool),
        (∀ i : Fin 7, q ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = p i) ->
        (L.map (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 10))).filter q =
          (L.filter p).map (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 10)) := by
      intro L p q hpq
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, hpq a]
        cases p a <;> simp [ih]
    have hfr10 : List.finRange 10 =
        (List.finRange 7).map (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 10)) ++ [7, 8, 9] := by
      decide
    rw [hfr10, List.filter_append, hfilter_map]
    · have h789_nil : ([7, 8, 9] : List (Fin 10)).filter
          (fun i => decide (fWitness10 (flipBit x i) ≠ fWitness10 x)) = [] := by
        simp [List.filter, h789 7 (by decide), h789 8 (by decide), h789 9 (by decide)]
      rw [h789_nil, List.append_nil]
    · intro i
      rw [hlt i]
      rfl
  rw [hmap, List.length_map]
  exact h7

/-- Tight lower bound on `Fin 10` under `s(f) <= 5`:
    `fWitness10` has `deg <= 3`, `s(fWitness10, x) <= 5` for every `x`,
    every certificate at `0^10` has length `>= 6` (hence `C(fWitness10) >= 6`),
    and every decision tree computing `fWitness10` has depth `>= 6` (hence `D(fWitness10) >= 6`). -/
theorem deg3_witness_s5_c6_d6_n10 :
    BoolHasDegLe 3 fWitness10 ∧
    (∀ x : Fin 10 -> Bool,
      ((List.finRange 10).filter (fun i => decide (fWitness10 (flipBit x i) ≠ fWitness10 x))).length <= 5) ∧
    (∀ S : List (Fin 10), IsCertificate fWitness10 (fun _ => false) S -> 6 <= S.length) ∧
    (∀ t : DTree 10, (∀ x, DTree.eval t x = fWitness10 x) -> 6 <= t.depth) := by
  have hcert6 : ∀ S : List (Fin 10), IsCertificate fWitness10 (fun _ => false) S -> 6 <= S.length := by
    intro S hcert
    have hf0 : fWitness10 (fun _ => false) = false := by decide
    have hmem_unit : ∀ i : Fin 10, fWitness10 (unitVec 10 i) = true -> i ∈ S := by
      intro i hi
      by_cases hm : i ∈ S
      · exact hm
      · exfalso
        have hagree : ∀ j ∈ S, unitVec 10 i j = false := by
          intro j hj
          have hji : j ≠ i := fun h => hm (h ▸ hj)
          simp [unitVec, hji]
        have heq := hcert (unitVec 10 i) hagree
        rw [hi, hf0] at heq
        exact Bool.noConfusion heq
    have m0 : (0 : Fin 10) ∈ S := hmem_unit 0 (by decide)
    have m1 : (1 : Fin 10) ∈ S := hmem_unit 1 (by decide)
    have m2 : (2 : Fin 10) ∈ S := hmem_unit 2 (by decide)
    have m3 : (3 : Fin 10) ∈ S := hmem_unit 3 (by decide)
    have m4 : (4 : Fin 10) ∈ S := hmem_unit 4 (by decide)
    have m56 : (5 : Fin 10) ∈ S ∨ (6 : Fin 10) ∈ S := by
      by_cases h5 : (5 : Fin 10) ∈ S
      · exact Or.inl h5
      · by_cases h6 : (6 : Fin 10) ∈ S
        · exact Or.inr h6
        · exfalso
          have hagree : ∀ j ∈ S, pairVec 10 5 6 j = false := by
            intro j hj
            have hj5 : j ≠ 5 := fun h => h5 (h ▸ hj)
            have hj6 : j ≠ 6 := fun h => h6 (h ▸ hj)
            simp [pairVec, hj5, hj6]
          have heq := hcert (pairVec 10 5 6) hagree
          have h56 : fWitness10 (pairVec 10 5 6) = true := by decide
          rw [h56, hf0] at heq
          exact Bool.noConfusion heq
    rcases m56 with m5 | m6
    · exact length_ge_6_of_six_mem (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) m0 m1 m2 m3 m4 m5
    · exact length_ge_6_of_six_mem (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) m0 m1 m2 m3 m4 m6
  refine ⟨fWitness10_deg_le_3, fWitness10_sens_le_5, hcert6, ?_⟩
  intro t ht
  have hcert_t : IsCertificate fWitness10 (fun _ => false) (t.pathVars (fun _ => false)) := by
    intro y hy
    rw [← ht y, ← ht (fun _ => false)]
    exact DTree.pathVars_isCertificate t (fun _ => false) y hy
  have h1 := hcert6 _ hcert_t
  have h2 := DTree.pathVars_length_le_depth t (fun _ => false)
  omega

end Deg3CertN10
