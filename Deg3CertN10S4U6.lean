import Deg3Isolation
import Deg3CertN9
import Deg3CertN10

/-!
# `Deg3CertN10S4U6.lean`

Pure Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`) algebraic lemmas for the
`|S| = 4, |U| = 6` case of `C(f) ≤ 6` for real degree `≤ 3` Boolean functions on `n = 10`.

All theorems use only `[Classical.choice, Quot.sound, propext]`.
-/

namespace Deg3CertN10S4U6

/-- `deg3_alt_sum_4` unpacked for a Boolean function `g : (Fin 4 -> Bool) -> Bool`. -/
theorem deg3_alt_sum_4_bool {g : (Fin 4 -> Bool) -> Bool} (hg : BoolHasDegLe 3 g) :
    let r : (Fin 4 -> Bool) -> Int := fun x => boolToInt (g x)
    let v4 := fun a b c d : Bool => fun i : Fin 4 =>
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
    r (v4 false false false false)
    - (r (v4 true false false false) + r (v4 false true false false) +
       r (v4 false false true false) + r (v4 false false false true))
    + (r (v4 true true false false) + r (v4 true false true false) +
       r (v4 true false false true) + r (v4 false true true false) +
       r (v4 false true false true) + r (v4 false false true true))
    - (r (v4 true true true false) + r (v4 true true false true) +
       r (v4 true false true true) + r (v4 false true true true))
    + r (v4 true true true true) = 0 := by
  intro r v4
  have h := deg3_alt_sum_4 hg
  have hc4 : ∀ b0 b1 b2 b3 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (fun j => Fin.elim0 j)))) = v4 b0 b1 b2 b3 := by
    intro b0 b1 b2 b3; funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  have h0 : sumLevel 4 0 r = r (v4 false false false false) := by
    simp only [sumLevel, hc4]
  have h1 : sumLevel 4 1 r =
      r (v4 true false false false) + r (v4 false true false false) +
      r (v4 false false true false) + r (v4 false false false true) := by
    simp only [sumLevel, hc4]; omega
  have h2 : sumLevel 4 2 r =
      r (v4 true true false false) + r (v4 true false true false) +
      r (v4 true false false true) + r (v4 false true true false) +
      r (v4 false true false true) + r (v4 false false true true) := by
    simp only [sumLevel, hc4]; omega
  have h3 : sumLevel 4 3 r =
      r (v4 true true true false) + r (v4 true true false true) +
      r (v4 true false true true) + r (v4 false true true true) := by
    simp only [sumLevel, hc4]; omega
  have h4 : sumLevel 4 4 r = r (v4 true true true true) := by
    simp only [sumLevel, hc4]; omega
  change (((sumLevel 4 0 r - sumLevel 4 1 r) + sumLevel 4 2 r) - sumLevel 4 3 r) + sumLevel 4 4 r = 0 at h
  rw [h0, h1, h2, h3, h4] at h
  exact h

theorem sumLevel_top_eq_eval (n : Nat) (g : (Fin n -> Bool) -> Int) :
    sumLevel n n g = g (fun _ => true) := by
  induction n with
  | zero =>
    simp only [sumLevel]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [sumLevel]
    have hk : ∀ (x : Fin (k + 1) -> Bool), (∀ i, x i = true) -> x = (fun _ => true) := fun x h => funext h
    have hsum := ih (fun t => g (consVec true t))
    have hzero : sumLevel k (k + 1) (fun t => g (consVec false t)) = 0 := by
      have : ∀ m j, m < j -> ∀ (f : (Fin m -> Bool) -> Int), sumLevel m j f = 0 := by
        intro m; induction m with
        | zero => intro j hj f; cases j with | zero => omega | succ _ => rfl
        | succ m' ihm =>
          intro j hj f; cases j with
          | zero => omega
          | succ j' =>
            simp only [sumLevel]
            rw [ihm (j' + 1) (by omega), ihm j' (by omega)]
            omega
      exact this k (k + 1) (by omega) _
    rw [hzero, Int.zero_add, hsum]
    congr 1; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- `mk6` helper for `Fin 6 -> Bool`. -/
def mk6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 -> Bool :=
  fun i => match i with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5

/-- `mk5` helper for `Fin 5 -> Bool`. -/
def mk5 (b0 b1 b2 b3 b4 : Bool) : Fin 5 -> Bool :=
  fun i => match i with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4

/-- In `A2` (disjoint edges `(0,1),(2,3)` with Theorem-1 forced equalities on `Fin 6`),
    `u(4, 5) = false` follows in one line from `deg3_alt_sum_4` on `h(x,y,z,w) = u(x,x,y,y,z,w)`. -/
theorem u6_disj_forces_u45_false {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu4 : u (mk6 false false false false true false) = false)
    (hu5 : u (mk6 false false false false false true) = false)
    (h01 : u (mk6 true true false false false false) = true)
    (h23 : u (mk6 false false true true false false) = true)
    (h014 : u (mk6 true true false false true false) = true)
    (h234 : u (mk6 false false true true true false) = true)
    (h015 : u (mk6 true true false false false true) = true)
    (h235 : u (mk6 false false true true false true) = true)
    (h0123 : u (mk6 true true true true false false) = true)
    (h01234 : u (mk6 true true true true true false) = true)
    (h01235 : u (mk6 true true true true false true) = true)
    (h0145 : u (mk6 true true false false true true) = true)
    (h2345 : u (mk6 false false true true true true) = true)
    (h012345 : u (mk6 true true true true true true) = true) :
    u (mk6 false false false false true true) = false := by
  let phi : Fin 6 -> SubstVal 4 := fun i =>
    match i with
    | ⟨0, _⟩ => SubstVal.var 0 | ⟨1, _⟩ => SubstVal.var 0
    | ⟨2, _⟩ => SubstVal.var 1 | ⟨3, _⟩ => SubstVal.var 1
    | ⟨4, _⟩ => SubstVal.var 2 | ⟨5, _⟩ => SubstVal.var 3
  let g : (Fin 4 -> Bool) -> Bool := fun y => u (fun i => evalSubstVal (phi i) y)
  have hg : BoolHasDegLe 3 g := hasDegLe_subst phi hu
  have halt := deg3_alt_sum_4_bool hg
  dsimp only [g] at halt
  have heq : ∀ b0 b1 b2 b3 : Bool,
      (fun i : Fin 6 => evalSubstVal (phi i) (fun j : Fin 4 =>
        match j with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3)) =
      mk6 b0 b0 b1 b1 b2 b3 := by
    intro b0 b1 b2 b3; funext i
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  simp only [heq] at halt
  have h0000 : mk6 false false false false false false = (fun _ => false) := by
    funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  rw [h0000, hu0, hu4, hu5, h01, h23, h014, h234, h015, h235, h0123,
      h01234, h01235, h0145, h2345, h012345] at halt
  cases hv : u (mk6 false false false false true true) with
  | false => rfl
  | true => rw [hv] at halt; simp [boolToInt] at halt

/-- In `A2` (`S_0 = S_1 = 0`, `S_6 = 1`), subtracting `deg3_level_id_6b` from
    `deg3_level_id_6a` gives `S_2 + 3 = S_5 ≤ 6`, hence `S_2 ≤ 3`. -/
theorem u6_S2_le_3_of_S6_one {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (hu6 : u (fun _ => true) = true) :
    sumLevel 6 2 (fun x => boolToInt (u x)) ≤ 3 := by
  let r : (Fin 6 -> Bool) -> Int := fun x => boolToInt (u x)
  have hS0 : sumLevel 6 0 r = 0 := by
    rw [sumLevel_zero_eq_eval]; simp [r, hu0, boolToInt]
  have hS1 : sumLevel 6 1 r = 0 := by
    have := sumLevel_one_eq_of_eq 6 r 0 (fun j => by simp [r, hu1 j, boolToInt]); omega
  have hS6 : sumLevel 6 6 r = 1 := by
    rw [sumLevel_top_eq_eval]; simp [r, hu6, boolToInt]
  have h6a := deg3_level_id_6a hu
  have h6b := deg3_level_id_6b hu
  change 15 * sumLevel 6 0 r - 8 * sumLevel 6 1 r + 3 * sumLevel 6 2 r -
      sumLevel 6 4 r + 3 * sumLevel 6 6 r = 0 at h6a
  change 9 * sumLevel 6 0 r - 5 * sumLevel 6 1 r + 2 * sumLevel 6 2 r -
      sumLevel 6 4 r + sumLevel 6 5 r = 0 at h6b
  have hS5_le : sumLevel 6 5 r ≤ 6 := by
    change sumLevel 6 5 (fun x => boolToInt (u x)) ≤ 6
    rw [sumLevel6_5_expand u]
    have hbd : ∀ x : Fin 6 -> Bool, boolToInt (u x) ≤ 1 := fun x => by
      cases u x <;> simp [boolToInt]
    have h0 := hbd (fun k => decide (k ≠ 0)); have h1 := hbd (fun k => decide (k ≠ 1))
    have h2 := hbd (fun k => decide (k ≠ 2)); have h3 := hbd (fun k => decide (k ≠ 3))
    have h4 := hbd (fun k => decide (k ≠ 4)); have h5 := hbd (fun k => decide (k ≠ 5))
    dsimp only; omega
  change sumLevel 6 2 r ≤ 3
  omega

/-- Helper: on `Fin 5`, any 4-subcube `x_v = false` with all weight-`≤ 3` points `false`
    is identically `false` (by `deg3_alt_sum_4_bool`). -/
theorem u5_zero4_of_wt3_zero {g : (Fin 5 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 5, g (unitVec 5 i) = false)
    (hg2 : ∀ i j : Fin 5, i ≠ j -> g (pairVec 5 i j) = false)
    (v : Fin 5)
    (htr : ∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c -> a ≠ v -> b ≠ v -> c ≠ v ->
      g (tripleVec 5 a b c) = false) :
    ∀ x : Fin 5 -> Bool, x v = false -> g x = false := by
  intro x hxv
  have hfour : ∀ (a b c d : Fin 5),
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      a ≠ v -> b ≠ v -> c ≠ v -> d ≠ v ->
      (∀ k : Fin 5, k = v ∨ k = a ∨ k = b ∨ k = c ∨ k = d) ->
      g x = false := by
    intro a b c d hab hac had hbc hbd hcd hav hbv hcv hdv hcov
    let phi : Fin 5 -> SubstVal 4 := fun k =>
      if k = a then SubstVal.var 0 else if k = b then SubstVal.var 1
      else if k = c then SubstVal.var 2 else if k = d then SubstVal.var 3
      else SubstVal.constFalse
    have halt := deg3_alt_sum_4_bool (hasDegLe_subst phi hg)
    let v4 := fun b0 b1 b2 b3 : Bool => fun i : Fin 4 =>
      match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3
    have eval_phi : ∀ b0 b1 b2 b3 : Bool,
        (fun k : Fin 5 => evalSubstVal (phi k) (v4 b0 b1 b2 b3)) =
        (fun k : Fin 5 => if k = a then b0 else if k = b then b1
          else if k = c then b2 else if k = d then b3 else false) := by
      intro b0 b1 b2 b3; funext k; dsimp only [phi]
      by_cases h1 : k = a
      · subst h1; simp [evalSubstVal, v4]
      by_cases h2 : k = b
      · subst h2; simp [Ne.symm hab, evalSubstVal, v4]
      by_cases h3 : k = c
      · subst h3; simp [Ne.symm hac, Ne.symm hbc, evalSubstVal, v4]
      by_cases h4 : k = d
      · subst h4; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, evalSubstVal, v4]
      simp [h1, h2, h3, h4, evalSubstVal]
    dsimp only [v4] at eval_phi
    dsimp only at halt
    rw [eval_phi false false false false, eval_phi true false false false, eval_phi false true false false, eval_phi false false true false, eval_phi false false false true, eval_phi true true false false, eval_phi true false true false, eval_phi true false false true, eval_phi false true true false, eval_phi false true false true, eval_phi false false true true, eval_phi true true true false, eval_phi true true false true, eval_phi true false true true, eval_phi false true true true, eval_phi true true true true] at halt
    have hif_eq : ∀ (f : Fin 5 -> Bool) (b0 b1 b2 b3 : Bool),
        f a = b0 -> f b = b1 -> f c = b2 -> f d = b3 -> f v = false ->
        (fun k : Fin 5 => if k = a then b0 else if k = b then b1 else if k = c then b2 else if k = d then b3 else false) = f := by
      intro f b0 b1 b2 b3 ha hb hc hd hv; funext k
      rcases hcov k with rfl | rfl | rfl | rfl | rfl
      · simp [hav.symm, hbv.symm, hcv.symm, hdv.symm, hv]
      · simp [ha]
      · simp [Ne.symm hab, hb]
      · simp [Ne.symm hac, Ne.symm hbc, hc]
      · simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, hd]
    have h_0000 := hif_eq (fun _ => false) false false false false rfl rfl rfl rfl rfl
    have h_1000 := hif_eq (unitVec 5 a) true false false false (by simp [unitVec]) (by simp [unitVec, Ne.symm hab]) (by simp [unitVec, Ne.symm hac]) (by simp [unitVec, Ne.symm had]) (by simp [unitVec, Ne.symm hav])
    have h_0100 := hif_eq (unitVec 5 b) false true false false (by simp [unitVec, hab]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hbc]) (by simp [unitVec, Ne.symm hbd]) (by simp [unitVec, Ne.symm hbv])
    have h_0010 := hif_eq (unitVec 5 c) false false true false (by simp [unitVec, hac]) (by simp [unitVec, hbc]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hcd]) (by simp [unitVec, Ne.symm hcv])
    have h_0001 := hif_eq (unitVec 5 d) false false false true (by simp [unitVec, had]) (by simp [unitVec, hbd]) (by simp [unitVec, hcd]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hdv])
    have h_1100 := hif_eq (pairVec 5 a b) true true false false (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hac, Ne.symm hbc]) (by simp [pairVec, Ne.symm had, Ne.symm hbd]) (by simp [pairVec, Ne.symm hav, Ne.symm hbv])
    have h_1010 := hif_eq (pairVec 5 a c) true false true false (by simp [pairVec]) (by simp [pairVec, Ne.symm hab, hbc]) (by simp [pairVec]) (by simp [pairVec, Ne.symm had, Ne.symm hcd]) (by simp [pairVec, Ne.symm hav, Ne.symm hcv])
    have h_1001 := hif_eq (pairVec 5 a d) true false false true (by simp [pairVec]) (by simp [pairVec, Ne.symm hab, hbd]) (by simp [pairVec, Ne.symm hac, hcd]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hav, Ne.symm hdv])
    have h_0110 := hif_eq (pairVec 5 b c) false true true false (by simp [pairVec, hab, hac]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hbd, Ne.symm hcd]) (by simp [pairVec, Ne.symm hbv, Ne.symm hcv])
    have h_0101 := hif_eq (pairVec 5 b d) false true false true (by simp [pairVec, hab, had]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hbc, hcd]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hbv, Ne.symm hdv])
    have h_0011 := hif_eq (pairVec 5 c d) false false true true (by simp [pairVec, hac, had]) (by simp [pairVec, hbc, hbd]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hcv, Ne.symm hdv])
    have h_1110 := hif_eq (tripleVec 5 a b c) true true true false (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm had, Ne.symm hbd, Ne.symm hcd]) (by simp [tripleVec, Ne.symm hav, Ne.symm hbv, Ne.symm hcv])
    have h_1101 := hif_eq (tripleVec 5 a b d) true true false true (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hac, Ne.symm hbc, hcd]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hav, Ne.symm hbv, Ne.symm hdv])
    have h_1011 := hif_eq (tripleVec 5 a c d) true false true true (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hab, hbc, hbd]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hav, Ne.symm hcv, Ne.symm hdv])
    have h_0111 := hif_eq (tripleVec 5 b c d) false true true true (by simp [tripleVec, hab, hac, had]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hbv, Ne.symm hcv, Ne.symm hdv])
    rw [h_0000, h_1000, h_0100, h_0010, h_0001, h_1100, h_1010, h_1001, h_0110, h_0101, h_0011,
        h_1110, h_1101, h_1011, h_0111] at halt
    rw [hg0, hg1 a, hg1 b, hg1 c, hg1 d,
        hg2 a b hab, hg2 a c hac, hg2 a d had, hg2 b c hbc, hg2 b d hbd, hg2 c d hcd,
        htr a b c hab hac hbc hav hbv hcv,
        htr a b d hab had hbd hav hbv hdv,
        htr a c d hac had hcd hav hcv hdv,
        htr b c d hbc hbd hcd hbv hcv hdv] at halt
    have h1111 : g (fun k : Fin 5 => if k = a then true else if k = b then true else if k = c then true else if k = d then true else false) = false := by
      cases hval : g (fun k : Fin 5 => if k = a then true else if k = b then true else if k = c then true else if k = d then true else false) with
      | false => rfl
      | true => rw [hval] at halt; simp [boolToInt] at halt
    have hxeq : x = (fun k : Fin 5 => if k = a then x a else if k = b then x b else if k = c then x c else if k = d then x d else false) := by
      funext k
      rcases hcov k with rfl | rfl | rfl | rfl | rfl
      · simp [hxv, hav.symm, hbv.symm, hcv.symm, hdv.symm]
      · simp
      · simp [Ne.symm hab]
      · simp [Ne.symm hac, Ne.symm hbc]
      · simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    rw [hxeq]
    cases x a <;> cases x b <;> cases x c <;> cases x d
    · rw [h_0000, hg0]
    · rw [h_0001, hg1 d]
    · rw [h_0010, hg1 c]
    · rw [h_0011, hg2 c d hcd]
    · rw [h_0100, hg1 b]
    · rw [h_0101, hg2 b d hbd]
    · rw [h_0110, hg2 b c hbc]
    · rw [h_0111, htr b c d hbc hbd hcd hbv hcv hdv]
    · rw [h_1000, hg1 a]
    · rw [h_1001, hg2 a d had]
    · rw [h_1010, hg2 a c hac]
    · rw [h_1011, htr a c d hac had hcd hav hcv hdv]
    · rw [h_1100, hg2 a b hab]
    · rw [h_1101, htr a b d hab had hbd hav hbv hdv]
    · rw [h_1110, htr a b c hab hac hbc hav hbv hcv]
    · exact h1111
  have h5cov : ∀ (a b c d : Fin 5),
      (∀ k : Fin 5, k = v ∨ k = a ∨ k = b ∨ k = c ∨ k = d) ->
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      a ≠ v -> b ≠ v -> c ≠ v -> d ≠ v -> g x = false :=
    fun a b c d hcov hab hac had hbc hbd hcd hav hbv hcv hdv =>
      hfour a b c d hab hac had hbc hbd hcd hav hbv hcv hdv hcov
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
    have := v.isLt; rcases v with ⟨n, hn⟩
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | _ + 5 => omega
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact h5cov 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h5cov 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h5cov 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h5cov 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h5cov 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- On `Fin 5`, if `g` has `deg ≤ 3` and vanishes on all vectors of weight `≤ 2`,
    then `deg3_level_id_5b` yields `S_3 = S_5 ≤ 1`, so at most one weight-3 triple is `true`
    and hence `g` has a zero 4-subcube. -/
theorem u5_no_edge_has_zero_4 {g : (Fin 5 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 5, g (unitVec 5 i) = false)
    (hg2 : ∀ i j : Fin 5, i ≠ j -> g (pairVec 5 i j) = false) :
    ∃ v : Fin 5, ∀ x : Fin 5 -> Bool, x v = false -> g x = false := by
  let r : (Fin 5 -> Bool) -> Int := fun x => boolToInt (g x)
  have hS0 : sumLevel 5 0 r = 0 := by rw [sumLevel_zero_eq_eval]; simp [r, hg0, boolToInt]
  have hS1 : sumLevel 5 1 r = 0 := by
    have := sumLevel_one_eq_of_eq 5 r 0 (fun j => by simp [r, hg1 j, boolToInt]); omega
  have hS2 : sumLevel 5 2 r = 0 := by
    have hc5 : ∀ b0 b1 b2 b3 b4 : Bool,
        consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (fun j => Fin.elim0 j))))) =
        mk5 b0 b1 b2 b3 b4 := by
      intro b0 b1 b2 b3 b4; funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl
    have heq : ∀ i j : Fin 5, i ≠ j -> ∀ b0 b1 b2 b3 b4 : Bool,
        mk5 b0 b1 b2 b3 b4 = pairVec 5 i j -> r (mk5 b0 b1 b2 b3 b4) = 0 := by
      intro i j h _ _ _ _ _ hmk; rw [hmk]; simp [r, hg2 i j h, boolToInt]
    simp only [sumLevel, hc5]
    rw [heq 3 4 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 2 4 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 2 3 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 1 4 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 1 3 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 1 2 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 0 4 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 0 3 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 0 2 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl),
        heq 0 1 (by decide) _ _ _ _ _ (by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)]
    omega
  have h5b := deg3_level_id_5a hg
  change 4 * sumLevel 5 0 r - 3 * sumLevel 5 1 r + 2 * sumLevel 5 2 r - sumLevel 5 3 r + sumLevel 5 5 r = 0 at h5b
  have hS5_le : sumLevel 5 5 r ≤ 1 := by
    rw [sumLevel_top_eq_eval]; dsimp only [r]; cases g (fun _ => true) <;> simp [boolToInt]
  have hS3_le : sumLevel 5 3 r ≤ 1 := by omega
  have hc5 : ∀ b0 b1 b2 b3 b4 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (fun j => Fin.elim0 j))))) =
      mk5 b0 b1 b2 b3 b4 := by
    intro b0 b1 b2 b3 b4; funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl
  simp only [sumLevel, hc5] at hS3_le
  have hbi : ∀ x : Fin 5 -> Bool, 0 ≤ r x ∧ r x ≤ 1 := fun x => by dsimp only [r]; cases g x <;> simp [boolToInt]
  have ht_eq : ∀ a b c : Fin 5, ∀ x : Fin 5 -> Bool,
      (∀ k : Fin 5, x k = (decide (k = a) || decide (k = b) || decide (k = c))) ->
      x = tripleVec 5 a b c := by
    intro a b c x h; funext k; exact h k
  have hperm : ∀ (a b c : Fin 5) (a' b' c' : Fin 5),
      (∀ k : Fin 5, (decide (k = a) || decide (k = b) || decide (k = c)) =
                    (decide (k = a') || decide (k = b') || decide (k = c'))) ->
      tripleVec 5 a b c = tripleVec 5 a' b' c' := by
    intro a b c a' b' c' h; funext k; exact h k
  -- Directly identify the 10 triples in `sumLevel 5 3 r`
  have e234 : mk5 false false true true true = tripleVec 5 2 3 4 := ht_eq 2 3 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e134 : mk5 false true false true true = tripleVec 5 1 3 4 := ht_eq 1 3 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e124 : mk5 false true true false true = tripleVec 5 1 2 4 := ht_eq 1 2 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e123 : mk5 false true true true false = tripleVec 5 1 2 3 := ht_eq 1 2 3 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e034 : mk5 true false false true true = tripleVec 5 0 3 4 := ht_eq 0 3 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e024 : mk5 true false true false true = tripleVec 5 0 2 4 := ht_eq 0 2 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e023 : mk5 true false true true false = tripleVec 5 0 2 3 := ht_eq 0 2 3 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e014 : mk5 true true false false true = tripleVec 5 0 1 4 := ht_eq 0 1 4 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e013 : mk5 true true false true false = tripleVec 5 0 1 3 := ht_eq 0 1 3 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  have e012 : mk5 true true true false false = tripleVec 5 0 1 2 := ht_eq 0 1 2 _ (fun k => by match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl)
  rw [e234, e134, e124, e123, e034, e024, e023, e014, e013, e012] at hS3_le
  have b0 := hbi (tripleVec 5 2 3 4); have b1 := hbi (tripleVec 5 1 3 4)
  have b2 := hbi (tripleVec 5 1 2 4); have b3 := hbi (tripleVec 5 1 2 3)
  have b4 := hbi (tripleVec 5 0 3 4); have b5 := hbi (tripleVec 5 0 2 4)
  have b6 := hbi (tripleVec 5 0 2 3); have b7 := hbi (tripleVec 5 0 1 4)
  have b8 := hbi (tripleVec 5 0 1 3); have b9 := hbi (tripleVec 5 0 1 2)
  have hcanon : ∀ (a b c : Fin 5), a ≠ b -> a ≠ c -> b ≠ c ->
      (g (tripleVec 5 a b c) = false) ∨
      (tripleVec 5 a b c = tripleVec 5 2 3 4) ∨ (tripleVec 5 a b c = tripleVec 5 1 3 4) ∨
      (tripleVec 5 a b c = tripleVec 5 1 2 4) ∨ (tripleVec 5 a b c = tripleVec 5 1 2 3) ∨
      (tripleVec 5 a b c = tripleVec 5 0 3 4) ∨ (tripleVec 5 a b c = tripleVec 5 0 2 4) ∨
      (tripleVec 5 a b c = tripleVec 5 0 2 3) ∨ (tripleVec 5 a b c = tripleVec 5 0 1 4) ∨
      (tripleVec 5 a b c = tripleVec 5 0 1 3) ∨ (tripleVec 5 a b c = tripleVec 5 0 1 2) := by
    intro a b c hab hac hbc
    right
    have hfin5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      intro x; have := x.isLt; rcases x with ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | _ + 5 => omega
    have hkill : ∀ (i j k : Fin 5), i ≠ j -> i ≠ k -> j ≠ k ->
        (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 1 ∧ k = 4) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 4) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨
        (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 4) ∨
        (i = 2 ∧ j = 3 ∧ k = 4) ->
        (tripleVec 5 i j k = tripleVec 5 2 3 4) ∨ (tripleVec 5 i j k = tripleVec 5 1 3 4) ∨
        (tripleVec 5 i j k = tripleVec 5 1 2 4) ∨ (tripleVec 5 i j k = tripleVec 5 1 2 3) ∨
        (tripleVec 5 i j k = tripleVec 5 0 3 4) ∨ (tripleVec 5 i j k = tripleVec 5 0 2 4) ∨
        (tripleVec 5 i j k = tripleVec 5 0 2 3) ∨ (tripleVec 5 i j k = tripleVec 5 0 1 4) ∨
        (tripleVec 5 i j k = tripleVec 5 0 1 3) ∨ (tripleVec 5 i j k = tripleVec 5 0 1 2) := by
      rintro i j k _ _ _ (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hsort : ∀ (x y z : Fin 5), x ≠ y -> x ≠ z -> y ≠ z ->
        (tripleVec 5 x y z = tripleVec 5 2 3 4) ∨ (tripleVec 5 x y z = tripleVec 5 1 3 4) ∨
        (tripleVec 5 x y z = tripleVec 5 1 2 4) ∨ (tripleVec 5 x y z = tripleVec 5 1 2 3) ∨
        (tripleVec 5 x y z = tripleVec 5 0 3 4) ∨ (tripleVec 5 x y z = tripleVec 5 0 2 4) ∨
        (tripleVec 5 x y z = tripleVec 5 0 2 3) ∨ (tripleVec 5 x y z = tripleVec 5 0 1 4) ∨
        (tripleVec 5 x y z = tripleVec 5 0 1 3) ∨ (tripleVec 5 x y z = tripleVec 5 0 1 2) := by
      intro x y z hxy hxz hyz
      have hs : ∀ (x' y' z' : Fin 5), tripleVec 5 x y z = tripleVec 5 x' y' z' ->
          (x' = 0 ∧ y' = 1 ∧ z' = 2) ∨ (x' = 0 ∧ y' = 1 ∧ z' = 3) ∨ (x' = 0 ∧ y' = 1 ∧ z' = 4) ∨
          (x' = 0 ∧ y' = 2 ∧ z' = 3) ∨ (x' = 0 ∧ y' = 2 ∧ z' = 4) ∨ (x' = 0 ∧ y' = 3 ∧ z' = 4) ∨
          (x' = 1 ∧ y' = 2 ∧ z' = 3) ∨ (x' = 1 ∧ y' = 2 ∧ z' = 4) ∨ (x' = 1 ∧ y' = 3 ∧ z' = 4) ∨
          (x' = 2 ∧ y' = 3 ∧ z' = 4) ->
          (tripleVec 5 x y z = tripleVec 5 2 3 4) ∨ (tripleVec 5 x y z = tripleVec 5 1 3 4) ∨
          (tripleVec 5 x y z = tripleVec 5 1 2 4) ∨ (tripleVec 5 x y z = tripleVec 5 1 2 3) ∨
          (tripleVec 5 x y z = tripleVec 5 0 3 4) ∨ (tripleVec 5 x y z = tripleVec 5 0 2 4) ∨
          (tripleVec 5 x y z = tripleVec 5 0 2 3) ∨ (tripleVec 5 x y z = tripleVec 5 0 1 4) ∨
          (tripleVec 5 x y z = tripleVec 5 0 1 3) ∨ (tripleVec 5 x y z = tripleVec 5 0 1 2) := by
        intro x' y' z' heq hc
        have := hkill x' y' z' (by rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
          (by rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide)
          (by rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide) hc
        rwa [← heq] at this
      have hsw12 : ∀ (p q r : Fin 5), tripleVec 5 p q r = tripleVec 5 q p r := fun p q r => hperm p q r q p r (fun k => by simp [Bool.or_comm, Bool.or_assoc])
      have hsw23 : ∀ (p q r : Fin 5), tripleVec 5 p q r = tripleVec 5 p r q := fun p q r => hperm p q r p r q (fun k => by simp [Bool.or_comm, Bool.or_left_comm, Bool.or_assoc])
      by_cases h1 : x.val < y.val
      · by_cases h2 : y.val < z.val
        · exact hs x y z rfl (by rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h1 (by decide)) | (exact absurd h2 (by decide)) | decide)
        · have h2' : z.val < y.val := by have : y.val ≠ z.val := fun h => hyz (Fin.ext h); omega
          by_cases h3 : x.val < z.val
          · exact hs x z y (hsw23 x y z) (by rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h3 (by decide)) | (exact absurd h2' (by decide)) | decide)
          · have h3' : z.val < x.val := by have : x.val ≠ z.val := fun h => hxz (Fin.ext h); omega
            exact hs z x y ((hsw23 x y z).trans (hsw12 x z y)) (by rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h3' (by decide)) | (exact absurd h1 (by decide)) | decide)
      · have h1' : y.val < x.val := by have : x.val ≠ y.val := fun h => hxy (Fin.ext h); omega
        by_cases h2 : x.val < z.val
        · exact hs y x z (hsw12 x y z) (by rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h1' (by decide)) | (exact absurd h2 (by decide)) | decide)
        · have h2' : z.val < x.val := by have : x.val ≠ z.val := fun h => hxz (Fin.ext h); omega
          by_cases h3 : y.val < z.val
          · exact hs y z x ((hsw12 x y z).trans (hsw23 y x z)) (by rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h3 (by decide)) | (exact absurd h2' (by decide)) | decide)
          · have h3' : z.val < y.val := by have : y.val ≠ z.val := fun h => hyz (Fin.ext h); omega
            exact hs z y x (((hsw12 x y z).trans (hsw23 y x z)).trans (hsw12 y z x)) (by rcases hfin5 z with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 y with rfl|rfl|rfl|rfl|rfl <;> rcases hfin5 x with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd h3' (by decide)) | (exact absurd h1' (by decide)) | decide)
    exact hsort a b c hab hac hbc
  -- Pick `v` outside the unique `true` triple (or `v = 0` if all 10 are `false`).
  have hcheck : ∀ (v : Fin 5) (a b c : Fin 5),
      g (tripleVec 5 a b c) = false -> r (tripleVec 5 a b c) = 0 := fun _ _ _ _ h => by simp [r, h, boolToInt]
  have hsum_zero : ∀ (t : Fin 5 -> Bool), r t = 0 -> g t = false := fun t h => by
    dsimp only [r] at h; cases hv : g t with | false => rfl | true => rw [hv] at h; simp [boolToInt] at h
  have hkill_triple : ∀ (v : Fin 5) (a b c : Fin 5), a ≠ v -> b ≠ v -> c ≠ v ->
      ∀ (i j k : Fin 5), (i = v ∨ j = v ∨ k = v) -> tripleVec 5 a b c = tripleVec 5 i j k -> False := by
    intro v a b c ha hb hc i j k hv he
    have h1 := congrFun he v
    have hl : tripleVec 5 a b c v = false := by simp [tripleVec, ha.symm, hb.symm, hc.symm]
    have hr : tripleVec 5 i j k v = true := by rcases hv with rfl|rfl|rfl <;> simp [tripleVec]
    rw [hl, hr] at h1; exact Bool.false_ne_true h1
  by_cases h0 : r (tripleVec 5 2 3 4) = 1
  · refine ⟨2, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 2 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · exact absurd he (fun h => hkill_triple 2 a b c ha hb hc 2 3 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h1 : r (tripleVec 5 1 3 4) = 1
  · refine ⟨1, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 1 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 1 a b c ha hb hc 1 3 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h2 : r (tripleVec 5 1 2 4) = 1
  · refine ⟨1, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 1 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 1 a b c ha hb hc 1 2 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h3 : r (tripleVec 5 1 2 3) = 1
  · refine ⟨1, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 1 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 1 a b c ha hb hc 1 2 3 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h4 : r (tripleVec 5 0 3 4) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 3 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h5 : r (tripleVec 5 0 2 4) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 2 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h6 : r (tripleVec 5 0 2 3) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 2 3 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h7 : r (tripleVec 5 0 1 4) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 1 4 (Or.inl rfl) h)
    all_goals (rw [he]; exact hsum_zero _ (by omega))
  by_cases h8 : r (tripleVec 5 0 1 3) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 1 3 (Or.inl rfl) h)
    · rw [he]; exact hsum_zero _ (by omega)
  by_cases h9 : r (tripleVec 5 0 1 2) = 1
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc ha hb hc => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · rw [he]; exact hsum_zero _ (by omega)
    · exact absurd he (fun h => hkill_triple 0 a b c ha hb hc 0 1 2 (Or.inl rfl) h)
  · refine ⟨0, u5_zero4_of_wt3_zero hg hg0 hg1 hg2 0 fun a b c hab hac hbc _ _ _ => ?_⟩
    rcases hcanon a b c hab hac hbc with hf | he | he | he | he | he | he | he | he | he | he
    · exact hf
    all_goals (rw [he]; exact hsum_zero _ (by omega))

/-- `A1a`: On `Fin 6`, if every weight-2 edge is incident to `c` (a star centered at `c`),
    then fixing `x_c = false` leaves a `Fin 5` function with no edges, so by
    `u5_no_edge_has_zero_4` there exists `v ≠ c` such that `x_c = false ∧ x_v = false -> u x = false`. -/
theorem u6_star_has_zero_4 {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (c : Fin 6)
    (hstar : ∀ i j : Fin 6, i ≠ j -> i ≠ c -> j ≠ c -> u (pairVec 6 i j) = false) :
    ∃ v : Fin 6, v ≠ c ∧ ∀ x : Fin 6 -> Bool, x c = false -> x v = false -> u x = false := by
  let emb : Fin 5 -> Fin 6 := fun i =>
    if i.val < c.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hemb_ne : ∀ i : Fin 5, emb i ≠ c := by
    intro i h; dsimp only [emb] at h
    by_cases hlt : i.val < c.val
    · rw [ite_eq_left hlt] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [ite_eq_right hlt] at h; have := congrArg Fin.val h; dsimp only at this; omega
  have hemb_inj : ∀ i j : Fin 5, emb i = emb j -> i = j := by
    intro i j h; dsimp only [emb] at h
    by_cases hi : i.val < c.val <;> by_cases hj : j.val < c.val
    · rw [ite_eq_left hi, ite_eq_left hj] at h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext this
    · rw [ite_eq_left hi, ite_eq_right hj] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [ite_eq_right hi, ite_eq_left hj] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [ite_eq_right hi, ite_eq_right hj] at h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
  have hcov : ∀ k : Fin 6, k = c ∨ ∃ i : Fin 5, k = emb i := by
    intro k
    by_cases hk : k = c
    · exact Or.inl hk
    · right
      by_cases hlt : k.val < c.val
      · refine ⟨⟨k.val, by omega⟩, ?_⟩; apply Fin.ext; dsimp only [emb]; rw [ite_eq_left hlt]
      · have hgt : c.val < k.val := by have : k.val ≠ c.val := fun h => hk (Fin.ext h); omega
        refine ⟨⟨k.val - 1, by omega⟩, ?_⟩; apply Fin.ext; dsimp only [emb]; rw [ite_eq_right (by omega)]; dsimp only; omega
  exact by
    let phi' : Fin 6 -> SubstVal 5 := fun k =>
      if k = emb 0 then SubstVal.var 0
      else if k = emb 1 then SubstVal.var 1
      else if k = emb 2 then SubstVal.var 2
      else if k = emb 3 then SubstVal.var 3
      else if k = emb 4 then SubstVal.var 4
      else SubstVal.constFalse
    let g : (Fin 5 -> Bool) -> Bool := fun y => u (fun k => evalSubstVal (phi' k) y)
    have hg : BoolHasDegLe 3 g := hasDegLe_subst phi' hu
    have hphi_emb : ∀ (y : Fin 5 -> Bool) (i : Fin 5), evalSubstVal (phi' (emb i)) y = y i := by
      intro y i; dsimp only [phi']
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        have := i.isLt; rcases i with ⟨n, hn⟩
        match n with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | _ + 5 => omega
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · simp [evalSubstVal]
      · have h0 : emb 1 ≠ emb 0 := fun h => by have := hemb_inj 1 0 h; omega
        simp [h0, evalSubstVal]
      · have h0 : emb 2 ≠ emb 0 := fun h => by have := hemb_inj 2 0 h; omega
        have h1 : emb 2 ≠ emb 1 := fun h => by have := hemb_inj 2 1 h; omega
        simp [h0, h1, evalSubstVal]
      · have h0 : emb 3 ≠ emb 0 := fun h => by have := hemb_inj 3 0 h; omega
        have h1 : emb 3 ≠ emb 1 := fun h => by have := hemb_inj 3 1 h; omega
        have h2 : emb 3 ≠ emb 2 := fun h => by have := hemb_inj 3 2 h; omega
        simp [h0, h1, h2, evalSubstVal]
      · have h0 : emb 4 ≠ emb 0 := fun h => by have := hemb_inj 4 0 h; omega
        have h1 : emb 4 ≠ emb 1 := fun h => by have := hemb_inj 4 1 h; omega
        have h2 : emb 4 ≠ emb 2 := fun h => by have := hemb_inj 4 2 h; omega
        have h3 : emb 4 ≠ emb 3 := fun h => by have := hemb_inj 4 3 h; omega
        simp [h0, h1, h2, h3, evalSubstVal]
    have hphi_c : ∀ y : Fin 5 -> Bool, evalSubstVal (phi' c) y = false := by
      intro y; dsimp only [phi']
      simp [(hemb_ne 0).symm, (hemb_ne 1).symm, (hemb_ne 2).symm, (hemb_ne 3).symm, (hemb_ne 4).symm, evalSubstVal]
    have hg0 : g (fun _ => false) = false := by
      dsimp only [g]
      have : (fun k => evalSubstVal (phi' k) (fun _ => false)) = (fun _ => false) := by
        funext k; rcases hcov k with rfl | ⟨i, rfl⟩
        · exact hphi_c _
        · exact hphi_emb _ i
      rw [this, hu0]
    have hg1 : ∀ i : Fin 5, g (unitVec 5 i) = false := by
      intro i; dsimp only [g]
      have : (fun k => evalSubstVal (phi' k) (unitVec 5 i)) = unitVec 6 (emb i) := by
        funext k; rcases hcov k with rfl | ⟨j, rfl⟩
        · rw [hphi_c]; simp [unitVec, (hemb_ne i).symm]
        · rw [hphi_emb]; simp only [unitVec]
          by_cases hji : j = i
          · subst hji; simp
          · have : emb j ≠ emb i := fun h => hji (hemb_inj j i h)
            simp [hji, this]
      rw [this, hu1 (emb i)]
    have hg2 : ∀ i j : Fin 5, i ≠ j -> g (pairVec 5 i j) = false := by
      intro i j hij; dsimp only [g]
      have : (fun k => evalSubstVal (phi' k) (pairVec 5 i j)) = pairVec 6 (emb i) (emb j) := by
        funext k; rcases hcov k with rfl | ⟨m, rfl⟩
        · rw [hphi_c]; simp [pairVec, (hemb_ne i).symm, (hemb_ne j).symm]
        · rw [hphi_emb]; simp only [pairVec]
          have hmi : (emb m = emb i) ↔ (m = i) := ⟨hemb_inj m i, fun h => by subst h; rfl⟩
          have hmj : (emb m = emb j) ↔ (m = j) := ⟨hemb_inj m j, fun h => by subst h; rfl⟩
          simp [hmi, hmj]
      rw [this, hstar (emb i) (emb j) (fun h => hij (hemb_inj i j h)) (hemb_ne i) (hemb_ne j)]
    rcases u5_no_edge_has_zero_4 hg hg0 hg1 hg2 with ⟨v5, hv5⟩
    refine ⟨emb v5, hemb_ne v5, fun x hxc hxv => ?_⟩
    let y : Fin 5 -> Bool := fun i => x (emb i)
    have hxy : (fun k => evalSubstVal (phi' k) y) = x := by
      funext k; rcases hcov k with rfl | ⟨i, rfl⟩
      · rw [hphi_c, hxc]
      · rw [hphi_emb]
    have := hv5 y hxv
    dsimp only [g] at this
    rwa [hxy] at this


/-- Alternating sum of weight levels `0..5` vanishes for `deg ≤ 3` on `Fin 5`. -/
theorem deg3_alt_sum_5 {r : (Fin 5 -> Bool) -> Int} (hr : HasDegLe 3 r) :
    sumLevel 5 0 r - sumLevel 5 1 r + sumLevel 5 2 r - sumLevel 5 3 r + sumLevel 5 4 r - sumLevel 5 5 r = 0 := by
  have h := sumLevel_lincomb_zero 5 3 [(1, 0), (-1, 1), (1, 2), (-1, 3), (1, 4), (-1, 5)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- `deg3_alt_sum_5` specialized to any 5-subset of `Fin 6` (with the 6th coordinate `false`). -/
theorem deg3_alt_sum_5_sub6 {g : (Fin 6 -> Bool) -> Bool} (hg : BoolHasDegLe 3 g)
    (c0 c1 c2 c3 c4 : Fin 6) :
    let r : (Fin 6 -> Bool) -> Int := fun x => boolToInt (g x)
    let sub : Bool -> Bool -> Bool -> Bool -> Bool -> Fin 6 -> Bool := fun b0 b1 b2 b3 b4 k =>
      if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2
      else if k = c3 then b3 else if k = c4 then b4 else false
    r (sub false false false false false)
    - (r (sub true false false false false) + r (sub false true false false false) +
       r (sub false false true false false) + r (sub false false false true false) +
       r (sub false false false false true))
    + (r (sub true true false false false) + r (sub true false true false false) +
       r (sub true false false true false) + r (sub true false false false true) +
       r (sub false true true false false) + r (sub false true false true false) +
       r (sub false true false false true) + r (sub false false true true false) +
       r (sub false false true false true) + r (sub false false false true true))
    - (r (sub true true true false false) + r (sub true true false true false) +
       r (sub true true false false true) + r (sub true false true true false) +
       r (sub true false true false true) + r (sub true false false true true) +
       r (sub false true true true false) + r (sub false true true false true) +
       r (sub false true false true true) + r (sub false false true true true))
    + (r (sub true true true true false) + r (sub true true true false true) +
       r (sub true true false true true) + r (sub true false true true true) +
       r (sub false true true true true))
    - r (sub true true true true true) = 0 := by
  intro r sub
  let phi : Fin 6 -> SubstVal 5 := fun k =>
    if k = c0 then SubstVal.var 0 else if k = c1 then SubstVal.var 1
    else if k = c2 then SubstVal.var 2 else if k = c3 then SubstVal.var 3
    else if k = c4 then SubstVal.var 4 else SubstVal.constFalse
  let g5 : (Fin 5 -> Bool) -> Bool := fun y => g (fun k => evalSubstVal (phi k) y)
  have hg5 : BoolHasDegLe 3 g5 := hasDegLe_subst phi hg
  have h := deg3_alt_sum_5 hg5
  have hc5 : ∀ b0 b1 b2 b3 b4 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (fun j => Fin.elim0 j))))) =
      mk5 b0 b1 b2 b3 b4 := by
    intro b0 b1 b2 b3 b4; funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl
  have hev : ∀ b0 b1 b2 b3 b4 : Bool,
      (fun k : Fin 6 => evalSubstVal (phi k) (mk5 b0 b1 b2 b3 b4)) = sub b0 b1 b2 b3 b4 := by
    intro b0 b1 b2 b3 b4; funext k; dsimp only [phi, sub]
    by_cases h0 : k = c0
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : k = c1
      · rw [ite_eq_left h1, ite_eq_left h1]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : k = c2
        · rw [ite_eq_left h2, ite_eq_left h2]; rfl
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : k = c3
          · rw [ite_eq_left h3, ite_eq_left h3]; rfl
          · rw [ite_eq_right h3, ite_eq_right h3]
            by_cases h4 : k = c4
            · rw [ite_eq_left h4, ite_eq_left h4]; rfl
            · rw [ite_eq_right h4, ite_eq_right h4]; rfl
  have hbool : ∀ b0 b1 b2 b3 b4 : Bool, boolToInt (g5 (mk5 b0 b1 b2 b3 b4)) = r (sub b0 b1 b2 b3 b4) := by
    intro b0 b1 b2 b3 b4; dsimp only [g5, r]; rw [hev]
  simp only [sumLevel, hc5, hbool] at h
  omega

/-- Helper: `deg3_alt_sum_4_sub6` written with `mk6` directly for concrete 4-subsets. -/
private theorem alt4_6 {u : (Fin 6 -> Bool) -> Bool} (hu : BoolHasDegLe 3 u)
    (c0 c1 c2 c3 : Fin 6)
    (_ : c0 ≠ c1) (_ : c0 ≠ c2) (_ : c0 ≠ c3) (_ : c1 ≠ c2) (_ : c1 ≠ c3) (_ : c2 ≠ c3) :
    let r := fun x => boolToInt (u x)
    let p := fun b0 b1 b2 b3 : Bool => fun k : Fin 6 =>
      if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else false
    r (p false false false false)
    - (r (p true false false false) + r (p false true false false) + r (p false false true false) + r (p false false false true))
    + (r (p true true false false) + r (p true false true false) + r (p true false false true) +
       r (p false true true false) + r (p false true false true) + r (p false false true true))
    - (r (p true true true false) + r (p true true false true) + r (p true false true true) + r (p false true true true))
    + r (p true true true true) = 0 := by
  intro r p
  let phi : Fin 6 -> SubstVal 4 := fun k =>
    if k = c0 then SubstVal.var 0 else if k = c1 then SubstVal.var 1
    else if k = c2 then SubstVal.var 2 else if k = c3 then SubstVal.var 3 else SubstVal.constFalse
  let g4 : (Fin 4 -> Bool) -> Bool := fun y => u (fun k => evalSubstVal (phi k) y)
  have halt := deg3_alt_sum_4_bool (hasDegLe_subst phi hu)
  have hev : ∀ b0 b1 b2 b3 : Bool,
      (fun k : Fin 6 => evalSubstVal (phi k) (fun i : Fin 4 =>
        match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3)) = p b0 b1 b2 b3 := by
    intro b0 b1 b2 b3; funext k; dsimp only [phi, p]
    by_cases h0 : k = c0
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : k = c1
      · rw [ite_eq_left h1, ite_eq_left h1]; rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : k = c2
        · rw [ite_eq_left h2, ite_eq_left h2]; rfl
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : k = c3
          · rw [ite_eq_left h3, ite_eq_left h3]; rfl
          · rw [ite_eq_right h3, ite_eq_right h3]; rfl
  dsimp only at halt
  simp only [hev] at halt
  exact halt

/-- `A1b` helper: exact symmetric identity for triangle `{0,1,2}` on `Fin 6` (proving `u(345)=1` forces at most 1 edge). -/
theorem u6_tri_u345_false_of_two_edges {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (htri : ∀ i j : Fin 6, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) -> u (pairVec 6 i j) = false)
    (htwo : sumLevel 6 2 (fun x => boolToInt (u x)) ≥ 2) :
    u (mk6 false false false true true true) = false := by
  -- Use `mk6` normalizer for `alt4_6` and `deg3_alt_sum_5_sub6`
  let r := fun x : Fin 6 -> Bool => boolToInt (u x)
  have hbi : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x => by dsimp only [r]; cases u x <;> simp [boolToInt]
  have hz0 : r (mk6 false false false false false false) = 0 := by
    have : mk6 false false false false false false = (fun _ => false) := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    rw [this]; simp [r, hu0, boolToInt]
  have hunit : ∀ (i : Fin 6) b0 b1 b2 b3 b4 b5, mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 i -> r (mk6 b0 b1 b2 b3 b4 b5) = 0 := by
    intro i _ _ _ _ _ _ h; rw [h]; simp [r, hu1 i, boolToInt]
  have hpair0 : ∀ (i j : Fin 6) b0 b1 b2 b3 b4 b5, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) ->
      mk6 b0 b1 b2 b3 b4 b5 = pairVec 6 i j -> r (mk6 b0 b1 b2 b3 b4 b5) = 0 := by
    intro i j _ _ _ _ _ _ hij hn h; rw [h]; simp [r, htri i j hij hn, boolToInt]
  have h100000 := hunit 0 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010000 := hunit 1 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001000 := hunit 2 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000100 := hunit 3 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000010 := hunit 4 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000001 := hunit 5 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100100 := hpair0 0 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100010 := hpair0 0 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100001 := hpair0 0 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010100 := hpair0 1 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010010 := hpair0 1 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010001 := hpair0 1 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001100 := hpair0 2 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001010 := hpair0 2 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001001 := hpair0 2 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000110 := hpair0 3 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000101 := hpair0 3 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000011 := hpair0 4 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  -- Express S_2 in terms of u01, u02, u12
  have hc6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (consVec b5 (fun j => Fin.elim0 j)))))) =
      mk6 b0 b1 b2 b3 b4 b5 := by
    intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hS2 : sumLevel 6 2 r =
      r (mk6 true true false false false false) +
      r (mk6 true false true false false false) +
      r (mk6 false true true false false false) := by
    simp only [sumLevel, hc6]
    rw [h100100, h100010, h100001, h010100, h010010, h010001, h001100, h001010, h001001, h000110, h000101, h000011]
    omega
  -- Instantiate the 21 alternating-sum equations
  have a0123 := alt4_6 hu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0124 := alt4_6 hu 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0125 := alt4_6 hu 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0134 := alt4_6 hu 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0135 := alt4_6 hu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0145 := alt4_6 hu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0234 := alt4_6 hu 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0235 := alt4_6 hu 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0245 := alt4_6 hu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0345 := alt4_6 hu 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1234 := alt4_6 hu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1235 := alt4_6 hu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1245 := alt4_6 hu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1345 := alt4_6 hu 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2345 := alt4_6 hu 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a01234 := deg3_alt_sum_5_sub6 hu 0 1 2 3 4
  have a01235 := deg3_alt_sum_5_sub6 hu 0 1 2 3 5
  have a01245 := deg3_alt_sum_5_sub6 hu 0 1 2 4 5
  have a01345 := deg3_alt_sum_5_sub6 hu 0 1 3 4 5
  have a02345 := deg3_alt_sum_5_sub6 hu 0 2 3 4 5
  have a12345 := deg3_alt_sum_5_sub6 hu 1 2 3 4 5
  -- Rewrite all subset functions to `mk6`
  have hmk : ∀ (c0 c1 c2 c3 : Fin 6) b0 b1 b2 b3,
      (fun k : Fin 6 => if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else false) =
      mk6 (if (0:Fin 6)=c0 then b0 else if (0:Fin 6)=c1 then b1 else if (0:Fin 6)=c2 then b2 else if (0:Fin 6)=c3 then b3 else false)
          (if (1:Fin 6)=c0 then b0 else if (1:Fin 6)=c1 then b1 else if (1:Fin 6)=c2 then b2 else if (1:Fin 6)=c3 then b3 else false)
          (if (2:Fin 6)=c0 then b0 else if (2:Fin 6)=c1 then b1 else if (2:Fin 6)=c2 then b2 else if (2:Fin 6)=c3 then b3 else false)
          (if (3:Fin 6)=c0 then b0 else if (3:Fin 6)=c1 then b1 else if (3:Fin 6)=c2 then b2 else if (3:Fin 6)=c3 then b3 else false)
          (if (4:Fin 6)=c0 then b0 else if (4:Fin 6)=c1 then b1 else if (4:Fin 6)=c2 then b2 else if (4:Fin 6)=c3 then b3 else false)
          (if (5:Fin 6)=c0 then b0 else if (5:Fin 6)=c1 then b1 else if (5:Fin 6)=c2 then b2 else if (5:Fin 6)=c3 then b3 else false) := by
    intro c0 c1 c2 c3 b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hmk5 : ∀ (c0 c1 c2 c3 c4 : Fin 6) b0 b1 b2 b3 b4,
      (fun k : Fin 6 => if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else if k = c4 then b4 else false) =
      mk6 (if (0:Fin 6)=c0 then b0 else if (0:Fin 6)=c1 then b1 else if (0:Fin 6)=c2 then b2 else if (0:Fin 6)=c3 then b3 else if (0:Fin 6)=c4 then b4 else false)
          (if (1:Fin 6)=c0 then b0 else if (1:Fin 6)=c1 then b1 else if (1:Fin 6)=c2 then b2 else if (1:Fin 6)=c3 then b3 else if (1:Fin 6)=c4 then b4 else false)
          (if (2:Fin 6)=c0 then b0 else if (2:Fin 6)=c1 then b1 else if (2:Fin 6)=c2 then b2 else if (2:Fin 6)=c3 then b3 else if (2:Fin 6)=c4 then b4 else false)
          (if (3:Fin 6)=c0 then b0 else if (3:Fin 6)=c1 then b1 else if (3:Fin 6)=c2 then b2 else if (3:Fin 6)=c3 then b3 else if (3:Fin 6)=c4 then b4 else false)
          (if (4:Fin 6)=c0 then b0 else if (4:Fin 6)=c1 then b1 else if (4:Fin 6)=c2 then b2 else if (4:Fin 6)=c3 then b3 else if (4:Fin 6)=c4 then b4 else false)
          (if (5:Fin 6)=c0 then b0 else if (5:Fin 6)=c1 then b1 else if (5:Fin 6)=c2 then b2 else if (5:Fin 6)=c3 then b3 else if (5:Fin 6)=c4 then b4 else false) := by
    intro c0 c1 c2 c3 c4 b0 b1 b2 b3 b4; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  simp only [hmk, Fin.isValue, Fin.reduceEq, ↓reduceIte] at a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345
  simp only [hmk5, Fin.isValue, Fin.reduceEq, ↓reduceIte] at a01234 a01235 a01245 a01345 a02345 a12345
  --  a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
  dsimp only [r] at *
  simp only [hz0, h100000, h010000, h001000, h000100, h000010, h000001,
    h100100, h100010, h100001, h010100, h010010, h010001, h001100, h001010, h001001, h000110, h000101, h000011]
    at a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
  -- Bounds for the terms appearing in the symmetric Farkas identity
  have b_012 := hbi (mk6 true true true false false false)
  have b_01345 := hbi (mk6 true true false true true true)
  have b_02345 := hbi (mk6 true false true true true true)
  have b_12345 := hbi (mk6 false true true true true true)
  have b_01100 := hbi (mk6 true false false true true false)
  have b_01010 := hbi (mk6 true false false true false true)
  have b_00110 := hbi (mk6 true false false false true true)
  have b_11100 := hbi (mk6 false true false true true false)
  have b_11010 := hbi (mk6 false true false true false true)
  have b_10110 := hbi (mk6 false true false false true true)
  have b_21100 := hbi (mk6 false false true true true false)
  have b_21010 := hbi (mk6 false false true true false true)
  have b_20110 := hbi (mk6 false false true false true true)
  have b_01234 := hbi (mk6 true true true true true false)
  have b_01235 := hbi (mk6 true true true true false true)
  have b_01245 := hbi (mk6 true true true false true true)
  -- The symmetric combination directly yields:
  -- 6*u(345) + 3*sum(kab) + 2*(u01+u02+u12) + sum(012ab) = 3*u(012) + 2*(u01345+u02345+u12345) <= 9
  cases hv : u (mk6 false false false true true true) with
  | false => rfl
  | true =>
    have h345 : boolToInt (u (mk6 false false false true true true)) = 1 := by simp [hv, boolToInt]
    have hsum_id :
        6 * boolToInt (u (mk6 false false false true true true))
        + 3 * (boolToInt (u (mk6 true false false true true false)) +
               boolToInt (u (mk6 true false false true false true)) +
               boolToInt (u (mk6 true false false false true true)) +
               boolToInt (u (mk6 false true false true true false)) +
               boolToInt (u (mk6 false true false true false true)) +
               boolToInt (u (mk6 false true false false true true)) +
               boolToInt (u (mk6 false false true true true false)) +
               boolToInt (u (mk6 false false true true false true)) +
               boolToInt (u (mk6 false false true false true true)))
        + 2 * (boolToInt (u (mk6 true true false false false false)) +
               boolToInt (u (mk6 true false true false false false)) +
               boolToInt (u (mk6 false true true false false false)))
        + (boolToInt (u (mk6 true true true true true false)) +
           boolToInt (u (mk6 true true true true false true)) +
           boolToInt (u (mk6 true true true false true true)))
        - 3 * boolToInt (u (mk6 true true true false false false))
        - 2 * (boolToInt (u (mk6 true true false true true true)) +
               boolToInt (u (mk6 true false true true true true)) +
               boolToInt (u (mk6 false true true true true true))) = 0 := by
      -- Combine the 21 alternating-sum equations using exact Farkas coefficients
      have hc : ∀ {x : Int}, x = 0 -> ∀ (c : Int), c * x = 0 := fun h c => by rw [h, Int.mul_zero]
      have ha : ∀ {x y : Int}, x = 0 -> y = 0 -> x + y = 0 := fun hx hy => by rw [hx, hy]; rfl
      have hlin :=
        ha (ha (ha (ha (hc a0123 2) (hc a0124 2)) (hc a0125 2))
               (ha (ha (ha (hc a0134 (-1)) (hc a0135 (-1))) (hc a0145 (-1)))
                   (ha (ha (hc a0234 (-1)) (hc a0235 (-1))) (hc a0245 (-1)))))
           (ha (ha (ha (hc a1234 (-1)) (hc a1235 (-1))) (hc a1245 (-1)))
               (ha (ha (ha (hc a0345 (-4)) (hc a1345 (-4))) (hc a2345 (-4)))
                   (ha (ha (ha (hc a01234 (-1)) (hc a01235 (-1))) (hc a01245 (-1)))
                       (ha (ha (hc a01345 2) (hc a02345 2)) (hc a12345 2)))))
      clear hc ha a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
      omega
    clear a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
    omega


/-- Helper: on `Fin 6`, if `u` has `deg ≤ 3`, vanishes on weight `≤ 1` and all edges outside `{0,1,2}`,
    and `u(345) = false`, then at least one of `u(0345), u(1345), u(2345)` is `false`. -/
theorem u6_tri_exists_wt4_false {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (htri : ∀ i j : Fin 6, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) -> u (pairVec 6 i j) = false)
    (h345 : u (mk6 false false false true true true) = false) :
    u (mk6 true false false true true true) = false ∨
    u (mk6 false true false true true true) = false ∨
    u (mk6 false false true true true true) = false := by
  let r := fun x : Fin 6 -> Bool => boolToInt (u x)
  have hbi : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x => by dsimp only [r]; cases u x <;> simp [boolToInt]
  have hz0 : boolToInt (u (mk6 false false false false false false)) = 0 := by
    have : mk6 false false false false false false = (fun _ => false) := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    rw [this]; simp [hu0, boolToInt]
  have hunit : ∀ (i : Fin 6) b0 b1 b2 b3 b4 b5, mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 i -> boolToInt (u (mk6 b0 b1 b2 b3 b4 b5)) = 0 := by
    intro i _ _ _ _ _ _ h; rw [h]; simp [hu1 i, boolToInt]
  have hpair0 : ∀ (i j : Fin 6) b0 b1 b2 b3 b4 b5, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) ->
      mk6 b0 b1 b2 b3 b4 b5 = pairVec 6 i j -> boolToInt (u (mk6 b0 b1 b2 b3 b4 b5)) = 0 := by
    intro i j _ _ _ _ _ _ hij hn h; rw [h]; simp [htri i j hij hn, boolToInt]
  have h100000 := hunit 0 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010000 := hunit 1 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001000 := hunit 2 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000100 := hunit 3 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000010 := hunit 4 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000001 := hunit 5 _ _ _ _ _ _ (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100100 := hpair0 0 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100010 := hpair0 0 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h100001 := hpair0 0 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010100 := hpair0 1 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010010 := hpair0 1 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h010001 := hpair0 1 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001100 := hpair0 2 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001010 := hpair0 2 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h001001 := hpair0 2 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000110 := hpair0 3 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000101 := hpair0 3 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000011 := hpair0 4 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)
  have h000111 : boolToInt (u (mk6 false false false true true true)) = 0 := by simp [h345, boolToInt]
  have a0123 := alt4_6 hu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0124 := alt4_6 hu 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0125 := alt4_6 hu 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0134 := alt4_6 hu 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0135 := alt4_6 hu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0145 := alt4_6 hu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0234 := alt4_6 hu 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0235 := alt4_6 hu 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0245 := alt4_6 hu 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a0345 := alt4_6 hu 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1234 := alt4_6 hu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1235 := alt4_6 hu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1245 := alt4_6 hu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1345 := alt4_6 hu 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2345 := alt4_6 hu 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a01234 := deg3_alt_sum_5_sub6 hu 0 1 2 3 4
  have a01235 := deg3_alt_sum_5_sub6 hu 0 1 2 3 5
  have a01245 := deg3_alt_sum_5_sub6 hu 0 1 2 4 5
  have a01345 := deg3_alt_sum_5_sub6 hu 0 1 3 4 5
  have a02345 := deg3_alt_sum_5_sub6 hu 0 2 3 4 5
  have a12345 := deg3_alt_sum_5_sub6 hu 1 2 3 4 5
  have hmk : ∀ (c0 c1 c2 c3 : Fin 6) b0 b1 b2 b3,
      (fun k : Fin 6 => if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else false) =
      mk6 (if (0:Fin 6)=c0 then b0 else if (0:Fin 6)=c1 then b1 else if (0:Fin 6)=c2 then b2 else if (0:Fin 6)=c3 then b3 else false)
          (if (1:Fin 6)=c0 then b0 else if (1:Fin 6)=c1 then b1 else if (1:Fin 6)=c2 then b2 else if (1:Fin 6)=c3 then b3 else false)
          (if (2:Fin 6)=c0 then b0 else if (2:Fin 6)=c1 then b1 else if (2:Fin 6)=c2 then b2 else if (2:Fin 6)=c3 then b3 else false)
          (if (3:Fin 6)=c0 then b0 else if (3:Fin 6)=c1 then b1 else if (3:Fin 6)=c2 then b2 else if (3:Fin 6)=c3 then b3 else false)
          (if (4:Fin 6)=c0 then b0 else if (4:Fin 6)=c1 then b1 else if (4:Fin 6)=c2 then b2 else if (4:Fin 6)=c3 then b3 else false)
          (if (5:Fin 6)=c0 then b0 else if (5:Fin 6)=c1 then b1 else if (5:Fin 6)=c2 then b2 else if (5:Fin 6)=c3 then b3 else false) := by
    intro c0 c1 c2 c3 b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hmk5 : ∀ (c0 c1 c2 c3 c4 : Fin 6) b0 b1 b2 b3 b4,
      (fun k : Fin 6 => if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else if k = c4 then b4 else false) =
      mk6 (if (0:Fin 6)=c0 then b0 else if (0:Fin 6)=c1 then b1 else if (0:Fin 6)=c2 then b2 else if (0:Fin 6)=c3 then b3 else if (0:Fin 6)=c4 then b4 else false)
          (if (1:Fin 6)=c0 then b0 else if (1:Fin 6)=c1 then b1 else if (1:Fin 6)=c2 then b2 else if (1:Fin 6)=c3 then b3 else if (1:Fin 6)=c4 then b4 else false)
          (if (2:Fin 6)=c0 then b0 else if (2:Fin 6)=c1 then b1 else if (2:Fin 6)=c2 then b2 else if (2:Fin 6)=c3 then b3 else if (2:Fin 6)=c4 then b4 else false)
          (if (3:Fin 6)=c0 then b0 else if (3:Fin 6)=c1 then b1 else if (3:Fin 6)=c2 then b2 else if (3:Fin 6)=c3 then b3 else if (3:Fin 6)=c4 then b4 else false)
          (if (4:Fin 6)=c0 then b0 else if (4:Fin 6)=c1 then b1 else if (4:Fin 6)=c2 then b2 else if (4:Fin 6)=c3 then b3 else if (4:Fin 6)=c4 then b4 else false)
          (if (5:Fin 6)=c0 then b0 else if (5:Fin 6)=c1 then b1 else if (5:Fin 6)=c2 then b2 else if (5:Fin 6)=c3 then b3 else if (5:Fin 6)=c4 then b4 else false) := by
    intro c0 c1 c2 c3 c4 b0 b1 b2 b3 b4; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  simp only [hmk, Fin.isValue, Fin.reduceEq, ↓reduceIte] at a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345
  simp only [hmk5, Fin.isValue, Fin.reduceEq, ↓reduceIte] at a01234 a01235 a01245 a01345 a02345 a12345
  dsimp only [r] at *
  simp only [hz0, h100000, h010000, h001000, h000100, h000010, h000001,
    h100100, h100010, h100001, h010100, h010010, h010001, h001100, h001010, h001001, h000110, h000101, h000011, h000111]
    at a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
  by_cases h0 : u (mk6 true false false true true true) = false
  · exact Or.inl h0
  by_cases h1 : u (mk6 false true false true true true) = false
  · exact Or.inr (Or.inl h1)
  by_cases h2 : u (mk6 false false true true true true) = false
  · exact Or.inr (Or.inr h2)
  exfalso
  have v0 : boolToInt (u (mk6 true false false true true true)) = 1 := by cases hv : u (mk6 true false false true true true) with | false => exact absurd hv h0 | true => rfl
  have v1 : boolToInt (u (mk6 false true false true true true)) = 1 := by cases hv : u (mk6 false true false true true true) with | false => exact absurd hv h1 | true => rfl
  have v2 : boolToInt (u (mk6 false false true true true true)) = 1 := by cases hv : u (mk6 false false true true true true) with | false => exact absurd hv h2 | true => rfl
  have b_012 := hbi (mk6 true true true false false false)
  have b_01345 := hbi (mk6 true true false true true true)
  have b_02345 := hbi (mk6 true false true true true true)
  have b_12345 := hbi (mk6 false true true true true true)
  have b_013 := hbi (mk6 true true false true false false)
  have b_014 := hbi (mk6 true true false false true false)
  have b_015 := hbi (mk6 true true false false false true)
  have b_023 := hbi (mk6 true false true true false false)
  have b_024 := hbi (mk6 true false true false true false)
  have b_025 := hbi (mk6 true false true false false true)
  have b_123 := hbi (mk6 false true true true false false)
  have b_124 := hbi (mk6 false true true false true false)
  have b_125 := hbi (mk6 false true true false false true)
  have b_01234 := hbi (mk6 true true true true true false)
  have b_01235 := hbi (mk6 true true true true false true)
  have b_01245 := hbi (mk6 true true true false true true)
  have hsum_id :
      5 * (boolToInt (u (mk6 true false false true true true)) +
           boolToInt (u (mk6 false true false true true true)) +
           boolToInt (u (mk6 false false true true true true)))
      + (boolToInt (u (mk6 true true false true false false)) +
         boolToInt (u (mk6 true true false false true false)) +
         boolToInt (u (mk6 true true false false false true)) +
         boolToInt (u (mk6 true false true true false false)) +
         boolToInt (u (mk6 true false true false true false)) +
         boolToInt (u (mk6 true false true false false true)) +
         boolToInt (u (mk6 false true true true false false)) +
         boolToInt (u (mk6 false true true false true false)) +
         boolToInt (u (mk6 false true true false false true)))
      + (boolToInt (u (mk6 true true true true true false)) +
         boolToInt (u (mk6 true true true true false true)) +
         boolToInt (u (mk6 true true true false true true)))
      - 3 * boolToInt (u (mk6 true true true false false false))
      - 3 * (boolToInt (u (mk6 true true false true true true)) +
             boolToInt (u (mk6 true false true true true true)) +
             boolToInt (u (mk6 false true true true true true))) = 0 := by
    have hc : ∀ {x : Int}, x = 0 -> ∀ (c : Int), c * x = 0 := fun h c => by rw [h, Int.mul_zero]
    have ha : ∀ {x y : Int}, x = 0 -> y = 0 -> x + y = 0 := fun hx hy => by rw [hx, hy]; rfl
    have hlin :=
      ha (ha (ha (ha (hc a0123 2) (hc a0124 2)) (hc a0125 2))
             (ha (ha (ha (hc a0134 (-2)) (hc a0135 (-2))) (hc a0145 (-2)))
                 (ha (ha (hc a0234 (-2)) (hc a0235 (-2))) (hc a0245 (-2)))))
         (ha (ha (ha (hc a1234 (-2)) (hc a1235 (-2))) (hc a1245 (-2)))
             (ha (ha (ha (hc a0345 (-1)) (hc a1345 (-1))) (hc a2345 (-1)))
                 (ha (ha (ha (hc a01234 (-1)) (hc a01235 (-1))) (hc a01245 (-1)))
                     (ha (ha (hc a01345 3) (hc a02345 3)) (hc a12345 3)))))
    clear hc ha a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
    omega
  clear a0123 a0124 a0125 a0134 a0135 a0145 a0234 a0235 a0245 a0345 a1234 a1235 a1245 a1345 a2345 a01234 a01235 a01245 a01345 a02345 a12345
  omega


/-- Helper: on `Fin 6`, if `x_i = x_j = false` leaves 4 variables with no weight-`≤ 2` ones
    and the top point `false`, then `deg3_alt_sum_4_bool` forces the entire 4-subcube to be `false`. -/
theorem u6_zero4_of_no_edges_top_false {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (c0 c1 c2 c3 : Fin 6) (p0 p1 : Fin 6)
    (hc_ne : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3)
    (hp_ne : p0 ≠ p1)
    (hdisj : ∀ k : Fin 6, k = p0 ∨ k = p1 ∨ k = c0 ∨ k = c1 ∨ k = c2 ∨ k = c3)
    (hp0_not : p0 ≠ c0 ∧ p0 ≠ c1 ∧ p0 ≠ c2 ∧ p0 ≠ c3)
    (hp1_not : p1 ≠ c0 ∧ p1 ≠ c1 ∧ p1 ≠ c2 ∧ p1 ≠ c3)
    (he01 : u (pairVec 6 c0 c1) = false)
    (he02 : u (pairVec 6 c0 c2) = false)
    (he03 : u (pairVec 6 c0 c3) = false)
    (he12 : u (pairVec 6 c1 c2) = false)
    (he13 : u (pairVec 6 c1 c3) = false)
    (he23 : u (pairVec 6 c2 c3) = false)
    (htop : u (fun k => if k = c0 then true else if k = c1 then true else if k = c2 then true else if k = c3 then true else false) = false) :
    ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  intro x hxp0 hxp1
  let f4 := fun b0 b1 b2 b3 : Bool => fun k : Fin 6 =>
    if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else false
  have halt := alt4_6 hu c0 c1 c2 c3 hc_ne.1 hc_ne.2.1 hc_ne.2.2.1 hc_ne.2.2.2.1 hc_ne.2.2.2.2.1 hc_ne.2.2.2.2.2
  have hfeq : ∀ (f : Fin 6 -> Bool) b0 b1 b2 b3,
      f c0 = b0 -> f c1 = b1 -> f c2 = b2 -> f c3 = b3 -> f p0 = false -> f p1 = false ->
      f4 b0 b1 b2 b3 = f := by
    intro f b0 b1 b2 b3 h0 h1 h2 h3 hp0 hp1; funext k; dsimp only [f4]
    rcases hdisj k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hp0_not.1, hp0_not.2.1, hp0_not.2.2.1, hp0_not.2.2.2, hp0]
    · simp [hp1_not.1, hp1_not.2.1, hp1_not.2.2.1, hp1_not.2.2.2, hp1]
    · simp [h0]
    · simp [hc_ne.1.symm, h1]
    · simp [hc_ne.2.1.symm, hc_ne.2.2.2.1.symm, h2]
    · simp [hc_ne.2.2.1.symm, hc_ne.2.2.2.2.1.symm, hc_ne.2.2.2.2.2.symm, h3]
  have z0 := hfeq (fun _ => false) false false false false rfl rfl rfl rfl rfl rfl
  have z1000 := hfeq (unitVec 6 c0) true false false false (by simp [unitVec]) (by simp [unitVec, hc_ne.1.symm]) (by simp [unitVec, hc_ne.2.1.symm]) (by simp [unitVec, hc_ne.2.2.1.symm]) (by simp [unitVec, hp0_not.1]) (by simp [unitVec, hp1_not.1])
  have z0100 := hfeq (unitVec 6 c1) false true false false (by simp [unitVec, hc_ne.1]) (by simp [unitVec]) (by simp [unitVec, hc_ne.2.2.2.1.symm]) (by simp [unitVec, hc_ne.2.2.2.2.1.symm]) (by simp [unitVec, hp0_not.2.1]) (by simp [unitVec, hp1_not.2.1])
  have z0010 := hfeq (unitVec 6 c2) false false true false (by simp [unitVec, hc_ne.2.1]) (by simp [unitVec, hc_ne.2.2.2.1]) (by simp [unitVec]) (by simp [unitVec, hc_ne.2.2.2.2.2.symm]) (by simp [unitVec, hp0_not.2.2.1]) (by simp [unitVec, hp1_not.2.2.1])
  have z0001 := hfeq (unitVec 6 c3) false false false true (by simp [unitVec, hc_ne.2.2.1]) (by simp [unitVec, hc_ne.2.2.2.2.1]) (by simp [unitVec, hc_ne.2.2.2.2.2]) (by simp [unitVec]) (by simp [unitVec, hp0_not.2.2.2]) (by simp [unitVec, hp1_not.2.2.2])
  have z1100 := hfeq (pairVec 6 c0 c1) true true false false (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hc_ne.2.1.symm, hc_ne.2.2.2.1.symm]) (by simp [pairVec, hc_ne.2.2.1.symm, hc_ne.2.2.2.2.1.symm]) (by simp [pairVec, hp0_not.1, hp0_not.2.1]) (by simp [pairVec, hp1_not.1, hp1_not.2.1])
  have z1010 := hfeq (pairVec 6 c0 c2) true false true false (by simp [pairVec]) (by simp [pairVec, hc_ne.1.symm, hc_ne.2.2.2.1]) (by simp [pairVec]) (by simp [pairVec, hc_ne.2.2.1.symm, hc_ne.2.2.2.2.2.symm]) (by simp [pairVec, hp0_not.1, hp0_not.2.2.1]) (by simp [pairVec, hp1_not.1, hp1_not.2.2.1])
  have z1001 := hfeq (pairVec 6 c0 c3) true false false true (by simp [pairVec]) (by simp [pairVec, hc_ne.1.symm, hc_ne.2.2.2.2.1]) (by simp [pairVec, hc_ne.2.1.symm, hc_ne.2.2.2.2.2]) (by simp [pairVec]) (by simp [pairVec, hp0_not.1, hp0_not.2.2.2]) (by simp [pairVec, hp1_not.1, hp1_not.2.2.2])
  have z0110 := hfeq (pairVec 6 c1 c2) false true true false (by simp [pairVec, hc_ne.1, hc_ne.2.1]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hc_ne.2.2.2.2.1.symm, hc_ne.2.2.2.2.2.symm]) (by simp [pairVec, hp0_not.2.1, hp0_not.2.2.1]) (by simp [pairVec, hp1_not.2.1, hp1_not.2.2.1])
  have z0101 := hfeq (pairVec 6 c1 c3) false true false true (by simp [pairVec, hc_ne.1, hc_ne.2.2.1]) (by simp [pairVec]) (by simp [pairVec, hc_ne.2.2.2.1.symm, hc_ne.2.2.2.2.2]) (by simp [pairVec]) (by simp [pairVec, hp0_not.2.1, hp0_not.2.2.2]) (by simp [pairVec, hp1_not.2.1, hp1_not.2.2.2])
  have z0011 := hfeq (pairVec 6 c2 c3) false false true true (by simp [pairVec, hc_ne.2.1, hc_ne.2.2.1]) (by simp [pairVec, hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hp0_not.2.2.1, hp0_not.2.2.2]) (by simp [pairVec, hp1_not.2.2.1, hp1_not.2.2.2])
  have _ := hp_ne
  change boolToInt (u (f4 false false false false))
    - (boolToInt (u (f4 true false false false)) + boolToInt (u (f4 false true false false)) +
       boolToInt (u (f4 false false true false)) + boolToInt (u (f4 false false false true)))
    + (boolToInt (u (f4 true true false false)) + boolToInt (u (f4 true false true false)) +
       boolToInt (u (f4 true false false true)) + boolToInt (u (f4 false true true false)) +
       boolToInt (u (f4 false true false true)) + boolToInt (u (f4 false false true true)))
    - (boolToInt (u (f4 true true true false)) + boolToInt (u (f4 true true false true)) +
       boolToInt (u (f4 true false true true)) + boolToInt (u (f4 false true true true)))
    + boolToInt (u (f4 true true true true)) = 0 at halt
  rw [z0, z1000, z0100, z0010, z0001, z1100, z1010, z1001, z0110, z0101, z0011,
      hu0, hu1 c0, hu1 c1, hu1 c2, hu1 c3, he01, he02, he03, he12, he13, he23, htop] at halt
  have hbf : boolToInt false = 0 := rfl
  simp only [hbf] at halt
  have hbi : ∀ v, 0 ≤ boolToInt (u v) ∧ boolToInt (u v) ≤ 1 := fun v => by cases u v <;> simp [boolToInt]
  have b1 := hbi (f4 true true true false); have b2 := hbi (f4 true true false true)
  have b3 := hbi (f4 true false true true); have b4 := hbi (f4 false true true true)
  have hzero : ∀ v, boolToInt (u v) = 0 -> u v = false := fun v h => by
    cases hv : u v with | false => rfl | true => rw [hv] at h; simp [boolToInt] at h
  have ht1 : u (f4 true true true false) = false := hzero _ (by omega)
  have ht2 : u (f4 true true false true) = false := hzero _ (by omega)
  have ht3 : u (f4 true false true true) = false := hzero _ (by omega)
  have ht4 : u (f4 false true true true) = false := hzero _ (by omega)
  have hxeq : x = f4 (x c0) (x c1) (x c2) (x c3) := (hfeq x (x c0) (x c1) (x c2) (x c3) rfl rfl rfl rfl hxp0 hxp1).symm
  rw [hxeq]
  cases x c0 <;> cases x c1 <;> cases x c2 <;> cases x c3
  · rw [z0, hu0]
  · rw [z0001, hu1 c3]
  · rw [z0010, hu1 c2]
  · rw [z0011, he23]
  · rw [z0100, hu1 c1]
  · rw [z0101, he13]
  · rw [z0110, he12]
  · exact ht4
  · rw [z1000, hu1 c0]
  · rw [z1001, he03]
  · rw [z1010, he02]
  · exact ht3
  · rw [z1100, he01]
  · exact ht2
  · exact ht1
  · exact htop

/-- `A1b`: On `Fin 6`, if every weight-2 edge lies in the triangle `{0,1,2}`,
    then `u` has a zero 4-subcube `x_p0 = x_p1 = false -> u x = false`. -/
theorem u6_triangle_has_zero_4 {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (htri : ∀ i j : Fin 6, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) -> u (pairVec 6 i j) = false) :
    ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  let r := fun x : Fin 6 -> Bool => boolToInt (u x)
  have hc6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (consVec b5 (fun j => Fin.elim0 j)))))) =
      mk6 b0 b1 b2 b3 b4 b5 := by
    intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hpair0 : ∀ (i j : Fin 6) b0 b1 b2 b3 b4 b5, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) ->
      mk6 b0 b1 b2 b3 b4 b5 = pairVec 6 i j -> r (mk6 b0 b1 b2 b3 b4 b5) = 0 := by
    intro i j _ _ _ _ _ _ hij hn h; rw [h]; simp [r, htri i j hij hn, boolToInt]
  have hS2 : sumLevel 6 2 r =
      r (mk6 true true false false false false) +
      r (mk6 true false true false false false) +
      r (mk6 false true true false false false) := by
    simp only [sumLevel, hc6]
    simp only [hpair0 4 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 3 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 3 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 2 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 2 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 2 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 1 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 1 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 1 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 0 5 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 0 4 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl),
        hpair0 0 3 _ _ _ _ _ _ (by decide) (by decide) (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)]
    omega
  have hbi : ∀ x, 0 ≤ r x ∧ r x ≤ 1 := fun x => by dsimp only [r]; cases u x <;> simp [boolToInt]
  have h01_mk : mk6 true true false false false false = pairVec 6 0 1 := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have h02_mk : mk6 true false true false false false = pairVec 6 0 2 := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have h12_mk : mk6 false true true false false false = pairVec 6 1 2 := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  have hpair_sym : ∀ i j : Fin 6, pairVec 6 i j = pairVec 6 j i := fun i j => by funext k; simp [pairVec, Bool.or_comm]
  by_cases hle1 : sumLevel 6 2 r ≤ 1
  · -- At most 1 edge in {0,1,2} => star centered at 0 (if edge is 01 or 02) or 1 (if edge is 12)
    have b01 := hbi (mk6 true true false false false false)
    have b02 := hbi (mk6 true false true false false false)
    have b12 := hbi (mk6 false true true false false false)
    by_cases h12 : u (pairVec 6 1 2) = false
    · rcases u6_star_has_zero_4 hu hu0 hu1 0 (fun i j hij hi hj => by
        by_cases hlt : i.val < 3 ∧ j.val < 3
        · have : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
            rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩; omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h12
          · rw [hpair_sym]; exact h12
        · exact htri i j hij hlt) with ⟨v, hv, hzero⟩
      exact ⟨0, v, hv.symm, hzero⟩
    · have h12r : r (mk6 false true true false false false) = 1 := by
        rw [h12_mk]; dsimp only [r]; cases hv : u (pairVec 6 1 2) with | false => exact absurd hv h12 | true => rfl
      have h02 : u (pairVec 6 0 2) = false := by
        rw [← h02_mk]; cases hv : u (mk6 true false true false false false) with
        | false => rfl
        | true => have : r (mk6 true false true false false false) = 1 := by simp [r, hv, boolToInt]
                  omega
      rcases u6_star_has_zero_4 hu hu0 hu1 1 (fun i j hij hi hj => by
        by_cases hlt : i.val < 3 ∧ j.val < 3
        · have : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
            rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩; omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h02
          · rw [hpair_sym]; exact h02
        · exact htri i j hij hlt) with ⟨v, hv, hzero⟩
      exact ⟨1, v, hv.symm, hzero⟩
  · -- At least 2 edges => u(345) = false => one of u(0345), u(1345), u(2345) is false
    have htwo : sumLevel 6 2 r ≥ 2 := by omega
    have h345 := u6_tri_u345_false_of_two_edges hu hu0 hu1 htri htwo
    rcases u6_tri_exists_wt4_false hu hu0 hu1 htri h345 with h0 | h1 | h2
    · refine ⟨1, 2, by decide, u6_zero4_of_no_edges_top_false hu hu0 hu1 0 3 4 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (htri 0 3 (by decide) (by decide)) (htri 0 4 (by decide) (by decide)) (htri 0 5 (by decide) (by decide))
        (htri 3 4 (by decide) (by decide)) (htri 3 5 (by decide) (by decide)) (htri 4 5 (by decide) (by decide)) ?_⟩
      rw [show (fun k : Fin 6 => _) = mk6 true false false true true true from by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl]; exact h0
    · refine ⟨0, 2, by decide, u6_zero4_of_no_edges_top_false hu hu0 hu1 1 3 4 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (htri 1 3 (by decide) (by decide)) (htri 1 4 (by decide) (by decide)) (htri 1 5 (by decide) (by decide))
        (htri 3 4 (by decide) (by decide)) (htri 3 5 (by decide) (by decide)) (htri 4 5 (by decide) (by decide)) ?_⟩
      rw [show (fun k : Fin 6 => _) = mk6 false true false true true true from by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl]; exact h1
    · refine ⟨0, 1, by decide, u6_zero4_of_no_edges_top_false hu hu0 hu1 2 3 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (htri 2 3 (by decide) (by decide)) (htri 2 4 (by decide) (by decide)) (htri 2 5 (by decide) (by decide))
        (htri 3 4 (by decide) (by decide)) (htri 3 5 (by decide) (by decide)) (htri 4 5 (by decide) (by decide)) ?_⟩
      rw [show (fun k : Fin 6 => _) = mk6 false false true true true true from by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl]; exact h2


/-- Helper: permuting coordinates of `Fin 6` preserves `BoolHasDegLe 3`. -/
private theorem hasDegLe_perm6 {u : (Fin 6 -> Bool) -> Bool} (hu : BoolHasDegLe 3 u)
    (σ : Fin 6 -> Fin 6) : BoolHasDegLe 3 (fun x => u (fun i => x (σ i))) := by
  let phi : Fin 6 -> SubstVal 6 := fun i => SubstVal.var (σ i)
  exact hasDegLe_subst phi hu

/-- Helper: a `Nodup` list of elements in `Fin 6` has length `≤ 6`. -/
private theorem fin6_nodup_len_le (l : List (Fin 6)) (h : l.Nodup) : l.length ≤ 6 := by
  have : l.length ≤ (List.finRange 6).length :=
    List.Nodup.length_le_of_subset h (fun x _ => List.mem_finRange x)
  simpa using this

/-- `A1`: On `Fin 6`, if `u(0) = 0`, all weight-1 values are `0`, and `u` has no two disjoint
    weight-2 ones, then `u` has a zero 4-subcube `x_p0 = x_p1 = false -> u x = false`. -/
theorem u6_no_disj_edges_has_zero_4 {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (hnd : ∀ a b c d : Fin 6,
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      u (pairVec 6 a b) = true -> u (pairVec 6 c d) = false) :
    ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  have hpsym : ∀ i j : Fin 6, pairVec 6 i j = pairVec 6 j i := by
    intro i j; funext k; simp only [pairVec, Bool.or_comm]
  have hdisj : ∀ a b c d : Fin 6,
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      u (pairVec 6 a b) = true -> u (pairVec 6 c d) = true -> False := by
    intro a b c d h1 h2 h3 h4 h5 h6 he1 he2
    have := hnd a b c d h1 h2 h3 h4 h5 h6 he1
    rw [he2] at this; contradiction
  have nsymm : ∀ {x y : Fin 6}, x ≠ y -> y ≠ x := fun h heq => h heq.symm
  -- Case 1: there exists a triangle {a, b, c}
  by_cases htri_ex : ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      u (pairVec 6 a b) = true ∧ u (pairVec 6 a c) = true ∧ u (pairVec 6 b c) = true
  · rcases htri_ex with ⟨a, b, c, hab, hac, hbc, heab, heac, hebc⟩
    have hall_in : ∀ i j : Fin 6, i ≠ j ->
        ¬((i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c)) -> u (pairVec 6 i j) = false := by
      intro i j hij hnot
      cases hval : u (pairVec 6 i j) with
      | false => rfl
      | true =>
        exfalso
        by_cases hia : i = a
        · have hjb : j ≠ b := fun h => hnot ⟨Or.inl hia, Or.inr (Or.inl h)⟩
          have hjc : j ≠ c := fun h => hnot ⟨Or.inl hia, Or.inr (Or.inr h)⟩
          have hval' : u (pairVec 6 a j) = true := hia ▸ hval
          have hja : a ≠ j := hia ▸ hij
          exact hdisj b c a j hbc (nsymm hab) (nsymm hjb) (nsymm hac) (nsymm hjc) hja hebc hval'
        · by_cases hib : i = b
          · have hja : j ≠ a := fun h => hnot ⟨Or.inr (Or.inl hib), Or.inl h⟩
            have hjc : j ≠ c := fun h => hnot ⟨Or.inr (Or.inl hib), Or.inr (Or.inr h)⟩
            have hval' : u (pairVec 6 b j) = true := hib ▸ hval
            have hbj : b ≠ j := hib ▸ hij
            exact hdisj a c b j hac hab (nsymm hja) (nsymm hbc) (nsymm hjc) hbj heac hval'
          · by_cases hic : i = c
            · have hja : j ≠ a := fun h => hnot ⟨Or.inr (Or.inr hic), Or.inl h⟩
              have hjb : j ≠ b := fun h => hnot ⟨Or.inr (Or.inr hic), Or.inr (Or.inl h)⟩
              have hval' : u (pairVec 6 c j) = true := hic ▸ hval
              have hcj : c ≠ j := hic ▸ hij
              exact hdisj a b c j hab hac (nsymm hja) hbc (nsymm hjb) hcj heab hval'
            · by_cases hja : j = a
              · have hval' : u (pairVec 6 a i) = true := by rw [hpsym] at hval; exact hja ▸ hval
                exact hdisj b c a i hbc (nsymm hab) (nsymm hib) (nsymm hac) (nsymm hic) (nsymm hia) hebc hval'
              · by_cases hjb : j = b
                · have hval' : u (pairVec 6 b i) = true := by rw [hpsym] at hval; exact hjb ▸ hval
                  exact hdisj a c b i hac hab (nsymm hia) (nsymm hbc) (nsymm hic) (nsymm hib) heac hval'
                · by_cases hjc : j = c
                  · have hval' : u (pairVec 6 c i) = true := by rw [hpsym] at hval; exact hjc ▸ hval
                    exact hdisj a b c i hab hac (nsymm hia) hbc (nsymm hib) (nsymm hic) heab hval'
                  · exact hdisj a b i j hab (nsymm hia) (nsymm hja) (nsymm hib) (nsymm hjb) hij heab hval
    let rem : List (Fin 6) := (List.finRange 6).filter (fun k => decide (k ≠ a) && decide (k ≠ b) && decide (k ≠ c))
    have hrem_mem : ∀ k : Fin 6, k ≠ a -> k ≠ b -> k ≠ c -> k ∈ rem := by
      intro k hka hkb hkc
      simp only [rem, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hka, hkb⟩, hkc⟩
    have hrem_nodup : rem.Nodup := (List.nodup_finRange 6).filter _
    have hrem_sub : ∀ k ∈ rem, k ≠ a ∧ k ≠ b ∧ k ≠ c := by
      intro k hk
      simp only [rem, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    have hlen_rem : rem.length = 3 := by
      have hall : ∀ k : Fin 6, k ∈ [a, b, c] ++ rem := by
        intro k
        by_cases hka : k = a; · simp [hka]
        by_cases hkb : k = b; · simp [hkb]
        by_cases hkc : k = c; · simp [hkc]
        exact List.mem_append_right _ (hrem_mem k hka hkb hkc)
      have hnd_all : ([a, b, c] ++ rem).Nodup := by
        rw [List.nodup_append]
        refine ⟨by simp [hab, hac, hbc], hrem_nodup, ?_⟩
        intro x hx y hy hxy; subst hxy
        have ⟨ha', hb', hc'⟩ := hrem_sub x hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha' rfl
        · exact hb' rfl
        · exact hc' rfl
      have hle1 : ([a, b, c] ++ rem).length ≤ 6 := fin6_nodup_len_le _ hnd_all
      have hge1 : 6 ≤ ([a, b, c] ++ rem).length := by
        have := List.Nodup.length_le_of_subset (List.nodup_finRange 6) (fun k _ => hall k)
        simpa using this
      simp only [List.length_append, List.length_cons, List.length_nil] at hle1 hge1
      omega
    cases hrem_eq : rem with
    | nil => simp [hrem_eq] at hlen_rem
    | cons d r1 =>
      cases r1 with
      | nil => simp [hrem_eq] at hlen_rem
      | cons e r2 =>
        cases r2 with
        | nil => simp [hrem_eq] at hlen_rem
        | cons f r3 =>
          have hr3 : r3 = [] := by
            have := hlen_rem; simp [hrem_eq] at this; exact this
          subst hr3
          have hnd_rem : ([d, e, f] : List (Fin 6)).Nodup := by rw [← hrem_eq]; exact hrem_nodup
          have hde : d ≠ e := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_rem; exact fun h => hnd_rem.1 (Or.inl h)
          have hdf : d ≠ f := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_rem; exact fun h => hnd_rem.1 (Or.inr h)
          have hef : e ≠ f := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_rem; exact fun h => hnd_rem.2.1 h
          have ⟨hda, hdb, hdc⟩ := hrem_sub d (by rw [hrem_eq]; simp)
          have ⟨hea, heb, hec⟩ := hrem_sub e (by rw [hrem_eq]; simp)
          have ⟨hfa, hfb, hfc⟩ := hrem_sub f (by rw [hrem_eq]; simp)
          let σ : Fin 6 -> Fin 6 := fun i =>
            match i with
            | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
            | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
          have hσ_inj : Function.Injective σ := by
            intro i j h
            rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
            match iv, jv with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
            | 0, 1 => exact absurd h hab | 0, 2 => exact absurd h hac | 0, 3 => exact absurd h (nsymm hda)
            | 0, 4 => exact absurd h (nsymm hea) | 0, 5 => exact absurd h (nsymm hfa)
            | 1, 0 => exact absurd h (nsymm hab) | 1, 2 => exact absurd h hbc | 1, 3 => exact absurd h (nsymm hdb)
            | 1, 4 => exact absurd h (nsymm heb) | 1, 5 => exact absurd h (nsymm hfb)
            | 2, 0 => exact absurd h (nsymm hac) | 2, 1 => exact absurd h (nsymm hbc) | 2, 3 => exact absurd h (nsymm hdc)
            | 2, 4 => exact absurd h (nsymm hec) | 2, 5 => exact absurd h (nsymm hfc)
            | 3, 0 => exact absurd h hda | 3, 1 => exact absurd h hdb | 3, 2 => exact absurd h hdc
            | 3, 4 => exact absurd h hde | 3, 5 => exact absurd h hdf
            | 4, 0 => exact absurd h hea | 4, 1 => exact absurd h heb | 4, 2 => exact absurd h hec
            | 4, 3 => exact absurd h (nsymm hde) | 4, 5 => exact absurd h hef
            | 5, 0 => exact absurd h hfa | 5, 1 => exact absurd h hfb | 5, 2 => exact absurd h hfc
            | 5, 3 => exact absurd h (nsymm hdf) | 5, 4 => exact absurd h (nsymm hef)
          let τ : Fin 6 -> Fin 6 := fun k =>
            if k = a then 0 else if k = b then 1 else if k = c then 2
            else if k = d then 3 else if k = e then 4 else 5
          have hστ : ∀ k : Fin 6, σ (τ k) = k := by
            intro k; dsimp only [τ]
            by_cases h1 : k = a; · rw [ite_eq_left h1, h1]
            rw [ite_eq_right h1]
            by_cases h2 : k = b; · rw [ite_eq_left h2, h2]
            rw [ite_eq_right h2]
            by_cases h3 : k = c; · rw [ite_eq_left h3, h3]
            rw [ite_eq_right h3]
            have hm : k ∈ rem := hrem_mem k h1 h2 h3
            rw [hrem_eq] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · rw [ite_eq_left rfl]
            · rw [ite_eq_right (nsymm hde), ite_eq_left rfl]
            · rw [ite_eq_right (nsymm hdf), ite_eq_right (nsymm hef)]
          have hτσ : ∀ i : Fin 6, τ (σ i) = i := fun i => hσ_inj (by rw [hστ])
          let v : (Fin 6 -> Bool) -> Bool := fun y => u (fun k => y (τ k))
          have hv_deg : BoolHasDegLe 3 v := hasDegLe_perm6 hu τ
          have hv0 : v (fun _ => false) = false := hu0
          have hv1 : ∀ i : Fin 6, v (unitVec 6 i) = false := by
            intro i; dsimp only [v]
            have : (fun k : Fin 6 => unitVec 6 i (τ k)) = unitVec 6 (σ i) := by
              funext k; simp only [unitVec]
              by_cases h : k = σ i
              · subst h; rw [hτσ]; simp
              · have hne : τ k ≠ i := fun heq => h (by rw [← heq, hστ])
                simp [h, hne]
            rw [this]; exact hu1 (σ i)
          have hv_tri : ∀ i j : Fin 6, i ≠ j -> ¬(i.val < 3 ∧ j.val < 3) -> v (pairVec 6 i j) = false := by
            intro i j hij hnot; dsimp only [v]
            have : (fun k : Fin 6 => pairVec 6 i j (τ k)) = pairVec 6 (σ i) (σ j) := by
              funext k; simp only [pairVec]
              have h1 : decide (τ k = i) = decide (k = σ i) := by
                by_cases hk : k = σ i
                · subst hk; rw [hτσ]; simp
                · have hne : τ k ≠ i := fun heq => hk (by rw [← heq, hστ])
                  simp [hk, hne]
              have h2 : decide (τ k = j) = decide (k = σ j) := by
                by_cases hk : k = σ j
                · subst hk; rw [hτσ]; simp
                · have hne : τ k ≠ j := fun heq => hk (by rw [← heq, hστ])
                  simp [hk, hne]
              rw [h1, h2]
            rw [this]
            have hσ_mem : ∀ t : Fin 6, (σ t = a ∨ σ t = b ∨ σ t = c) -> t.val < 3 := by
              intro t ht; rcases t with ⟨tv, htv⟩
              match tv with
              | 0 | 1 | 2 => exact by dsimp only; omega
              | 3 => rcases ht with h | h | h; exact absurd h hda; exact absurd h hdb; exact absurd h hdc
              | 4 => rcases ht with h | h | h; exact absurd h hea; exact absurd h heb; exact absurd h hec
              | 5 => rcases ht with h | h | h; exact absurd h hfa; exact absurd h hfb; exact absurd h hfc
            exact hall_in (σ i) (σ j) (fun h => hij (hσ_inj h)) (fun ⟨h1, h2⟩ => hnot ⟨hσ_mem i h1, hσ_mem j h2⟩)
          rcases u6_triangle_has_zero_4 hv_deg hv0 hv1 hv_tri with ⟨p0, p1, hpne, hzero⟩
          refine ⟨σ p0, σ p1, fun h => hpne (hσ_inj h), ?_⟩
          intro x hx0 hx1
          have hsub := hzero (fun i => x (σ i)) hx0 hx1
          dsimp only [v] at hsub
          have hx_eq : (fun k : Fin 6 => x (σ (τ k))) = x := by funext k; rw [hστ]
          rw [hx_eq] at hsub
          exact hsub
  · -- Case 2: triangle-free and no two disjoint edges => star!
    by_cases hany : ∃ a b : Fin 6, a ≠ b ∧ u (pairVec 6 a b) = true
    · rcases hany with ⟨a, b, hab, heab⟩
      by_cases hall_a : ∀ i j : Fin 6, i ≠ j -> i ≠ a -> j ≠ a -> u (pairVec 6 i j) = false
      · rcases u6_star_has_zero_4 hu hu0 hu1 a hall_a with ⟨v, hv, hzero⟩
        exact ⟨a, v, nsymm hv, hzero⟩
      · have hex : ∃ c : Fin 6, c ≠ a ∧ c ≠ b ∧ u (pairVec 6 b c) = true := by
          exact Classical.byContradiction fun hnone => hall_a fun i j hij hia hja =>
            match hval : u (pairVec 6 i j) with
            | false => rfl
            | true => False.elim <|
              if hib : i = b then
                hnone ⟨j, hja, nsymm (hib ▸ hij), hib ▸ hval⟩
              else if hjb : j = b then
                hnone ⟨i, hia, hib, by rw [hpsym] at hval; exact hjb ▸ hval⟩
              else
                hdisj a b i j hab (nsymm hia) (nsymm hja) (nsymm hib) (nsymm hjb) hij heab hval
        rcases hex with ⟨c, hca, hcb, hebc⟩
        have hall_b : ∀ i j : Fin 6, i ≠ j -> i ≠ b -> j ≠ b -> u (pairVec 6 i j) = false := by
          intro i j hij hib hjb
          cases hval : u (pairVec 6 i j) with
          | false => rfl
          | true =>
            exfalso
            by_cases hia : i = a
            · by_cases hjc : j = c
              · have hval' : u (pairVec 6 a c) = true := by rw [hia, hjc] at hval; exact hval
                exact htri_ex ⟨a, b, c, hab, nsymm hca, nsymm hcb, heab, hval', hebc⟩
              · have hval' : u (pairVec 6 a j) = true := hia ▸ hval
                exact hdisj b c a j (nsymm hcb) (nsymm hab) (nsymm hjb) hca (nsymm hjc) (hia ▸ hij) hebc hval'
            · by_cases hic : i = c
              · by_cases hja : j = a
                · have hval' : u (pairVec 6 a c) = true := by rw [hic, hja, hpsym] at hval; exact hval
                  exact htri_ex ⟨a, b, c, hab, nsymm hca, nsymm hcb, heab, hval', hebc⟩
                · have hval' : u (pairVec 6 c j) = true := hic ▸ hval
                  exact hdisj a b c j hab (nsymm hca) (nsymm hja) (nsymm hcb) (nsymm hjb) (hic ▸ hij) heab hval'
              · by_cases hja : j = a
                · have hval' : u (pairVec 6 i a) = true := hja ▸ hval
                  exact hdisj b c i a (nsymm hcb) (nsymm hib) (nsymm hab) (nsymm hic) hca hia hebc hval'
                · by_cases hjc : j = c
                  · have hval' : u (pairVec 6 i c) = true := hjc ▸ hval
                    exact hdisj a b i c hab (nsymm hia) (nsymm hca) (nsymm hib) (nsymm hcb) hic heab hval'
                  · exact hdisj a b i j hab (nsymm hia) (nsymm hja) (nsymm hib) (nsymm hjb) hij heab hval
        rcases u6_star_has_zero_4 hu hu0 hu1 b hall_b with ⟨v, hv, hzero⟩
        exact ⟨b, v, nsymm hv, hzero⟩
    · have hno : ∀ i j : Fin 6, i ≠ j -> i ≠ 0 -> j ≠ 0 -> u (pairVec 6 i j) = false := by
        intro i j hij _ _
        cases hval : u (pairVec 6 i j) with
        | false => rfl
        | true => exact absurd ⟨i, j, hij, hval⟩ hany
      rcases u6_star_has_zero_4 hu hu0 hu1 0 hno with ⟨v, hv, hzero⟩
      exact ⟨0, v, nsymm hv, hzero⟩


/-- Helper: `deg3_alt_sum_5` instantiated on 5 concrete coordinates of `Fin 6` (6th coordinate fixed `false`). -/
private theorem alt5_6 {u : (Fin 6 -> Bool) -> Bool} (hu : BoolHasDegLe 3 u)
    (c0 c1 c2 c3 c4 : Fin 6) :
    let r := fun x => boolToInt (u x)
    let p := fun b0 b1 b2 b3 b4 : Bool => fun k : Fin 6 =>
      if k = c0 then b0 else if k = c1 then b1 else if k = c2 then b2 else if k = c3 then b3 else if k = c4 then b4 else false
    (r (p false false false false false)
     + r (p true true false false false) + r (p true false true false false) + r (p true false false true false) + r (p true false false false true)
     + r (p false true true false false) + r (p false true false true false) + r (p false true false false true)
     + r (p false false true true false) + r (p false false true false true) + r (p false false false true true)
     + r (p true true true true false) + r (p true true true false true) + r (p true true false true true)
     + r (p true false true true true) + r (p false true true true true))
    - (r (p true false false false false) + r (p false true false false false) + r (p false false true false false)
       + r (p false false false true false) + r (p false false false false true)
       + r (p true true true false false) + r (p true true false true false) + r (p true true false false true)
       + r (p true false true true false) + r (p true false true false true) + r (p true false false true true)
       + r (p false true true true false) + r (p false true true false true) + r (p false true false true true)
       + r (p false false true true true)
       + r (p true true true true true)) = 0 := by
  intro r p
  let phi : Fin 6 -> SubstVal 5 := fun k =>
    if k = c0 then SubstVal.var 0 else if k = c1 then SubstVal.var 1
    else if k = c2 then SubstVal.var 2 else if k = c3 then SubstVal.var 3
    else if k = c4 then SubstVal.var 4 else SubstVal.constFalse
  let g5 : (Fin 5 -> Bool) -> Bool := fun y => u (fun k => evalSubstVal (phi k) y)
  have hg5 : BoolHasDegLe 3 g5 := hasDegLe_subst phi hu
  have h := deg3_alt_sum_5 hg5
  have hc5 : ∀ b0 b1 b2 b3 b4 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (fun j => Fin.elim0 j))))) =
      (fun i : Fin 5 => match i with | ⟨0,_⟩=>b0|⟨1,_⟩=>b1|⟨2,_⟩=>b2|⟨3,_⟩=>b3|⟨4,_⟩=>b4) := by
    intro b0 b1 b2 b3 b4; funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩ => rfl
  have hev : ∀ b0 b1 b2 b3 b4 : Bool,
      (fun k : Fin 6 => evalSubstVal (phi k) (fun i : Fin 5 =>
        match i with | ⟨0,_⟩=>b0|⟨1,_⟩=>b1|⟨2,_⟩=>b2|⟨3,_⟩=>b3|⟨4,_⟩=>b4)) = p b0 b1 b2 b3 b4 := by
    intro b0 b1 b2 b3 b4; funext k; dsimp only [phi, p]
    by_cases h0 : k = c0; · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k = c1; · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : k = c2; · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : k = c3; · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h4 : k = c4; · rw [ite_eq_left h4, ite_eq_left h4]; rfl
    rw [ite_eq_right h4, ite_eq_right h4]; rfl
  have hbool : ∀ b0 b1 b2 b3 b4 : Bool, boolToInt (g5 (fun i : Fin 5 => match i with | ⟨0,_⟩=>b0|⟨1,_⟩=>b1|⟨2,_⟩=>b2|⟨3,_⟩=>b3|⟨4,_⟩=>b4)) = r (p b0 b1 b2 b3 b4) := by
    intro b0 b1 b2 b3 b4; dsimp only [g5, r]; rw [hev]
  simp only [sumLevel, hc5, hbool] at h
  omega

/-- Helper: in `A2` when no weight-2 edge touches `{4, 5}` (covers both `be = []` and `be = [(0,2)]`),
    if `u(0,3)=u(1,2)=u(1,3)=false`, then `x_0 = x_2 = false -> u x = false`. -/
theorem u6_a2_zero4_of_no_bridge {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (h01 : u (mk6 true true false false false false) = true)
    (h23 : u (mk6 false false true true false false) = true)
    (h014 : u (mk6 true true false false true false) = true)
    (h234 : u (mk6 false false true true true false) = true)
    (h015 : u (mk6 true true false false false true) = true)
    (h235 : u (mk6 false false true true false true) = true)
    (h0123 : u (mk6 true true true true false false) = true)
    (h0145 : u (mk6 true true false false true true) = true)
    (h2345 : u (mk6 false false true true true true) = true)
    (h45 : u (mk6 false false false false true true) = false)
    (h03 : u (mk6 true false false true false false) = false)
    (h12 : u (mk6 false true true false false false) = false)
    (h13 : u (mk6 false true false true false false) = false)
    (h04 : u (mk6 true false false false true false) = false)
    (h14 : u (mk6 false true false false true false) = false)
    (h24 : u (mk6 false false true false true false) = false)
    (h34 : u (mk6 false false false true true false) = false)
    (h05 : u (mk6 true false false false false true) = false)
    (h15 : u (mk6 false true false false false true) = false)
    (h25 : u (mk6 false false true false false true) = false)
    (h35 : u (mk6 false false false true false true) = false) :
    ∀ x : Fin 6 -> Bool, x 0 = false -> x 2 = false -> u x = false := by
  let r : (Fin 6 -> Bool) -> Int := fun x => boolToInt (u x)
  have hb : ∀ x : Fin 6 -> Bool, 0 ≤ r x ∧ r x ≤ 1 := fun x => by
    dsimp only [r]; cases u x <;> simp [boolToInt]
  have hf1 : ∀ b0 b1 b2 b3 b4 b5, mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 0 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 1 ∨
      mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 2 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 3 ∨
      mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 4 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 5 -> r (mk6 b0 b1 b2 b3 b4 b5) = 0 := by
    intro b0 b1 b2 b3 b4 b5 h; dsimp only [r]
    rcases h with h|h|h|h|h|h <;> rw [h, hu1] <;> rfl
  have hz0 : r (mk6 false false false false false false) = 0 := by
    have : mk6 false false false false false false = (fun _ => false) := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    dsimp only [r]; rw [this, hu0]; rfl
  have hz1_0 : r (mk6 true false false false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))
  have hz1_1 : r (mk6 false true false false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)))
  have hz1_2 : r (mk6 false false true false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))
  have hz1_3 : r (mk6 false false false true false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)))))
  have hz1_4 : r (mk6 false false false false true false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))))
  have hz1_5 : r (mk6 false false false false false true) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))))
  have h1_01 : r (mk6 true true false false false false) = 1 := by simp [r, h01, boolToInt]
  have h1_23 : r (mk6 false false true true false false) = 1 := by simp [r, h23, boolToInt]
  have h1_014 : r (mk6 true true false false true false) = 1 := by simp [r, h014, boolToInt]
  have h1_234 : r (mk6 false false true true true false) = 1 := by simp [r, h234, boolToInt]
  have h1_015 : r (mk6 true true false false false true) = 1 := by simp [r, h015, boolToInt]
  have h1_235 : r (mk6 false false true true false true) = 1 := by simp [r, h235, boolToInt]
  have h1_0123 : r (mk6 true true true true false false) = 1 := by simp [r, h0123, boolToInt]
  have h1_0145 : r (mk6 true true false false true true) = 1 := by simp [r, h0145, boolToInt]
  have h1_2345 : r (mk6 false false true true true true) = 1 := by simp [r, h2345, boolToInt]
  have h0_45 : r (mk6 false false false false true true) = 0 := by simp [r, h45, boolToInt]
  have h0_03 : r (mk6 true false false true false false) = 0 := by simp [r, h03, boolToInt]
  have h0_12 : r (mk6 false true true false false false) = 0 := by simp [r, h12, boolToInt]
  have h0_13 : r (mk6 false true false true false false) = 0 := by simp [r, h13, boolToInt]
  have h0_14 : r (mk6 false true false false true false) = 0 := by simp [r, h14, boolToInt]
  have h0_24 : r (mk6 false false true false true false) = 0 := by simp [r, h24, boolToInt]
  have h0_34 : r (mk6 false false false true true false) = 0 := by simp [r, h34, boolToInt]
  have h0_05 : r (mk6 true false false false false true) = 0 := by simp [r, h05, boolToInt]
  have h0_15 : r (mk6 false true false false false true) = 0 := by simp [r, h15, boolToInt]
  have h0_25 : r (mk6 false false true false false true) = 0 := by simp [r, h25, boolToInt]
  have h0_35 : r (mk6 false false false true false true) = 0 := by simp [r, h35, boolToInt]
  have hto : ∀ b0 b1 b2 b3 b4 b5 : Bool, r (mk6 b0 b1 b2 b3 b4 b5) = 0 -> u (mk6 b0 b1 b2 b3 b4 b5) = false := by
    intro b0 b1 b2 b3 b4 b5 hr; dsimp only [r] at hr; cases hv : u (mk6 b0 b1 b2 b3 b4 b5) <;> simp_all [boolToInt]
  have h0_04 : r (mk6 true false false false true false) = 0 := by simp [r, h04, boolToInt]
  have a0123 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false false true true false false))
    - (r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true false true true false false) + r (mk6 false true true true false false))
    + r (mk6 true true true true false false) = 0 := by
    have h := alt4_6 hu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 3 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=2 then b2 else if (0:Fin 6)=3 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=2 then b2 else if (1:Fin 6)=3 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=2 then b2 else if (2:Fin 6)=3 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=2 then b2 else if (3:Fin 6)=3 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=2 then b2 else if (4:Fin 6)=3 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=2 then b2 else if (5:Fin 6)=3 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false false true true false false))
    - (r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true false true true false false) + r (mk6 false true true true false false))
    + r (mk6 true true true true false false) = 0 at h
    exact h
  have a0134 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false false true true false))
    - (r (mk6 true true false true false false) + r (mk6 true true false false true false) + r (mk6 true false false true true false) + r (mk6 false true false true true false))
    + r (mk6 true true false true true false) = 0 := by
    have h := alt4_6 hu 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 3 then b2 else if k = 4 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=4 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=4 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=4 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=4 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=4 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=4 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false false true true false))
    - (r (mk6 true true false true false false) + r (mk6 true true false false true false) + r (mk6 true false false true true false) + r (mk6 false true false true true false))
    + r (mk6 true true false true true false) = 0 at h
    exact h
  have a1234 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false))
    - (r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false) + r (mk6 false false true true true false))
    + r (mk6 false true true true true false) = 0 := by
    have h := alt4_6 hu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 3 then b2 else if k = 4 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=4 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=4 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=4 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=4 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=4 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=4 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false))
    - (r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false) + r (mk6 false false true true true false))
    + r (mk6 false true true true true false) = 0 at h
    exact h
  have a0135 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false false true) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false false true false true))
    - (r (mk6 true true false true false false) + r (mk6 true true false false false true) + r (mk6 true false false true false true) + r (mk6 false true false true false true))
    + r (mk6 true true false true false true) = 0 := by
    have h := alt4_6 hu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 3 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false false true) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false false true false true))
    - (r (mk6 true true false true false false) + r (mk6 true true false false false true) + r (mk6 true false false true false true) + r (mk6 false true false true false true))
    + r (mk6 true true false true false true) = 0 at h
    exact h
  have a1235 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false true true false false) + r (mk6 false false true false false true) + r (mk6 false false false true false true))
    - (r (mk6 false true true true false false) + r (mk6 false true true false false true) + r (mk6 false true false true false true) + r (mk6 false false true true false true))
    + r (mk6 false true true true false true) = 0 := by
    have h := alt4_6 hu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 3 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false true true false false) + r (mk6 false false true false false true) + r (mk6 false false false true false true))
    - (r (mk6 false true true true false false) + r (mk6 false true true false false true) + r (mk6 false true false true false true) + r (mk6 false false true true false true))
    + r (mk6 false true true true false true) = 0 at h
    exact h
  have a0145 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false false true false) + r (mk6 true false false false false true) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false false true true))
    - (r (mk6 true true false false true false) + r (mk6 true true false false false true) + r (mk6 true false false false true true) + r (mk6 false true false false true true))
    + r (mk6 true true false false true true) = 0 := by
    have h := alt4_6 hu 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false false true false) + r (mk6 true false false false false true) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false false true true))
    - (r (mk6 true true false false true false) + r (mk6 true true false false false true) + r (mk6 true false false false true true) + r (mk6 false true false false true true))
    + r (mk6 true true false false true true) = 0 at h
    exact h
  have a2345 :
    r (mk6 false false false false false false)
    - (r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true) + r (mk6 false false false true true true))
    + r (mk6 false false true true true true) = 0 := by
    have h := alt4_6 hu 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 2 then b0 else if k = 3 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=2 then b0 else if (0:Fin 6)=3 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=2 then b0 else if (1:Fin 6)=3 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=2 then b0 else if (2:Fin 6)=3 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=2 then b0 else if (3:Fin 6)=3 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=2 then b0 else if (4:Fin 6)=3 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=2 then b0 else if (5:Fin 6)=3 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true) + r (mk6 false false false true true true))
    + r (mk6 false false true true true true) = 0 at h
    exact h
  have a1345 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true) + r (mk6 false false false true true true))
    + r (mk6 false true false true true true) = 0 := by
    have h := alt4_6 hu 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 3 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=3 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=3 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=3 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=3 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=3 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=3 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true) + r (mk6 false false false true true true))
    + r (mk6 false true false true true true) = 0 at h
    exact h
  have h134 : r (mk6 false true false true true false) = 0 := by
    have b_0 := hb (mk6 true false true false false false)
    have b_1 := hb (mk6 true true true false false false)
    have b_2 := hb (mk6 true true false true false false)
    have b_3 := hb (mk6 true false true true false false)
    have b_4 := hb (mk6 false true true true false false)
    have b_5 := hb (mk6 true false false true true false)
    have b_6 := hb (mk6 true true false true true false)
    have b_7 := hb (mk6 false true true false true false)
    have b_8 := hb (mk6 false true false true true false)
    have b_9 := hb (mk6 false true true true true false)
    clear a0135 a1235 a0145 a2345 a1345
    omega
  have h135 : r (mk6 false true false true false true) = 0 := by
    have b_0 := hb (mk6 true false true false false false)
    have b_1 := hb (mk6 true true true false false false)
    have b_2 := hb (mk6 true true false true false false)
    have b_3 := hb (mk6 true false true true false false)
    have b_4 := hb (mk6 false true true true false false)
    have b_5 := hb (mk6 true false false true false true)
    have b_6 := hb (mk6 true true false true false true)
    have b_7 := hb (mk6 false true true false false true)
    have b_8 := hb (mk6 false true false true false true)
    have b_9 := hb (mk6 false true true true false true)
    clear a0134 a1234 a0145 a2345 a1345
    omega
  have h145 : r (mk6 false true false false true true) = 0 := by
    have b_0 := hb (mk6 true false false false true true)
    have b_1 := hb (mk6 false true false false true true)
    clear a0123 a0134 a1234 a0135 a1235 a2345 a1345
    omega
  have h345 : r (mk6 false false false true true true) = 0 := by
    have b_0 := hb (mk6 false false true false true true)
    have b_1 := hb (mk6 false false false true true true)
    clear a0123 a0134 a1234 a0135 a1235 a0145 a1345
    omega
  have h1345 : r (mk6 false true false true true true) = 0 := by
    clear a0123 a0134 a1234 a0135 a1235 a0145 a2345
    omega
  intro x hx0 hx2
  have hx_eq : x = mk6 false (x 1) false (x 3) (x 4) (x 5) := by
    funext k; match k with | ⟨0,_⟩ => exact hx0 | ⟨1,_⟩ => rfl | ⟨2,_⟩ => exact hx2 | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  rw [hx_eq]; apply hto
  cases x 1 <;> cases x 3 <;> cases x 4 <;> cases x 5
  · exact hz0
  · exact hz1_5
  · exact hz1_4
  · exact h0_45
  · exact hz1_3
  · exact h0_35
  · exact h0_34
  · exact h345
  · exact hz1_1
  · exact h0_15
  · exact h0_14
  · exact h145
  · exact h0_13
  · exact h135
  · exact h134
  · exact h1345

/-- Helper: in `A2` when the unique extra weight-2 edge is `(0, 4)`,
    either `x_0 = x_2 = false` or `x_0 = x_3 = false` is a zero 4-subcube. -/
theorem u6_a2_zero4_of_bridge_04 {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (h01 : u (mk6 true true false false false false) = true)
    (h23 : u (mk6 false false true true false false) = true)
    (h014 : u (mk6 true true false false true false) = true)
    (h234 : u (mk6 false false true true true false) = true)
    (h015 : u (mk6 true true false false false true) = true)
    (h235 : u (mk6 false false true true false true) = true)
    (h0123 : u (mk6 true true true true false false) = true)
    (h01234 : u (mk6 true true true true true false) = true)
    (h0145 : u (mk6 true true false false true true) = true)
    (h2345 : u (mk6 false false true true true true) = true)
    (h012345 : u (mk6 true true true true true true) = true)
    (h45 : u (mk6 false false false false true true) = false)
    (h02 : u (mk6 true false true false false false) = false)
    (h03 : u (mk6 true false false true false false) = false)
    (h12 : u (mk6 false true true false false false) = false)
    (h13 : u (mk6 false true false true false false) = false)
    (h04 : u (mk6 true false false false true false) = true)
    (h14 : u (mk6 false true false false true false) = false)
    (h24 : u (mk6 false false true false true false) = false)
    (h34 : u (mk6 false false false true true false) = false)
    (h05 : u (mk6 true false false false false true) = false)
    (h15 : u (mk6 false true false false false true) = false)
    (h25 : u (mk6 false false true false false true) = false)
    (h35 : u (mk6 false false false true false true) = false) :
    ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  let r : (Fin 6 -> Bool) -> Int := fun x => boolToInt (u x)
  have hb : ∀ x : Fin 6 -> Bool, 0 ≤ r x ∧ r x ≤ 1 := fun x => by
    dsimp only [r]; cases u x <;> simp [boolToInt]
  have hf1 : ∀ b0 b1 b2 b3 b4 b5, mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 0 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 1 ∨
      mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 2 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 3 ∨
      mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 4 ∨ mk6 b0 b1 b2 b3 b4 b5 = unitVec 6 5 -> r (mk6 b0 b1 b2 b3 b4 b5) = 0 := by
    intro b0 b1 b2 b3 b4 b5 h; dsimp only [r]
    rcases h with h|h|h|h|h|h <;> rw [h, hu1] <;> rfl
  have hz0 : r (mk6 false false false false false false) = 0 := by
    have : mk6 false false false false false false = (fun _ => false) := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    dsimp only [r]; rw [this, hu0]; rfl
  have hz1_0 : r (mk6 true false false false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))
  have hz1_1 : r (mk6 false true false false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)))
  have hz1_2 : r (mk6 false false true false false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))
  have hz1_3 : r (mk6 false false false true false false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl)))))
  have hz1_4 : r (mk6 false false false false true false) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))))
  have hz1_5 : r (mk6 false false false false false true) = 0 := hf1 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl))))))
  have h1_01 : r (mk6 true true false false false false) = 1 := by simp [r, h01, boolToInt]
  have h1_23 : r (mk6 false false true true false false) = 1 := by simp [r, h23, boolToInt]
  have h1_014 : r (mk6 true true false false true false) = 1 := by simp [r, h014, boolToInt]
  have h1_234 : r (mk6 false false true true true false) = 1 := by simp [r, h234, boolToInt]
  have h1_015 : r (mk6 true true false false false true) = 1 := by simp [r, h015, boolToInt]
  have h1_235 : r (mk6 false false true true false true) = 1 := by simp [r, h235, boolToInt]
  have h1_0123 : r (mk6 true true true true false false) = 1 := by simp [r, h0123, boolToInt]
  have h1_0145 : r (mk6 true true false false true true) = 1 := by simp [r, h0145, boolToInt]
  have h1_2345 : r (mk6 false false true true true true) = 1 := by simp [r, h2345, boolToInt]
  have h0_45 : r (mk6 false false false false true true) = 0 := by simp [r, h45, boolToInt]
  have h0_03 : r (mk6 true false false true false false) = 0 := by simp [r, h03, boolToInt]
  have h0_12 : r (mk6 false true true false false false) = 0 := by simp [r, h12, boolToInt]
  have h0_13 : r (mk6 false true false true false false) = 0 := by simp [r, h13, boolToInt]
  have h0_14 : r (mk6 false true false false true false) = 0 := by simp [r, h14, boolToInt]
  have h0_24 : r (mk6 false false true false true false) = 0 := by simp [r, h24, boolToInt]
  have h0_34 : r (mk6 false false false true true false) = 0 := by simp [r, h34, boolToInt]
  have h0_05 : r (mk6 true false false false false true) = 0 := by simp [r, h05, boolToInt]
  have h0_15 : r (mk6 false true false false false true) = 0 := by simp [r, h15, boolToInt]
  have h0_25 : r (mk6 false false true false false true) = 0 := by simp [r, h25, boolToInt]
  have h0_35 : r (mk6 false false false true false true) = 0 := by simp [r, h35, boolToInt]
  have hto : ∀ b0 b1 b2 b3 b4 b5 : Bool, r (mk6 b0 b1 b2 b3 b4 b5) = 0 -> u (mk6 b0 b1 b2 b3 b4 b5) = false := by
    intro b0 b1 b2 b3 b4 b5 hr; dsimp only [r] at hr; cases hv : u (mk6 b0 b1 b2 b3 b4 b5) <;> simp_all [boolToInt]
  have h0_02 : r (mk6 true false true false false false) = 0 := by simp [r, h02, boolToInt]
  have h1_04 : r (mk6 true false false false true false) = 1 := by simp [r, h04, boolToInt]
  have h1_01234 : r (mk6 true true true true true false) = 1 := by simp [r, h01234, boolToInt]
  have h1_012345 : r (mk6 true true true true true true) = 1 := by simp [r, h012345, boolToInt]
  have a0123 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false false true true false false))
    - (r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true false true true false false) + r (mk6 false true true true false false))
    + r (mk6 true true true true false false) = 0 := by
    have h := alt4_6 hu 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 3 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=2 then b2 else if (0:Fin 6)=3 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=2 then b2 else if (1:Fin 6)=3 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=2 then b2 else if (2:Fin 6)=3 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=2 then b2 else if (3:Fin 6)=3 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=2 then b2 else if (4:Fin 6)=3 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=2 then b2 else if (5:Fin 6)=3 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false false true true false false))
    - (r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true false true true false false) + r (mk6 false true true true false false))
    + r (mk6 true true true true false false) = 0 at h
    exact h
  have a0124 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false false true false) + r (mk6 false true true false false false) + r (mk6 false true false false true false) + r (mk6 false false true false true false))
    - (r (mk6 true true true false false false) + r (mk6 true true false false true false) + r (mk6 true false true false true false) + r (mk6 false true true false true false))
    + r (mk6 true true true false true false) = 0 := by
    have h := alt4_6 hu 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 4 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=2 then b2 else if (0:Fin 6)=4 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=2 then b2 else if (1:Fin 6)=4 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=2 then b2 else if (2:Fin 6)=4 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=2 then b2 else if (3:Fin 6)=4 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=2 then b2 else if (4:Fin 6)=4 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=2 then b2 else if (5:Fin 6)=4 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false false true false) + r (mk6 false true true false false false) + r (mk6 false true false false true false) + r (mk6 false false true false true false))
    - (r (mk6 true true true false false false) + r (mk6 true true false false true false) + r (mk6 true false true false true false) + r (mk6 false true true false true false))
    + r (mk6 true true true false true false) = 0 at h
    exact h
  have a0134 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false false true true false))
    - (r (mk6 true true false true false false) + r (mk6 true true false false true false) + r (mk6 true false false true true false) + r (mk6 false true false true true false))
    + r (mk6 true true false true true false) = 0 := by
    have h := alt4_6 hu 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 3 then b2 else if k = 4 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=4 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=4 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=4 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=4 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=4 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=4 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false false true true false))
    - (r (mk6 true true false true false false) + r (mk6 true true false false true false) + r (mk6 true false false true true false) + r (mk6 false true false true true false))
    + r (mk6 true true false true true false) = 0 at h
    exact h
  have a1234 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false))
    - (r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false) + r (mk6 false false true true true false))
    + r (mk6 false true true true true false) = 0 := by
    have h := alt4_6 hu 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 3 then b2 else if k = 4 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=4 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=4 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=4 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=4 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=4 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=4 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false))
    - (r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false) + r (mk6 false false true true true false))
    + r (mk6 false true true true true false) = 0 at h
    exact h
  have a0125 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false false false true) + r (mk6 false true true false false false) + r (mk6 false true false false false true) + r (mk6 false false true false false true))
    - (r (mk6 true true true false false false) + r (mk6 true true false false false true) + r (mk6 true false true false false true) + r (mk6 false true true false false true))
    + r (mk6 true true true false false true) = 0 := by
    have h := alt4_6 hu 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=2 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=2 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=2 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=2 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=2 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=2 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false false false true) + r (mk6 false true true false false false) + r (mk6 false true false false false true) + r (mk6 false false true false false true))
    - (r (mk6 true true true false false false) + r (mk6 true true false false false true) + r (mk6 true false true false false true) + r (mk6 false true true false false true))
    + r (mk6 true true true false false true) = 0 at h
    exact h
  have a0135 :
    r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false false true) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false false true false true))
    - (r (mk6 true true false true false false) + r (mk6 true true false false false true) + r (mk6 true false false true false true) + r (mk6 false true false true false true))
    + r (mk6 true true false true false true) = 0 := by
    have h := alt4_6 hu 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 3 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 true true false false false false) + r (mk6 true false false true false false) + r (mk6 true false false false false true) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false false true false true))
    - (r (mk6 true true false true false false) + r (mk6 true true false false false true) + r (mk6 true false false true false true) + r (mk6 false true false true false true))
    + r (mk6 true true false true false true) = 0 at h
    exact h
  have a1235 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false true true false false) + r (mk6 false false true false false true) + r (mk6 false false false true false true))
    - (r (mk6 false true true true false false) + r (mk6 false true true false false true) + r (mk6 false true false true false true) + r (mk6 false false true true false true))
    + r (mk6 false true true true false true) = 0 := by
    have h := alt4_6 hu 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 3 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false false true) + r (mk6 false false true true false false) + r (mk6 false false true false false true) + r (mk6 false false false true false true))
    - (r (mk6 false true true true false false) + r (mk6 false true true false false true) + r (mk6 false true false true false true) + r (mk6 false false true true false true))
    + r (mk6 false true true true false true) = 0 at h
    exact h
  have a1245 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false false true true))
    - (r (mk6 false true true false true false) + r (mk6 false true true false false true) + r (mk6 false true false false true true) + r (mk6 false false true false true true))
    + r (mk6 false true true false true true) = 0 := by
    have h := alt4_6 hu 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true true false false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false false true true))
    - (r (mk6 false true true false true false) + r (mk6 false true true false false true) + r (mk6 false true false false true true) + r (mk6 false false true false true true))
    + r (mk6 false true true false true true) = 0 at h
    exact h
  have a1345 :
    r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true) + r (mk6 false false false true true true))
    + r (mk6 false true false true true true) = 0 := by
    have h := alt4_6 hu 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 3 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=3 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=3 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=3 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=3 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=3 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=3 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false true false false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true) + r (mk6 false false false true true true))
    + r (mk6 false true false true true true) = 0 at h
    exact h
  have a2345 :
    r (mk6 false false false false false false)
    - (r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true) + r (mk6 false false false true true true))
    + r (mk6 false false true true true true) = 0 := by
    have h := alt4_6 hu 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 : Bool, (fun k : Fin 6 => if k = 2 then b0 else if k = 3 then b1 else if k = 4 then b2 else if k = 5 then b3 else false) =
        mk6 (if (0:Fin 6)=2 then b0 else if (0:Fin 6)=3 then b1 else if (0:Fin 6)=4 then b2 else if (0:Fin 6)=5 then b3 else false) (if (1:Fin 6)=2 then b0 else if (1:Fin 6)=3 then b1 else if (1:Fin 6)=4 then b2 else if (1:Fin 6)=5 then b3 else false) (if (2:Fin 6)=2 then b0 else if (2:Fin 6)=3 then b1 else if (2:Fin 6)=4 then b2 else if (2:Fin 6)=5 then b3 else false) (if (3:Fin 6)=2 then b0 else if (3:Fin 6)=3 then b1 else if (3:Fin 6)=4 then b2 else if (3:Fin 6)=5 then b3 else false) (if (4:Fin 6)=2 then b0 else if (4:Fin 6)=3 then b1 else if (4:Fin 6)=4 then b2 else if (4:Fin 6)=5 then b3 else false) (if (5:Fin 6)=2 then b0 else if (5:Fin 6)=3 then b1 else if (5:Fin 6)=4 then b2 else if (5:Fin 6)=5 then b3 else false) := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change r (mk6 false false false false false false)
    - (r (mk6 false false true false false false) + r (mk6 false false false true false false) + r (mk6 false false false false true false) + r (mk6 false false false false false true))
    + (r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true) + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true))
    - (r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true) + r (mk6 false false false true true true))
    + r (mk6 false false true true true true) = 0 at h
    exact h
  have a01234 :
    (r (mk6 false false false false false false)
     + r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false)
     + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false)
     + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false)
     + r (mk6 true true true true false false) + r (mk6 true true true false true false) + r (mk6 true true false true true false)
     + r (mk6 true false true true true false) + r (mk6 false true true true true false))
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false)
       + r (mk6 false false false true false false) + r (mk6 false false false false true false)
       + r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true true false false true false)
       + r (mk6 true false true true false false) + r (mk6 true false true false true false) + r (mk6 true false false true true false)
       + r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false)
       + r (mk6 false false true true true false)
       + r (mk6 true true true true true false)) = 0 := by
    have h := alt5_6 hu 0 1 2 3 4
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 b4 : Bool, (fun k : Fin 6 => if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 3 then b3 else if k = 4 then b4 else false) =
        mk6 (if (0:Fin 6)=0 then b0 else if (0:Fin 6)=1 then b1 else if (0:Fin 6)=2 then b2 else if (0:Fin 6)=3 then b3 else if (0:Fin 6)=4 then b4 else false) (if (1:Fin 6)=0 then b0 else if (1:Fin 6)=1 then b1 else if (1:Fin 6)=2 then b2 else if (1:Fin 6)=3 then b3 else if (1:Fin 6)=4 then b4 else false) (if (2:Fin 6)=0 then b0 else if (2:Fin 6)=1 then b1 else if (2:Fin 6)=2 then b2 else if (2:Fin 6)=3 then b3 else if (2:Fin 6)=4 then b4 else false) (if (3:Fin 6)=0 then b0 else if (3:Fin 6)=1 then b1 else if (3:Fin 6)=2 then b2 else if (3:Fin 6)=3 then b3 else if (3:Fin 6)=4 then b4 else false) (if (4:Fin 6)=0 then b0 else if (4:Fin 6)=1 then b1 else if (4:Fin 6)=2 then b2 else if (4:Fin 6)=3 then b3 else if (4:Fin 6)=4 then b4 else false) (if (5:Fin 6)=0 then b0 else if (5:Fin 6)=1 then b1 else if (5:Fin 6)=2 then b2 else if (5:Fin 6)=3 then b3 else if (5:Fin 6)=4 then b4 else false) := by
      intro b0 b1 b2 b3 b4; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change (r (mk6 false false false false false false)
     + r (mk6 true true false false false false) + r (mk6 true false true false false false) + r (mk6 true false false true false false) + r (mk6 true false false false true false)
     + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false)
     + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false false true true false)
     + r (mk6 true true true true false false) + r (mk6 true true true false true false) + r (mk6 true true false true true false)
     + r (mk6 true false true true true false) + r (mk6 false true true true true false))
    - (r (mk6 true false false false false false) + r (mk6 false true false false false false) + r (mk6 false false true false false false)
       + r (mk6 false false false true false false) + r (mk6 false false false false true false)
       + r (mk6 true true true false false false) + r (mk6 true true false true false false) + r (mk6 true true false false true false)
       + r (mk6 true false true true false false) + r (mk6 true false true false true false) + r (mk6 true false false true true false)
       + r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true false true true false)
       + r (mk6 false false true true true false)
       + r (mk6 true true true true true false)) = 0 at h
    exact h
  have a12345 :
    (r (mk6 false false false false false false)
     + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true)
     + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true)
     + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true)
     + r (mk6 false true true true true false) + r (mk6 false true true true false true) + r (mk6 false true true false true true)
     + r (mk6 false true false true true true) + r (mk6 false false true true true true))
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false)
       + r (mk6 false false false false true false) + r (mk6 false false false false false true)
       + r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true true false false true)
       + r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true)
       + r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true)
       + r (mk6 false false false true true true)
       + r (mk6 false true true true true true)) = 0 := by
    have h := alt5_6 hu 1 2 3 4 5
    dsimp only at h
    have hmk : ∀ b0 b1 b2 b3 b4 : Bool, (fun k : Fin 6 => if k = 1 then b0 else if k = 2 then b1 else if k = 3 then b2 else if k = 4 then b3 else if k = 5 then b4 else false) =
        mk6 (if (0:Fin 6)=1 then b0 else if (0:Fin 6)=2 then b1 else if (0:Fin 6)=3 then b2 else if (0:Fin 6)=4 then b3 else if (0:Fin 6)=5 then b4 else false) (if (1:Fin 6)=1 then b0 else if (1:Fin 6)=2 then b1 else if (1:Fin 6)=3 then b2 else if (1:Fin 6)=4 then b3 else if (1:Fin 6)=5 then b4 else false) (if (2:Fin 6)=1 then b0 else if (2:Fin 6)=2 then b1 else if (2:Fin 6)=3 then b2 else if (2:Fin 6)=4 then b3 else if (2:Fin 6)=5 then b4 else false) (if (3:Fin 6)=1 then b0 else if (3:Fin 6)=2 then b1 else if (3:Fin 6)=3 then b2 else if (3:Fin 6)=4 then b3 else if (3:Fin 6)=5 then b4 else false) (if (4:Fin 6)=1 then b0 else if (4:Fin 6)=2 then b1 else if (4:Fin 6)=3 then b2 else if (4:Fin 6)=4 then b3 else if (4:Fin 6)=5 then b4 else false) (if (5:Fin 6)=1 then b0 else if (5:Fin 6)=2 then b1 else if (5:Fin 6)=3 then b2 else if (5:Fin 6)=4 then b3 else if (5:Fin 6)=5 then b4 else false) := by
      intro b0 b1 b2 b3 b4; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    simp only [hmk] at h
    change (r (mk6 false false false false false false)
     + r (mk6 false true true false false false) + r (mk6 false true false true false false) + r (mk6 false true false false true false) + r (mk6 false true false false false true)
     + r (mk6 false false true true false false) + r (mk6 false false true false true false) + r (mk6 false false true false false true)
     + r (mk6 false false false true true false) + r (mk6 false false false true false true) + r (mk6 false false false false true true)
     + r (mk6 false true true true true false) + r (mk6 false true true true false true) + r (mk6 false true true false true true)
     + r (mk6 false true false true true true) + r (mk6 false false true true true true))
    - (r (mk6 false true false false false false) + r (mk6 false false true false false false) + r (mk6 false false false true false false)
       + r (mk6 false false false false true false) + r (mk6 false false false false false true)
       + r (mk6 false true true true false false) + r (mk6 false true true false true false) + r (mk6 false true true false false true)
       + r (mk6 false true false true true false) + r (mk6 false true false true false true) + r (mk6 false true false false true true)
       + r (mk6 false false true true true false) + r (mk6 false false true true false true) + r (mk6 false false true false true true)
       + r (mk6 false false false true true true)
       + r (mk6 false true true true true true)) = 0 at h
    exact h
  have h135 : r (mk6 false true false true false true) = 0 := by
    have b_0 := hb (mk6 true true true false false false)
    have b_1 := hb (mk6 true true false true false false)
    have b_2 := hb (mk6 true false true true false false)
    have b_3 := hb (mk6 false true true true false false)
    have b_4 := hb (mk6 true false false true false true)
    have b_5 := hb (mk6 true true false true false true)
    have b_6 := hb (mk6 false true true false false true)
    have b_7 := hb (mk6 false true false true false true)
    have b_8 := hb (mk6 false true true true false true)
    clear a0124 a0134 a1234 a0125 a1245 a1345 a2345 a01234 a12345
    omega
  have h125 : r (mk6 false true true false false true) = 0 := by
    have b_0 := hb (mk6 true true true false false false)
    have b_1 := hb (mk6 true true false true false false)
    have b_2 := hb (mk6 true false true true false false)
    have b_3 := hb (mk6 false true true true false false)
    have b_4 := hb (mk6 true false true false false true)
    have b_5 := hb (mk6 true true true false false true)
    have b_6 := hb (mk6 false true true false false true)
    have b_7 := hb (mk6 false true false true false true)
    have b_8 := hb (mk6 false true true true false true)
    clear a0124 a0134 a1234 a0135 a1245 a1345 a2345 a01234 a12345
    omega
  have h345 : r (mk6 false false false true true true) = 0 := by
    have b_0 := hb (mk6 false false true false true true)
    have b_1 := hb (mk6 false false false true true true)
    clear a0123 a0124 a0134 a1234 a0125 a0135 a1235 a1245 a1345 a01234 a12345
    omega
  have h245 : r (mk6 false false true false true true) = 0 := by
    have b_0 := hb (mk6 false false true false true true)
    have b_1 := hb (mk6 false false false true true true)
    clear a0123 a0124 a0134 a1234 a0125 a0135 a1235 a1245 a1345 a01234 a12345
    omega
  have h145 : r (mk6 false true false false true true) = 0 := by
    have b_x1 := hb (mk6 true true true false true false)
    have b_x2 := hb (mk6 true false false true true false)
    have b_x3 := hb (mk6 true true false true true false)
    have b_x4 := hb (mk6 false true true true false true)
    have b_x5 := hb (mk6 false true true false true true)
    have b_x6 := hb (mk6 false true false true true true)
    have b_x7 := hb (mk6 true false true true true false)
    have b_x8 := hb (mk6 true false true false true false)
    have b_b := hb (mk6 true true false true true false)
    have b_c := hb (mk6 true true true false false false)
    have b_d := hb (mk6 true true false true false false)
    have b_e := hb (mk6 true false true true false false)
    have b_f := hb (mk6 true false true false true false)
    have b_g := hb (mk6 true false false true true false)
    have b_h := hb (mk6 false true true true false false)
    have b_i := hb (mk6 false true true false true false)
    have b_j := hb (mk6 false true false true true false)
    have b_k := hb (mk6 false true false false true true)
    have b_l := hb (mk6 false true true true true false)
    have b_m := hb (mk6 false true true true false true)
    have b_n := hb (mk6 false true true false true true)
    have b_o := hb (mk6 false true false true true true)
    have b_p := hb (mk6 false true true true true true)
    clear a0125 a0135 a1234 a2345
    omega
  have hpair : r (mk6 false true true false true false) = 0 ∨ r (mk6 false true false true true false) = 0 := by
    have b_a := hb (mk6 false true true true false false)
    have b_b := hb (mk6 false true true false true false)
    have b_c := hb (mk6 false true false true true false)
    have b_d := hb (mk6 false true true true true false)
    clear a0123 a0124 a0134 a0125 a0135 a1235 a1245 a1345 a2345 a01234 a12345
    omega
  rcases hpair with h124 | h134
  · refine ⟨0, 3, by decide, ?_⟩
    have h1245 : r (mk6 false true true false true true) = 0 := by
      clear a0123 a0124 a0134 a1234 a0125 a0135 a1235 a1345 a2345 a01234 a12345
      omega
    intro x hx0 hx3
    have hx_eq : x = mk6 false (x 1) (x 2) false (x 4) (x 5) := by
      funext k; match k with | ⟨0,_⟩ => exact hx0 | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => exact hx3 | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
    rw [hx_eq]; apply hto
    cases x 1 <;> cases x 2 <;> cases x 4 <;> cases x 5
    · exact hz0
    · exact hz1_5
    · exact hz1_4
    · exact h0_45
    · exact hz1_2
    · exact h0_25
    · exact h0_24
    · exact h245
    · exact hz1_1
    · exact h0_15
    · exact h0_14
    · exact h145
    · exact h0_12
    · exact h125
    · exact h124
    · exact h1245
  · refine ⟨0, 2, by decide, ?_⟩
    have h1345 : r (mk6 false true false true true true) = 0 := by
      clear a0123 a0124 a0134 a1234 a0125 a0135 a1235 a1245 a2345 a01234 a12345
      omega
    intro x hx0 hx2
    have hx_eq : x = mk6 false (x 1) false (x 3) (x 4) (x 5) := by
      funext k; match k with | ⟨0,_⟩ => exact hx0 | ⟨1,_⟩ => rfl | ⟨2,_⟩ => exact hx2 | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
    rw [hx_eq]; apply hto
    cases x 1 <;> cases x 3 <;> cases x 4 <;> cases x 5
    · exact hz0
    · exact hz1_5
    · exact hz1_4
    · exact h0_45
    · exact hz1_3
    · exact h0_35
    · exact h0_34
    · exact h345
    · exact hz1_1
    · exact h0_15
    · exact h0_14
    · exact h145
    · exact h0_13
    · exact h135
    · exact h134
    · exact h1345


/-- Helper: apply a coordinate involution `σ` (`σ (σ i) = i`) to transfer a zero 4-subcube. -/
private theorem u6_zero4_of_invol {u : (Fin 6 -> Bool) -> Bool} (σ : Fin 6 -> Fin 6)
    (hinv : ∀ i : Fin 6, σ (σ i) = i)
    (h : ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u (fun i => x (σ i)) = false) :
    ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  rcases h with ⟨p0, p1, hne, hz⟩
  refine ⟨σ p0, σ p1, fun heq => hne (by have := congrArg σ heq; simpa [hinv] using this), ?_⟩
  intro x hx0 hx1
  have := hz (fun i => x (σ i)) hx0 hx1
  have hx_eq : (fun i : Fin 6 => x (σ (σ i))) = x := by funext i; rw [hinv]
  rwa [hx_eq] at this

/-- `A2`: On `Fin 6`, if `u(0) = 0`, all weight-1 values are `0`, and `u` satisfies the
    Theorem-1 forced equalities for disjoint edges `(0,1)` and `(2,3)`, then `u` has a zero 4-subcube. -/
theorem u6_disj_forces_has_zero_4 {u : (Fin 6 -> Bool) -> Bool}
    (hu : BoolHasDegLe 3 u)
    (hu0 : u (fun _ => false) = false)
    (hu1 : ∀ i : Fin 6, u (unitVec 6 i) = false)
    (h01 : u (mk6 true true false false false false) = true)
    (h23 : u (mk6 false false true true false false) = true)
    (h014 : u (mk6 true true false false true false) = true)
    (h234 : u (mk6 false false true true true false) = true)
    (h015 : u (mk6 true true false false false true) = true)
    (h235 : u (mk6 false false true true false true) = true)
    (h0123 : u (mk6 true true true true false false) = true)
    (h01234 : u (mk6 true true true true true false) = true)
    (h01235 : u (mk6 true true true true false true) = true)
    (h0145 : u (mk6 true true false false true true) = true)
    (h2345 : u (mk6 false false true true true true) = true)
    (h012345 : u (mk6 true true true true true true) = true) :
    ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
  have hu4 : u (mk6 false false false false true false) = false := by
    have : mk6 false false false false true false = unitVec 6 4 := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    rw [this]; exact hu1 4
  have hu5 : u (mk6 false false false false false true) = false := by
    have : mk6 false false false false false true = unitVec 6 5 := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    rw [this]; exact hu1 5
  have h45 : u (mk6 false false false false true true) = false :=
    u6_disj_forces_u45_false hu hu0 hu4 hu5 h01 h23 h014 h234 h015 h235 h0123 h01234 h01235 h0145 h2345 h012345
  have htop : u (fun _ => true) = true := by
    have : (fun _ : Fin 6 => true) = mk6 true true true true true true := by funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
    rw [this]; exact h012345
  have hS2_le : sumLevel 6 2 (fun x => boolToInt (u x)) ≤ 3 := u6_S2_le_3_of_S6_one hu hu0 hu1 htop
  have hc6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (consVec b5 (fun j => Fin.elim0 j)))))) =
      mk6 b0 b1 b2 b3 b4 b5 := by
    intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
  let r := fun x : Fin 6 -> Bool => boolToInt (u x)
  have hsum :
      r (mk6 true false true false false false) + r (mk6 true false false true false false) +
      r (mk6 false true true false false false) + r (mk6 false true false true false false) +
      r (mk6 true false false false true false) + r (mk6 false true false false true false) +
      r (mk6 false false true false true false) + r (mk6 false false false true true false) +
      r (mk6 true false false false false true) + r (mk6 false true false false false true) +
      r (mk6 false false true false false true) + r (mk6 false false false true false true) ≤ 1 := by
    have h1 : r (mk6 true true false false false false) = 1 := by simp [r, h01, boolToInt]
    have h2 : r (mk6 false false true true false false) = 1 := by simp [r, h23, boolToInt]
    have h3 : r (mk6 false false false false true true) = 0 := by simp [r, h45, boolToInt]
    change sumLevel 6 2 r ≤ 3 at hS2_le
    simp only [sumLevel, hc6] at hS2_le
    omega
  have hb0 : ∀ x, 0 ≤ r x := fun x => by dsimp only [r]; cases u x <;> simp [boolToInt]
  have hfalse : ∀ x, r x = 0 -> u x = false := fun x hr => by dsimp only [r] at hr; cases hv : u x <;> simp_all [boolToInt]
  -- Helper: given a permutation σ that preserves the A2 forced structure and sends (0,4) to the single true edge
  have hbridge_perm : ∀ (σ : Fin 6 -> Fin 6),
      (∀ i, σ (σ i) = i) ->
      (∀ i, (fun k => unitVec 6 i (σ k)) = unitVec 6 (σ i)) ->
      u (fun i => mk6 true true false false false false (σ i)) = true ->
      u (fun i => mk6 false false true true false false (σ i)) = true ->
      u (fun i => mk6 true true false false true false (σ i)) = true ->
      u (fun i => mk6 false false true true true false (σ i)) = true ->
      u (fun i => mk6 true true false false false true (σ i)) = true ->
      u (fun i => mk6 false false true true false true (σ i)) = true ->
      u (fun i => mk6 true true true true false false (σ i)) = true ->
      u (fun i => mk6 true true true true true false (σ i)) = true ->
      u (fun i => mk6 true true false false true true (σ i)) = true ->
      u (fun i => mk6 false false true true true true (σ i)) = true ->
      u (fun i => mk6 true true true true true true (σ i)) = true ->
      u (fun i => mk6 false false false false true true (σ i)) = false ->
      u (fun i => mk6 true false true false false false (σ i)) = false ->
      u (fun i => mk6 true false false true false false (σ i)) = false ->
      u (fun i => mk6 false true true false false false (σ i)) = false ->
      u (fun i => mk6 false true false true false false (σ i)) = false ->
      u (fun i => mk6 true false false false true false (σ i)) = true ->
      u (fun i => mk6 false true false false true false (σ i)) = false ->
      u (fun i => mk6 false false true false true false (σ i)) = false ->
      u (fun i => mk6 false false false true true false (σ i)) = false ->
      u (fun i => mk6 true false false false false true (σ i)) = false ->
      u (fun i => mk6 false true false false false true (σ i)) = false ->
      u (fun i => mk6 false false true false false true (σ i)) = false ->
      u (fun i => mk6 false false false true false true (σ i)) = false ->
      ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
    intro σ hinv hunit p01 p23 p014 p234 p015 p235 p0123 p01234 p0145 p2345 p012345 p45
      p02 p03 p12 p13 p04 p14 p24 p34 p05 p15 p25 p35
    let v : (Fin 6 -> Bool) -> Bool := fun y => u (fun i => y (σ i))
    apply u6_zero4_of_invol σ hinv
    exact u6_a2_zero4_of_bridge_04 (hasDegLe_perm6 hu σ) hu0 (fun i => by change u (fun k => unitVec 6 i (σ k)) = false; rw [hunit]; exact hu1 (σ i))
      p01 p23 p014 p234 p015 p235 p0123 p01234 p0145 p2345 p012345 p45
      p02 p03 p12 p13 p04 p14 p24 p34 p05 p15 p25 p35
  -- Helper: check each of the 12 off-block edges
  let mk_inv : (Fin 6 -> Fin 6) -> Prop := fun σ => ∀ i, σ (σ i) = i
  have hunit_of_inv : ∀ σ : Fin 6 -> Fin 6, (∀ i, σ (σ i) = i) -> ∀ i, (fun k => unitVec 6 i (σ k)) = unitVec 6 (σ i) := by
    intro σ hinv i; funext k; simp only [unitVec]
    by_cases hk : k = σ i
    · subst hk; rw [hinv]; simp
    · have hne : σ k ≠ i := fun h => hk (by rw [← h, hinv])
      simp [hk, hne]
  have b_02 := hb0 (mk6 true false true false false false)
  have b_03 := hb0 (mk6 true false false true false false)
  have b_12 := hb0 (mk6 false true true false false false)
  have b_13 := hb0 (mk6 false true false true false false)
  have b_04 := hb0 (mk6 true false false false true false)
  have b_14 := hb0 (mk6 false true false false true false)
  have b_24 := hb0 (mk6 false false true false true false)
  have b_34 := hb0 (mk6 false false false true true false)
  have b_05 := hb0 (mk6 true false false false false true)
  have b_15 := hb0 (mk6 false true false false false true)
  have b_25 := hb0 (mk6 false false true false false true)
  have b_35 := hb0 (mk6 false false false true false true)
  have hmk_eq : ∀ b0 b1 b2 b3 b4 b5 : Bool, r (mk6 b0 b1 b2 b3 b4 b5) = 0 ∨ r (mk6 b0 b1 b2 b3 b4 b5) = 1 := by
    intro b0 b1 b2 b3 b4 b5; dsimp only [r]; cases u (mk6 b0 b1 b2 b3 b4 b5) <;> simp [boolToInt]
  have hcase_nb :
      u (mk6 true false false true false false) = false ->
      u (mk6 false true true false false false) = false ->
      u (mk6 false true false true false false) = false ->
      u (mk6 true false false false true false) = false ->
      u (mk6 false true false false true false) = false ->
      u (mk6 false false true false true false) = false ->
      u (mk6 false false false true true false) = false ->
      u (mk6 true false false false false true) = false ->
      u (mk6 false true false false false true) = false ->
      u (mk6 false false true false false true) = false ->
      u (mk6 false false false true false true) = false ->
      ∃ p0 p1 : Fin 6, p0 ≠ p1 ∧ ∀ x : Fin 6 -> Bool, x p0 = false -> x p1 = false -> u x = false := by
    intro f03 f12 f13 f04 f14 f24 f34 f05 f15 f25 f35
    exact ⟨0, 2, by decide, u6_a2_zero4_of_no_bridge hu hu0 hu1 h01 h23 h014 h234 h015 h235 h0123 h0145 h2345 h45
      f03 f12 f13 f04 f14 f24 f34 f05 f15 f25 f35⟩
  -- Case split on whether any bridge edge (i in {0..3}, j in {4,5}) is true
  cases hv04 : u (mk6 true false false false true false) with
  | true =>
    have h1_04 : r (mk6 true false false false true false) = 1 := by simp [r, hv04, boolToInt]
    exact u6_a2_zero4_of_bridge_04 hu hu0 hu1 h01 h23 h014 h234 h015 h235 h0123 h01234 h0145 h2345 h012345 h45
      (hfalse _ (by omega)) (hfalse _ (by omega)) (hfalse _ (by omega)) (hfalse _ (by omega))
      hv04 (hfalse _ (by omega)) (hfalse _ (by omega)) (hfalse _ (by omega))
      (hfalse _ (by omega)) (hfalse _ (by omega)) (hfalse _ (by omega)) (hfalse _ (by omega))
  | false =>
    cases hv14 : u (mk6 false true false false true false) with
    | true =>
      have h1_14 : r (mk6 false true false false true false) = 1 := by simp [r, hv14, boolToInt]
      let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>1 | ⟨1,_⟩=>0 | ⟨2,_⟩=>2 | ⟨3,_⟩=>3 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
      have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b1 b0 b2 b3 b4 b5 := by
        intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
      refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals rw [hpeq]
      · exact h01
      · exact h23
      · exact h014
      · exact h234
      · exact h015
      · exact h235
      · exact h0123
      · exact h01234
      · exact h0145
      · exact h2345
      · exact h012345
      · exact h45
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hv14
      · exact hv04
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
      · exact hfalse _ (by omega)
    | false =>
      cases hv24 : u (mk6 false false true false true false) with
      | true =>
        have h1_24 : r (mk6 false false true false true false) = 1 := by simp [r, hv24, boolToInt]
        let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>2 | ⟨1,_⟩=>3 | ⟨2,_⟩=>0 | ⟨3,_⟩=>1 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
        have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b2 b3 b0 b1 b4 b5 := by
          intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
        refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals rw [hpeq]
        · exact h23
        · exact h01
        · exact h234
        · exact h014
        · exact h235
        · exact h015
        · exact h0123
        · exact h01234
        · exact h2345
        · exact h0145
        · exact h012345
        · exact h45
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
        · exact hv24
        · exact hfalse _ (by omega)
        · exact hv04
        · exact hv14
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
        · exact hfalse _ (by omega)
      | false =>
        cases hv34 : u (mk6 false false false true true false) with
        | true =>
          have h1_34 : r (mk6 false false false true true false) = 1 := by simp [r, hv34, boolToInt]
          let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>3 | ⟨1,_⟩=>2 | ⟨2,_⟩=>1 | ⟨3,_⟩=>0 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
          have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b3 b2 b1 b0 b4 b5 := by
            intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
          refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          all_goals rw [hpeq]
          · exact h23
          · exact h01
          · exact h234
          · exact h014
          · exact h235
          · exact h015
          · exact h0123
          · exact h01234
          · exact h2345
          · exact h0145
          · exact h012345
          · exact h45
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
          · exact hv34
          · exact hv24
          · exact hv14
          · exact hv04
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
          · exact hfalse _ (by omega)
        | false =>
          cases hv05 : u (mk6 true false false false false true) with
          | true =>
            have h1_05 : r (mk6 true false false false false true) = 1 := by simp [r, hv05, boolToInt]
            let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>2 | ⟨3,_⟩=>3 | ⟨4,_⟩=>5 | ⟨5,_⟩=>4
            have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b0 b1 b2 b3 b5 b4 := by
              intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
            refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            all_goals rw [hpeq]
            · exact h01
            · exact h23
            · exact h015
            · exact h235
            · exact h014
            · exact h234
            · exact h0123
            · exact h01235
            · exact h0145
            · exact h2345
            · exact h012345
            · exact h45
            · exact hfalse _ (by omega)
            · exact hfalse _ (by omega)
            · exact hfalse _ (by omega)
            · exact hfalse _ (by omega)
            · exact hv05
            · exact hfalse _ (by omega)
            · exact hfalse _ (by omega)
            · exact hfalse _ (by omega)
            · exact hv04
            · exact hv14
            · exact hv24
            · exact hv34
          | false =>
            cases hv15 : u (mk6 false true false false false true) with
            | true =>
              have h1_15 : r (mk6 false true false false false true) = 1 := by simp [r, hv15, boolToInt]
              let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>1 | ⟨1,_⟩=>0 | ⟨2,_⟩=>2 | ⟨3,_⟩=>3 | ⟨4,_⟩=>5 | ⟨5,_⟩=>4
              have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b1 b0 b2 b3 b5 b4 := by
                intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
              refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              all_goals rw [hpeq]
              · exact h01
              · exact h23
              · exact h015
              · exact h235
              · exact h014
              · exact h234
              · exact h0123
              · exact h01235
              · exact h0145
              · exact h2345
              · exact h012345
              · exact h45
              · exact hfalse _ (by omega)
              · exact hfalse _ (by omega)
              · exact hfalse _ (by omega)
              · exact hfalse _ (by omega)
              · exact hv15
              · exact hv05
              · exact hfalse _ (by omega)
              · exact hfalse _ (by omega)
              · exact hv14
              · exact hv04
              · exact hv24
              · exact hv34
            | false =>
              cases hv25 : u (mk6 false false true false false true) with
              | true =>
                have h1_25 : r (mk6 false false true false false true) = 1 := by simp [r, hv25, boolToInt]
                let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>2 | ⟨1,_⟩=>3 | ⟨2,_⟩=>0 | ⟨3,_⟩=>1 | ⟨4,_⟩=>5 | ⟨5,_⟩=>4
                have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b2 b3 b0 b1 b5 b4 := by
                  intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
                refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                all_goals rw [hpeq]
                · exact h23
                · exact h01
                · exact h235
                · exact h015
                · exact h234
                · exact h014
                · exact h0123
                · exact h01235
                · exact h2345
                · exact h0145
                · exact h012345
                · exact h45
                · exact hfalse _ (by omega)
                · exact hfalse _ (by omega)
                · exact hfalse _ (by omega)
                · exact hfalse _ (by omega)
                · exact hv25
                · exact hfalse _ (by omega)
                · exact hv05
                · exact hv15
                · exact hv24
                · exact hv34
                · exact hv04
                · exact hv14
              | false =>
                cases hv35 : u (mk6 false false false true false true) with
                | true =>
                  have h1_35 : r (mk6 false false false true false true) = 1 := by simp [r, hv35, boolToInt]
                  let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>3 | ⟨1,_⟩=>2 | ⟨2,_⟩=>1 | ⟨3,_⟩=>0 | ⟨4,_⟩=>5 | ⟨5,_⟩=>4
                  have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b3 b2 b1 b0 b5 b4 := by
                    intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
                  refine hbridge_perm σ (by decide) (hunit_of_inv σ (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                  all_goals rw [hpeq]
                  · exact h23
                  · exact h01
                  · exact h235
                  · exact h015
                  · exact h234
                  · exact h014
                  · exact h0123
                  · exact h01235
                  · exact h2345
                  · exact h0145
                  · exact h012345
                  · exact h45
                  · exact hfalse _ (by omega)
                  · exact hfalse _ (by omega)
                  · exact hfalse _ (by omega)
                  · exact hfalse _ (by omega)
                  · exact hv35
                  · exact hv25
                  · exact hv15
                  · exact hv05
                  · exact hv34
                  · exact hv24
                  · exact hv14
                  · exact hv04
                | false =>
                  -- No bridge edges! At most one cross edge among (0,2),(0,3),(1,2),(1,3)
                  cases hv03 : u (mk6 true false false true false false) with
                  | true =>
                    have h1_03 : r (mk6 true false false true false false) = 1 := by simp [r, hv03, boolToInt]
                    let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>3 | ⟨3,_⟩=>2 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
                    have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b0 b1 b3 b2 b4 b5 := by
                      intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
                    have hunit := hunit_of_inv σ (by decide)
                    apply u6_zero4_of_invol σ (by decide)
                    refine ⟨0, 2, by decide, u6_a2_zero4_of_no_bridge (hasDegLe_perm6 hu σ) hu0
                      (fun i => by simp only [hunit]; exact hu1 (σ i))
                      (by rw [hpeq]; exact h01) (by rw [hpeq]; exact h23) (by rw [hpeq]; exact h014) (by rw [hpeq]; exact h234)
                      (by rw [hpeq]; exact h015) (by rw [hpeq]; exact h235) (by rw [hpeq]; exact h0123) (by rw [hpeq]; exact h0145)
                      (by rw [hpeq]; exact h2345) (by rw [hpeq]; exact h45)
                      (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega))
                      (by rw [hpeq]; exact hv04) (by rw [hpeq]; exact hv14) (by rw [hpeq]; exact hv34) (by rw [hpeq]; exact hv24)
                      (by rw [hpeq]; exact hv05) (by rw [hpeq]; exact hv15) (by rw [hpeq]; exact hv35) (by rw [hpeq]; exact hv25)⟩
                  | false =>
                    cases hv12 : u (mk6 false true true false false false) with
                    | true =>
                      have h1_12 : r (mk6 false true true false false false) = 1 := by simp [r, hv12, boolToInt]
                      let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>1 | ⟨1,_⟩=>0 | ⟨2,_⟩=>2 | ⟨3,_⟩=>3 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
                      have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b1 b0 b2 b3 b4 b5 := by
                        intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
                      have hunit := hunit_of_inv σ (by decide)
                      apply u6_zero4_of_invol σ (by decide)
                      refine ⟨0, 2, by decide, u6_a2_zero4_of_no_bridge (hasDegLe_perm6 hu σ) hu0
                        (fun i => by simp only [hunit]; exact hu1 (σ i))
                        (by rw [hpeq]; exact h01) (by rw [hpeq]; exact h23) (by rw [hpeq]; exact h014) (by rw [hpeq]; exact h234)
                        (by rw [hpeq]; exact h015) (by rw [hpeq]; exact h235) (by rw [hpeq]; exact h0123) (by rw [hpeq]; exact h0145)
                        (by rw [hpeq]; exact h2345) (by rw [hpeq]; exact h45)
                        (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega))
                        (by rw [hpeq]; exact hv14) (by rw [hpeq]; exact hv04) (by rw [hpeq]; exact hv24) (by rw [hpeq]; exact hv34)
                        (by rw [hpeq]; exact hv15) (by rw [hpeq]; exact hv05) (by rw [hpeq]; exact hv25) (by rw [hpeq]; exact hv35)⟩
                    | false =>
                      cases hv13 : u (mk6 false true false true false false) with
                      | true =>
                        have h1_13 : r (mk6 false true false true false false) = 1 := by simp [r, hv13, boolToInt]
                        let σ : Fin 6 -> Fin 6 := fun i => match i with | ⟨0,_⟩=>1 | ⟨1,_⟩=>0 | ⟨2,_⟩=>3 | ⟨3,_⟩=>2 | ⟨4,_⟩=>4 | ⟨5,_⟩=>5
                        have hpeq : ∀ b0 b1 b2 b3 b4 b5 : Bool, (fun i => mk6 b0 b1 b2 b3 b4 b5 (σ i)) = mk6 b1 b0 b3 b2 b4 b5 := by
                          intro b0 b1 b2 b3 b4 b5; funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩ => rfl
                        have hunit := hunit_of_inv σ (by decide)
                        apply u6_zero4_of_invol σ (by decide)
                        refine ⟨0, 2, by decide, u6_a2_zero4_of_no_bridge (hasDegLe_perm6 hu σ) hu0
                          (fun i => by simp only [hunit]; exact hu1 (σ i))
                          (by rw [hpeq]; exact h01) (by rw [hpeq]; exact h23) (by rw [hpeq]; exact h014) (by rw [hpeq]; exact h234)
                          (by rw [hpeq]; exact h015) (by rw [hpeq]; exact h235) (by rw [hpeq]; exact h0123) (by rw [hpeq]; exact h0145)
                          (by rw [hpeq]; exact h2345) (by rw [hpeq]; exact h45)
                          (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega)) (by rw [hpeq]; exact hfalse _ (by omega))
                          (by rw [hpeq]; exact hv14) (by rw [hpeq]; exact hv04) (by rw [hpeq]; exact hv34) (by rw [hpeq]; exact hv24)
                          (by rw [hpeq]; exact hv15) (by rw [hpeq]; exact hv05) (by rw [hpeq]; exact hv35) (by rw [hpeq]; exact hv25)⟩
                      | false =>
                        exact hcase_nb hv03 hv12 hv13 hv04 hv14 hv24 hv34 hv05 hv15 hv25 hv35


/-- Lifting `deg3_n9_S4_U5_disj_forces` to `Fin 10` (`|S| = 4`, `|U| = 6`):
    if `f(0) = false`, `f(e_0..e_3) = true`, and `U = {a,b,c,d,e,g}` has two disjoint
    weight-2 ones `(a,b)` and `(c,d)`, then the induced `Fin 6` function
    `u(y0,y1,y2,y3,y4,y5) = f(0,0,0,0, a=y0, b=y1, c=y2, d=y3, e=y4, g=y5)` satisfies
    all 12 Theorem-1 forced `true` values of `u6_disj_forces_has_zero_4`. -/
theorem deg3_n10_S4_U6_disj_forces {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 10 0) = true) (hs1 : f (unitVec 10 1) = true)
    (hs2 : f (unitVec 10 2) = true) (hs3 : f (unitVec 10 3) = true)
    (a b c d e g : Fin 10)
    (ha : a.val ≥ 4) (hb : b.val ≥ 4) (hc : c.val ≥ 4) (hd : d.val ≥ 4) (he : e.val ≥ 4) (hg : g.val ≥ 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (heab : f (pairVec 10 a b) = true) (hecd : f (pairVec 10 c d) = true) :
    let u : (Fin 6 -> Bool) -> Bool := fun y =>
      f (fun k => if k = a then y 0 else if k = b then y 1 else if k = c then y 2
                  else if k = d then y 3 else if k = e then y 4 else if k = g then y 5 else false)
    u (mk6 true true false false false false) = true ∧
    u (mk6 false false true true false false) = true ∧
    u (mk6 true true false false true false) = true ∧
    u (mk6 false false true true true false) = true ∧
    u (mk6 true true false false false true) = true ∧
    u (mk6 false false true true false true) = true ∧
    u (mk6 true true true true false false) = true ∧
    u (mk6 true true true true true false) = true ∧
    u (mk6 true true true true false true) = true ∧
    u (mk6 true true false false true true) = true ∧
    u (mk6 false false true true true true) = true ∧
    u (mk6 true true true true true true) = true := by
  intro u
  have hge4_mem : ∀ k : Fin 10, k.val ≥ 4 -> k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e ∨ k = g := by
    intro k hk
    by_cases h1 : k = a; · exact Or.inl h1
    by_cases h2 : k = b; · exact Or.inr (Or.inl h2)
    by_cases h3 : k = c; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : k = d; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : k = e; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    by_cases h6 : k = g; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
    exfalso
    let L : List (Fin 10) := [k, a, b, c, d, e, g]
    have hnd : L.Nodup := by
      simp [L, h1, h2, h3, h4, h5, h6, hab, hac, had, hae, hag, hbc, hbd, hbe, hbg, hcd, hce, hcg, hde, hdg, heg]
    let hi : List (Fin 10) := (List.finRange 10).filter (fun x => decide (x.val ≥ 4))
    have hsub : ∀ x ∈ L, x ∈ hi := by
      intro x hx
      simp only [hi, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hlen : L.length ≤ hi.length := hnd.length_le_of_subset hsub
    have hhi_len : hi.length = 6 := by decide
    simp only [L, List.length_cons, List.length_nil] at hlen
    omega
  -- Helper: evaluate `f7` obtained by merging {a,b}->4, {c,d}->5, {e,g}->6
  let phi : Fin 10 -> SubstVal 7 := fun k =>
    if hlt : k.val < 4 then SubstVal.var ⟨k.val, by omega⟩
    else if k = a || k = b then SubstVal.var ⟨4, by omega⟩
    else if k = c || k = d then SubstVal.var ⟨5, by omega⟩
    else SubstVal.var ⟨6, by omega⟩
  let f7 : (Fin 7 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hf7_deg : BoolHasDegLe 3 f7 := hasDegLe_subst phi hf
  have hphi_0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  have hf7_0 : f7 (fun _ => false) = false := by dsimp only [f7]; rw [hphi_0]; exact hf0
  have hidx_inj : Function.Injective (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 7)) := by
    intro i j h; exact Fin.ext (by simpa using congrArg Fin.val h)
  have hunit_lt4 : ∀ (m : Fin 10) (hm : m.val < 4),
      (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨m.val, by omega⟩)) = unitVec 10 m := by
    intro m hm; funext k; dsimp only [phi]
    by_cases hlt : k.val < 4
    · simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, unitVec]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (⟨k.val, by omega⟩ : Fin 7) ≠ ⟨m.val, by omega⟩ := fun h => hkm (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hkm, hne]
    · simp only [hlt, ↓reduceDIte, unitVec]
      have hkm : k ≠ m := fun h => hlt (h ▸ hm)
      simp only [hkm, decide_false]
      have h4 : (⟨4, by omega⟩ : Fin 7) ≠ ⟨m.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h5 : (⟨5, by omega⟩ : Fin 7) ≠ ⟨m.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h6 : (⟨6, by omega⟩ : Fin 7) ≠ ⟨m.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      split
      · dsimp only [evalSubstVal, flipBit]; rw [ite_eq_right h4]
      · split
        · dsimp only [evalSubstVal, flipBit]; rw [ite_eq_right h5]
        · dsimp only [evalSubstVal, flipBit]; rw [ite_eq_right h6]
  have hsens7 : SensitiveCoords f7 (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩) := by
    intro i; rw [hf7_0]; dsimp only [f7]
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => have h := hunit_lt4 0 (by decide); have hidx : (⟨(⟨0, hi⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨(0 : Fin 10).val, by omega⟩ := rfl; rw [hidx, h]; simp [hs0]
    | 1 => have h := hunit_lt4 1 (by decide); have hidx : (⟨(⟨1, hi⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨(1 : Fin 10).val, by omega⟩ := rfl; rw [hidx, h]; simp [hs1]
    | 2 => have h := hunit_lt4 2 (by decide); have hidx : (⟨(⟨2, hi⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨(2 : Fin 10).val, by omega⟩ := rfl; rw [hidx, h]; simp [hs2]
    | 3 => have h := hunit_lt4 3 (by decide); have hidx : (⟨(⟨3, hi⟩ : Fin 6).val, by omega⟩ : Fin 7) = ⟨(3 : Fin 10).val, by omega⟩ := rfl; rw [hidx, h]; simp [hs3]
    | 4 =>
      have heq : (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨4, by omega⟩)) = pairVec 10 a b := by
        funext k; dsimp only [phi, pairVec]
        by_cases hlt : k.val < 4
        · have hka : k ≠ a := fun h => by rw [h] at hlt; omega
          have hkb : k ≠ b := fun h => by rw [h] at hlt; omega
          have hne4 : (⟨k.val, by omega⟩ : Fin 7) ≠ 4 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hlt, evalSubstVal, flipBit, hka, hkb, hne4]
        · simp only [hlt, ↓reduceDIte]
          by_cases hka : k = a; · subst hka; simp [evalSubstVal, flipBit]
          by_cases hkb : k = b; · subst hkb; simp [evalSubstVal, flipBit, hka]
          have : (k = a || k = b) = false := by simp [hka, hkb]
          rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
          split <;> simp [evalSubstVal, flipBit]
      rw [heq]; simp [heab]
    | 5 =>
      have heq : (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨5, by omega⟩)) = pairVec 10 c d := by
        funext k; dsimp only [phi, pairVec]
        by_cases hlt : k.val < 4
        · have hkc : k ≠ c := fun h => by rw [h] at hlt; omega
          have hkd : k ≠ d := fun h => by rw [h] at hlt; omega
          have hne5 : (⟨k.val, by omega⟩ : Fin 7) ≠ 5 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hlt, evalSubstVal, flipBit, hkc, hkd, hne5]
        · simp only [hlt, ↓reduceDIte]
          by_cases hkc : k = c; · subst hkc; simp [evalSubstVal, flipBit, hac.symm, hbc.symm]
          by_cases hkd : k = d; · subst hkd; simp [evalSubstVal, flipBit, had.symm, hbd.symm]
          by_cases hka : k = a; · subst hka; simp [evalSubstVal, flipBit, hkc, hkd]
          by_cases hkb : k = b; · subst hkb; simp [evalSubstVal, flipBit, hkc, hkd]
          have h1 : (k = a || k = b) = false := by simp [hka, hkb]
          have h2 : (k = c || k = d) = false := by simp [hkc, hkd]
          rw [h1, h2]; simp [evalSubstVal, flipBit]
      rw [heq]; simp [hecd]
  have hiso := deg3_sensitivity6_isolation (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩) hf7_deg hidx_inj hsens7
  -- Helper to equate phi-image to u-image
  have hphi_u : ∀ (b4 b5 b6 : Bool),
      f7 (fun j : Fin 7 => if j = ⟨4, by omega⟩ then b4 else if j = ⟨5, by omega⟩ then b5 else if j = ⟨6, by omega⟩ then b6 else false) =
      u (mk6 b4 b4 b5 b5 b6 b6) := by
    intro b4 b5 b6; dsimp only [f7, u]; congr 1; funext k; dsimp only [phi]
    by_cases hlt : k.val < 4
    · have hka : k ≠ a := fun h => by omega
      have hkb : k ≠ b := fun h => by omega
      have hkc : k ≠ c := fun h => by omega
      have hkd : k ≠ d := fun h => by omega
      have hke : k ≠ e := fun h => by omega
      have hkg : k ≠ g := fun h => by omega
      have hne4 : (⟨k.val, by omega⟩ : Fin 7) ≠ ⟨4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne5 : (⟨k.val, by omega⟩ : Fin 7) ≠ ⟨5, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne6 : (⟨k.val, by omega⟩ : Fin 7) ≠ ⟨6, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hlt, ↓reduceDIte, evalSubstVal, hka, hkb, hkc, hkd, hke, hkg, ↓reduceIte]
      rw [ite_eq_right hne4, ite_eq_right hne5, ite_eq_right hne6]
    · simp only [hlt, ↓reduceDIte]
      rcases hge4_mem k (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [evalSubstVal, mk6]
      · simp [evalSubstVal, mk6, hab.symm]
      · simp [evalSubstVal, mk6, hac.symm, hbc.symm]
      · simp [evalSubstVal, mk6, had.symm, hbd.symm, hcd.symm]
      · simp [evalSubstVal, mk6, hae.symm, hbe.symm, hce.symm, hde.symm]
      · simp [evalSubstVal, mk6, hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
  have hflip6 : ∀ (b4 b5 : Bool),
      u (mk6 b4 b4 b5 b5 true true) = u (mk6 b4 b4 b5 b5 false false) := by
    intro b4 b5
    rw [← hphi_u b4 b5 true, ← hphi_u b4 b5 false]
    apply hiso
    intro j; rcases j with ⟨jv, hj⟩
    dsimp only
    by_cases h4 : jv = 4
    · subst h4; rfl
    · by_cases h5 : jv = 5
      · subst h5; rfl
      · have hne4 : (⟨jv, by omega⟩ : Fin 7) ≠ ⟨4, by omega⟩ := fun h => h4 (congrArg Fin.val h)
        have hne5 : (⟨jv, by omega⟩ : Fin 7) ≠ ⟨5, by omega⟩ := fun h => h5 (congrArg Fin.val h)
        have hne6 : (⟨jv, by omega⟩ : Fin 7) ≠ ⟨6, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne4, ite_eq_right hne5, ite_eq_right hne6]
        rw [ite_eq_right hne4, ite_eq_right hne5, ite_eq_right hne6]
  -- Apply deg3_sens6_weight2_one on f7 with y_6 = false
  let h6 : (Fin 6 -> Bool) -> Bool := fun z => f7 (fun j : Fin 7 => if hj : j.val < 6 then z ⟨j.val, hj⟩ else false)
  have hh6_deg : BoolHasDegLe 3 h6 := by
    let psi : Fin 7 -> SubstVal 6 := fun j => if hj : j.val < 6 then SubstVal.var ⟨j.val, hj⟩ else SubstVal.constFalse
    have h := hasDegLe_subst psi hf7_deg
    have heq : (fun z => f7 (fun j => evalSubstVal (psi j) z)) = h6 := by
      funext z; dsimp only [h6, psi]; congr 1; funext j; split <;> rfl
    change HasDegLe 3 (fun y => boolToInt (h6 y))
    rw [← heq]
    exact h
  have hh6_0 : h6 (fun _ => false) = false := by
    dsimp only [h6]
    have : (fun j : Fin 7 => if hj : j.val < 6 then false else false) = (fun _ => false) := by funext j; split <;> rfl
    rw [this]; exact hf7_0
  have hh6_1 : ∀ i : Fin 6, h6 (unitVec 6 i) = true := by
    intro i; dsimp only [h6]
    have heq : (fun j : Fin 7 => if hj : j.val < 6 then unitVec 6 i ⟨j.val, hj⟩ else false) = flipBit (fun _ => false) ⟨i.val, by omega⟩ := by
      funext j; simp only [unitVec, flipBit]
      by_cases hj : j.val < 6
      · simp only [hj, ↓reduceDIte]
        by_cases hji : j = ⟨i.val, by omega⟩
        · rw [ite_eq_left hji, show (⟨j.val, hj⟩ : Fin 6) = i from Fin.ext (by have := congrArg Fin.val hji; dsimp at this; exact this)]; simp
        · have hne : (⟨j.val, hj⟩ : Fin 6) ≠ i := fun h => hji (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hji, hne]
      · simp only [hj, ↓reduceDIte]
        have : j ≠ ⟨i.val, by omega⟩ := fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [this]
    rw [heq]
    have := hsens7 i; rw [hf7_0] at this; simpa using this
  have hh6_45 : h6 (pairVec 6 4 5) = true := deg3_sens6_weight2_one hh6_deg hh6_0 hh6_1 4 5 (by decide)
  have hu_abcd : u (mk6 true true true true false false) = true := by
    rw [← hphi_u true true false]
    have heq : (fun j : Fin 7 => if j = ⟨4, by omega⟩ then true else if j = ⟨5, by omega⟩ then true else if j = ⟨6, by omega⟩ then false else false) =
               (fun j : Fin 7 => if hj : j.val < 6 then pairVec 6 4 5 ⟨j.val, hj⟩ else false) := by
      funext j; rcases j with ⟨jv, hj⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    rw [heq]; exact hh6_45
  have hu_ab : u (mk6 true true false false false false) = true := by
    dsimp only [u, mk6]
    have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then false
                else if k = d then false else if k = e then false else if k = g then false else false) = pairVec 10 a b := by
      funext k; simp only [pairVec]
      by_cases hka : k = a; · simp [hka]
      by_cases hkb : k = b; · simp [hkb]
      simp [hka, hkb]
    rw [heq]; exact heab
  have hu_cd : u (mk6 false false true true false false) = true := by
    dsimp only [u, mk6]
    have heq : (fun k : Fin 10 => if k = a then false else if k = b then false else if k = c then true
                else if k = d then true else if k = e then false else if k = g then false else false) = pairVec 10 c d := by
      funext k; simp only [pairVec]
      by_cases hka : k = a; · rw [hka]; simp [hac, had]
      by_cases hkb : k = b; · rw [hkb]; simp [hbc, hbd, hab.symm]
      by_cases hkc : k = c; · rw [hkc]; simp [hac.symm, hbc.symm]
      by_cases hkd : k = d; · rw [hkd]; simp [had.symm, hbd.symm, hcd.symm]
      simp [hka, hkb, hkc, hkd]
    rw [heq]; exact hecd
  -- Helper: apply `deg3_n9_S4_U5_disj_forces` by dropping `drop` (either `g` or `e`)
  have hdrop : ∀ (keep drop : Fin 10),
      keep.val ≥ 4 -> drop.val ≥ 4 ->
      a ≠ keep -> b ≠ keep -> c ≠ keep -> d ≠ keep ->
      a ≠ drop -> b ≠ drop -> c ≠ drop -> d ≠ drop -> keep ≠ drop ->
      f (fun k => if k = a then true else if k = b then true else if k = keep then true else false) = true ∧
      f (fun k => if k = c then true else if k = d then true else if k = keep then true else false) = true ∧
      f (fun k => if k = a then true else if k = b then true else if k = c then true else if k = d then true else if k = keep then true else false) = true := by
    intro keep drop hkeep hdropv hak hbk hck hdk hadr hbdr hcdr hddr hkd'
    let emb : Fin 9 -> Fin 10 := fun i => if i.val < drop.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by have := drop.isLt; omega⟩
    let idxOf : Fin 10 -> Fin 9 := fun k => if h : k.val < drop.val then ⟨k.val, by have := drop.isLt; omega⟩ else ⟨k.val - 1, by have := k.isLt; have := drop.isLt; omega⟩
    have hemb_idx : ∀ k : Fin 10, k ≠ drop -> emb (idxOf k) = k := by
      intro k hk; dsimp only [emb, idxOf]
      have hne : k.val ≠ drop.val := fun h => hk (Fin.ext h)
      by_cases hlt : k.val < drop.val
      · rw [dite_eq_left hlt, ite_eq_left hlt]
      · rw [dite_eq_right hlt, ite_eq_right (by omega : ¬(k.val - 1 < drop.val))]
        exact Fin.ext (by dsimp; omega)
    have hemb_ne : ∀ i : Fin 9, emb i ≠ drop := by
      intro i h; dsimp only [emb] at h
      by_cases hlt : i.val < drop.val
      · rw [ite_eq_left hlt] at h; have := congrArg Fin.val h; dsimp at this; omega
      · rw [ite_eq_right hlt] at h; have := congrArg Fin.val h; dsimp at this; omega
    have hidx_inj9 : ∀ x y : Fin 10, x ≠ drop -> y ≠ drop -> x ≠ y -> idxOf x ≠ idxOf y := by
      intro x y hx hy hxy heq
      apply hxy; rw [← hemb_idx x hx, ← hemb_idx y hy, heq]
    have hidx_ge4 : ∀ x : Fin 10, x.val ≥ 4 -> x ≠ drop -> (idxOf x).val ≥ 4 := by
      intro x hx hxd; dsimp only [idxOf]
      have hne : x.val ≠ drop.val := fun h => hxd (Fin.ext h)
      by_cases hlt : x.val < drop.val
      · simp only [dite_eq_left hlt]; exact hx
      · simp only [dite_eq_right hlt]; show x.val - 1 ≥ 4; omega
    let f9 : (Fin 9 -> Bool) -> Bool := fun y =>
      f (fun k => if k = drop then false else y (idxOf k))
    have hf9_deg : BoolHasDegLe 3 f9 := by
      let psi : Fin 10 -> SubstVal 9 := fun k => if k = drop then SubstVal.constFalse else SubstVal.var (idxOf k)
      have h := hasDegLe_subst psi hf
      have heq : (fun y => f (fun k => evalSubstVal (psi k) y)) = f9 := by
        funext y; dsimp only [f9, psi]; congr 1; funext k; split <;> rfl
      change HasDegLe 3 (fun y => boolToInt (f9 y))
      rw [← heq]
      exact h
    have hf9_0 : f9 (fun _ => false) = false := by
      dsimp only [f9]; have heq : (fun k : Fin 10 => if k = drop then false else false) = (fun _ => false) := by funext k; split <;> rfl
      rw [heq]; exact hf0
    have hf9_unit : ∀ m : Fin 10, m.val < 4 -> f9 (unitVec 9 (idxOf m)) = true := by
      intro m hm; dsimp only [f9]
      have hmd : m ≠ drop := fun h => by omega
      have heq : (fun k : Fin 10 => if k = drop then false else unitVec 9 (idxOf m) (idxOf k)) = unitVec 10 m := by
        funext k; simp only [unitVec]
        by_cases hkd : k = drop
        · subst hkd; simp [hmd.symm]
        · rw [ite_eq_right hkd]
          by_cases hkm : k = m
          · subst hkm; simp
          · have : idxOf k ≠ idxOf m := hidx_inj9 k m hkd hmd hkm
            simp [hkm, this]
      rw [heq]
      rcases m with ⟨mv, hmv⟩; match mv with | 0 => exact hs0 | 1 => exact hs1 | 2 => exact hs2 | 3 => exact hs3
    have hf9_s0 : f9 (unitVec 9 0) = true := by
      have : idxOf 0 = 0 := Fin.ext (by dsimp [idxOf]; split <;> omega)
      rw [← this]; exact hf9_unit 0 (by decide)
    have hf9_s1 : f9 (unitVec 9 1) = true := by
      have : idxOf 1 = 1 := Fin.ext (by dsimp [idxOf]; split <;> omega)
      rw [← this]; exact hf9_unit 1 (by decide)
    have hf9_s2 : f9 (unitVec 9 2) = true := by
      have : idxOf 2 = 2 := Fin.ext (by dsimp [idxOf]; split <;> omega)
      rw [← this]; exact hf9_unit 2 (by decide)
    have hf9_s3 : f9 (unitVec 9 3) = true := by
      have : idxOf 3 = 3 := by dsimp [idxOf]; rw [dite_eq_left (by show (3:Nat) < drop.val; omega)]; rfl
      rw [← this]; exact hf9_unit 3 (by decide)
    have hf9_eab : f9 (pairVec 9 (idxOf a) (idxOf b)) = true := by
      dsimp only [f9]
      have heq : (fun k : Fin 10 => if k = drop then false else pairVec 9 (idxOf a) (idxOf b) (idxOf k)) = pairVec 10 a b := by
        funext k; simp only [pairVec]
        by_cases hk : k = drop; · subst hk; simp [hadr.symm, hbdr.symm]
        rw [ite_eq_right hk]
        have h1 : decide (idxOf k = idxOf a) = decide (k = a) := by
          by_cases h : k = a; · subst h; simp
          · simp [h, hidx_inj9 k a hk hadr h]
        have h2 : decide (idxOf k = idxOf b) = decide (k = b) := by
          by_cases h : k = b; · subst h; simp
          · simp [h, hidx_inj9 k b hk hbdr h]
        rw [h1, h2]
      rw [heq]; exact heab
    have hf9_ecd : f9 (pairVec 9 (idxOf c) (idxOf d)) = true := by
      dsimp only [f9]
      have heq : (fun k : Fin 10 => if k = drop then false else pairVec 9 (idxOf c) (idxOf d) (idxOf k)) = pairVec 10 c d := by
        funext k; simp only [pairVec]
        by_cases hk : k = drop; · subst hk; simp [hcdr.symm, hddr.symm]
        rw [ite_eq_right hk]
        have h1 : decide (idxOf k = idxOf c) = decide (k = c) := by
          by_cases h : k = c; · subst h; simp
          · simp [h, hidx_inj9 k c hk hcdr h]
        have h2 : decide (idxOf k = idxOf d) = decide (k = d) := by
          by_cases h : k = d; · subst h; simp
          · simp [h, hidx_inj9 k d hk hddr h]
        rw [h1, h2]
      rw [heq]; exact hecd
    have hres := deg3_n9_S4_U5_disj_forces hf9_deg hf9_0 hf9_s0 hf9_s1 hf9_s2 hf9_s3
      (idxOf a) (idxOf b) (idxOf c) (idxOf d) (idxOf keep)
      (hidx_ge4 a ha hadr) (hidx_ge4 b hb hbdr) (hidx_ge4 c hc hcdr) (hidx_ge4 d hd hddr) (hidx_ge4 keep hkeep hkd')
      (hidx_inj9 a b hadr hbdr hab) (hidx_inj9 a c hadr hcdr hac) (hidx_inj9 a d hadr hddr had) (hidx_inj9 a keep hadr hkd' hak)
      (hidx_inj9 b c hbdr hcdr hbc) (hidx_inj9 b d hbdr hddr hbd) (hidx_inj9 b keep hbdr hkd' hbk)
      (hidx_inj9 c d hcdr hddr hcd) (hidx_inj9 c keep hcdr hkd' hck) (hidx_inj9 d keep hddr hkd' hdk)
      hf9_eab hf9_ecd
    refine ⟨?_, ?_, ?_⟩
    · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = keep then true else false) =
                 (fun k : Fin 10 => if k = drop then false else tripleVec 9 (idxOf a) (idxOf b) (idxOf keep) (idxOf k)) := by
        funext k; simp only [tripleVec]
        by_cases hk : k = drop
        · subst hk; simp [hadr.symm, hbdr.symm, hkd'.symm]
        · rw [ite_eq_right hk]
          have h1 : decide (idxOf k = idxOf a) = decide (k = a) := by
            by_cases h' : k = a
            · subst h'; simp
            · simp [h', hidx_inj9 k a hk hadr h']
          have h2 : decide (idxOf k = idxOf b) = decide (k = b) := by
            by_cases h' : k = b
            · subst h'; simp
            · simp [h', hidx_inj9 k b hk hbdr h']
          have h3 : decide (idxOf k = idxOf keep) = decide (k = keep) := by
            by_cases h' : k = keep
            · subst h'; simp
            · simp [h', hidx_inj9 k keep hk hkd' h']
          rw [h1, h2, h3]
          by_cases ha' : k = a
          · rw [ite_eq_left ha']; simp [ha']
          · by_cases hb' : k = b
            · rw [ite_eq_right ha', ite_eq_left hb']; simp [hb']
            · by_cases hk' : k = keep
              · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_left hk']; simp [hk']
              · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_right hk']; simp [ha', hb', hk']
      rw [heq]; exact hres.1
    · have heq : (fun k : Fin 10 => if k = c then true else if k = d then true else if k = keep then true else false) =
                 (fun k : Fin 10 => if k = drop then false else tripleVec 9 (idxOf c) (idxOf d) (idxOf keep) (idxOf k)) := by
        funext k; simp only [tripleVec]
        by_cases hk : k = drop
        · subst hk; simp [hcdr.symm, hddr.symm, hkd'.symm]
        · rw [ite_eq_right hk]
          have h1 : decide (idxOf k = idxOf c) = decide (k = c) := by
            by_cases h' : k = c
            · subst h'; simp
            · simp [h', hidx_inj9 k c hk hcdr h']
          have h2 : decide (idxOf k = idxOf d) = decide (k = d) := by
            by_cases h' : k = d
            · subst h'; simp
            · simp [h', hidx_inj9 k d hk hddr h']
          have h3 : decide (idxOf k = idxOf keep) = decide (k = keep) := by
            by_cases h' : k = keep
            · subst h'; simp
            · simp [h', hidx_inj9 k keep hk hkd' h']
          rw [h1, h2, h3]
          by_cases hc' : k = c
          · rw [ite_eq_left hc']; simp [hc']
          · by_cases hd' : k = d
            · rw [ite_eq_right hc', ite_eq_left hd']; simp [hd']
            · by_cases hk' : k = keep
              · rw [ite_eq_right hc', ite_eq_right hd', ite_eq_left hk']; simp [hk']
              · rw [ite_eq_right hc', ite_eq_right hd', ite_eq_right hk']; simp [hc', hd', hk']
      rw [heq]; exact hres.2.1
    · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then true else if k = d then true else if k = keep then true else false) =
                 (fun k : Fin 10 => if k = drop then false else
                    (decide (idxOf k = idxOf a) || decide (idxOf k = idxOf b) || decide (idxOf k = idxOf c) || decide (idxOf k = idxOf d) || decide (idxOf k = idxOf keep))) := by
        funext k
        by_cases hk : k = drop
        · subst hk; simp [hadr.symm, hbdr.symm, hcdr.symm, hddr.symm, hkd'.symm]
        · rw [ite_eq_right hk]
          have h1 : decide (idxOf k = idxOf a) = decide (k = a) := by
            by_cases h' : k = a
            · subst h'; simp
            · simp [h', hidx_inj9 k a hk hadr h']
          have h2 : decide (idxOf k = idxOf b) = decide (k = b) := by
            by_cases h' : k = b
            · subst h'; simp
            · simp [h', hidx_inj9 k b hk hbdr h']
          have h3 : decide (idxOf k = idxOf c) = decide (k = c) := by
            by_cases h' : k = c
            · subst h'; simp
            · simp [h', hidx_inj9 k c hk hcdr h']
          have h4 : decide (idxOf k = idxOf d) = decide (k = d) := by
            by_cases h' : k = d
            · subst h'; simp
            · simp [h', hidx_inj9 k d hk hddr h']
          have h5 : decide (idxOf k = idxOf keep) = decide (k = keep) := by
            by_cases h' : k = keep
            · subst h'; simp
            · simp [h', hidx_inj9 k keep hk hkd' h']
          rw [h1, h2, h3, h4, h5]
          by_cases ha' : k = a
          · rw [ite_eq_left ha']; simp [ha']
          · by_cases hb' : k = b
            · rw [ite_eq_right ha', ite_eq_left hb']; simp [hb']
            · by_cases hc' : k = c
              · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_left hc']; simp [hc']
              · by_cases hd' : k = d
                · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_right hc', ite_eq_left hd']; simp [hd']
                · by_cases hk' : k = keep
                  · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_right hc', ite_eq_right hd', ite_eq_left hk']; simp [hk']
                  · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_right hc', ite_eq_right hd', ite_eq_right hk']; simp [ha', hb', hc', hd', hk']
      rw [heq]; exact hres.2.2.2
  have ⟨he_abe, he_cde, he_abcde⟩ := hdrop e g he hg hae hbe hce hde hag hbg hcg hdg heg
  have ⟨hg_abg, hg_cdg, hg_abcdg⟩ := hdrop g e hg he hag hbg hcg hdg hae hbe hce hde heg.symm
  refine ⟨hu_ab, hu_cd, ?_, ?_, ?_, ?_, hu_abcd, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then false
                else if k = d then false else if k = e then true else if k = g then false else false) =
               (fun k : Fin 10 => if k = a then true else if k = b then true else if k = e then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm, hce]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm, hde]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact he_abe
  · have heq : (fun k : Fin 10 => if k = a then false else if k = b then false else if k = c then true
                else if k = d then true else if k = e then true else if k = g then false else false) =
               (fun k : Fin 10 => if k = c then true else if k = d then true else if k = e then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp [hac, had, hae]
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm, hbc, hbd, hbe]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact he_cde
  · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then false
                else if k = d then false else if k = e then false else if k = g then true else false) =
               (fun k : Fin 10 => if k = a then true else if k = b then true else if k = g then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm, hcg]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm, hdg]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm, heg]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact hg_abg
  · have heq : (fun k : Fin 10 => if k = a then false else if k = b then false else if k = c then true
                else if k = d then true else if k = e then false else if k = g then true else false) =
               (fun k : Fin 10 => if k = c then true else if k = d then true else if k = g then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp [hac, had, hag]
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm, hbc, hbd, hbg]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm, heg]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact hg_cdg
  · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then true
                else if k = d then true else if k = e then true else if k = g then false else false) =
               (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then true else if k = d then true else if k = e then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact he_abcde
  · have heq : (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then true
                else if k = d then true else if k = e then false else if k = g then true else false) =
               (fun k : Fin 10 => if k = a then true else if k = b then true else if k = c then true else if k = d then true else if k = g then true else false) := by
      funext k
      by_cases h1 : k = a; · rw [h1]; simp
      by_cases h2 : k = b; · rw [h2]; simp [hab.symm]
      by_cases h3 : k = c; · rw [h3]; simp [hac.symm, hbc.symm]
      by_cases h4 : k = d; · rw [h4]; simp [had.symm, hbd.symm, hcd.symm]
      by_cases h5 : k = e; · rw [h5]; simp [hae.symm, hbe.symm, hce.symm, hde.symm, heg]
      by_cases h6 : k = g; · rw [h6]; simp [hag.symm, hbg.symm, hcg.symm, hdg.symm, heg.symm]
      simp [h1, h2, h3, h4, h5, h6]
    dsimp only [u, mk6]; rw [heq]; exact hg_abcdg
  · rw [hflip6 true false]; exact hu_ab
  · rw [hflip6 false true]; exact hu_cd
  · rw [hflip6 true true]; exact hu_abcd

/-- **Main Theorem (`n = 10, |S| = 4, |U| = 6`)**:
    For any Boolean function `f : {0,1}^10 -> {0,1}` with `deg_R(f) <= 3`,
    `f(0) = false`, `f(e_0) = ... = f(e_3) = true`, and `f(e_4) = ... = f(e_9) = false`,
    `f` has a certificate of size `<= 6` at `0` (specifically fixing `0,1,2,3` and two
    distinct coordinates in `{4..9}`). -/
theorem deg3_cert_le_6_n10_S4_U6 {f : (Fin 10 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 10 0) = true) (hs1 : f (unitVec 10 1) = true)
    (hs2 : f (unitVec 10 2) = true) (hs3 : f (unitVec 10 3) = true)
    (hu4 : f (unitVec 10 4) = false) (hu5 : f (unitVec 10 5) = false)
    (hu6 : f (unitVec 10 6) = false) (hu7 : f (unitVec 10 7) = false)
    (hu8 : f (unitVec 10 8) = false) (hu9 : f (unitVec 10 9) = false) :
    ∃ (p0 p1 : Fin 6), p0 ≠ p1 ∧
      ∀ x : Fin 10 -> Bool,
        x 0 = false -> x 1 = false -> x 2 = false -> x 3 = false ->
        x ⟨p0.val + 4, by omega⟩ = false -> x ⟨p1.val + 4, by omega⟩ = false ->
        f x = f (fun _ => false) := by
  let u0 : (Fin 6 -> Bool) -> Bool := fun y =>
    f (fun k => if k.val < 4 then false else y ⟨k.val - 4, by omega⟩)
  have hu0_deg : BoolHasDegLe 3 u0 := by
    let phi : Fin 10 -> SubstVal 6 := fun k =>
      if k.val < 4 then SubstVal.constFalse else SubstVal.var ⟨k.val - 4, by omega⟩
    have h := hasDegLe_subst phi hf
    have heq : (fun y => f (fun k => evalSubstVal (phi k) y)) = u0 := by
      funext y; dsimp only [u0, phi]; congr 1; funext k; split <;> rfl
    change HasDegLe 3 (fun y => boolToInt (u0 y))
    rw [← heq]
    exact h
  have hu0_0 : u0 (fun _ => false) = false := by
    dsimp only [u0]; have heq : (fun k : Fin 10 => if k.val < 4 then false else false) = (fun _ => false) := by funext k; split <;> rfl
    rw [heq]; exact hf0
  have hu0_1 : ∀ i : Fin 6, u0 (unitVec 6 i) = false := by
    intro i; dsimp only [u0]
    have heq : (fun k : Fin 10 => if k.val < 4 then false else unitVec 6 i ⟨k.val - 4, by omega⟩) = unitVec 10 ⟨i.val + 4, by omega⟩ := by
      funext k; simp only [unitVec]
      by_cases hlt : k.val < 4
      · simp only [hlt, ↓reduceIte]
        have : k ≠ ⟨i.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [this]
      · simp only [hlt, ↓reduceIte]
        by_cases hk : k = ⟨i.val + 4, by omega⟩
        · have hval : k.val = i.val + 4 := congrArg Fin.val hk
          have hsub : (⟨k.val - 4, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
          rw [decide_eq_true hk, decide_eq_true hsub]
        · have hsub_ne : (⟨k.val - 4, by omega⟩ : Fin 6) ≠ i := fun h => hk (Fin.ext (show k.val = i.val + 4 by have hv : k.val - 4 = i.val := congrArg Fin.val h; have hge : 4 ≤ k.val := Nat.le_of_not_lt hlt; omega))
          rw [decide_eq_false hk, decide_eq_false hsub_ne]
    rw [heq]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact hu4 | 1 => exact hu5 | 2 => exact hu6
    | 3 => exact hu7 | 4 => exact hu8 | 5 => exact hu9
  have hcert_from_u0 : ∀ p0 p1 : Fin 6, p0 ≠ p1 ->
      (∀ y : Fin 6 -> Bool, y p0 = false -> y p1 = false -> u0 y = false) ->
      ∃ q0 q1 : Fin 6, q0 ≠ q1 ∧
        ∀ x : Fin 10 -> Bool,
          x 0 = false -> x 1 = false -> x 2 = false -> x 3 = false ->
          x ⟨q0.val + 4, by omega⟩ = false -> x ⟨q1.val + 4, by omega⟩ = false ->
          f x = f (fun _ => false) := by
    intro p0 p1 hne hzero
    refine ⟨p0, p1, hne, ?_⟩
    intro x h0 h1 h2 h3 hp0 hp1
    rw [hf0]
    have hy := hzero (fun i => x ⟨i.val + 4, by omega⟩) hp0 hp1
    dsimp only [u0] at hy
    have hx_eq : (fun k : Fin 10 => if k.val < 4 then false else x ⟨k.val - 4 + 4, by omega⟩) = x := by
      funext k
      by_cases hlt : k.val < 4
      · simp only [hlt, ↓reduceIte]
        rcases k with ⟨kv, hkv⟩
        match kv with | 0 => exact h0.symm | 1 => exact h1.symm | 2 => exact h2.symm | 3 => exact h3.symm
      · simp only [hlt, ↓reduceIte]; exact congrArg x (Fin.ext (by dsimp; omega))
    rwa [hx_eq] at hy
  by_cases hdisj : ∃ i0 i1 i2 i3 : Fin 6,
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      u0 (pairVec 6 i0 i1) = true ∧ u0 (pairVec 6 i2 i3) = true
  · rcases hdisj with ⟨i0, i1, i2, i3, h01, h02, h03, h12, h13, h23, he01, he23⟩
    -- Pick the two remaining indices i4, i5 in Fin 6
    let rem : List (Fin 6) := (List.finRange 6).filter (fun k => decide (k ≠ i0) && decide (k ≠ i1) && decide (k ≠ i2) && decide (k ≠ i3))
    have hrem_mem : ∀ k : Fin 6, k ≠ i0 -> k ≠ i1 -> k ≠ i2 -> k ≠ i3 -> k ∈ rem := by
      intro k hk0 hk1 hk2 hk3
      simp only [rem, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩
    have hrem_nodup : rem.Nodup := (List.nodup_finRange 6).filter _
    have hrem_sub : ∀ k ∈ rem, k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2 ∧ k ≠ i3 := by
      intro k hk
      simp only [rem, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
    have hlen_rem : rem.length = 2 := by
      have hall : ∀ k : Fin 6, k ∈ [i0, i1, i2, i3] ++ rem := by
        intro k
        by_cases hk0 : k = i0; · simp [hk0]
        by_cases hk1 : k = i1; · simp [hk1]
        by_cases hk2 : k = i2; · simp [hk2]
        by_cases hk3 : k = i3; · simp [hk3]
        exact List.mem_append_right _ (hrem_mem k hk0 hk1 hk2 hk3)
      have hnd_all : ([i0, i1, i2, i3] ++ rem).Nodup := by
        rw [List.nodup_append]
        refine ⟨by simp [h01, h02, h03, h12, h13, h23], hrem_nodup, ?_⟩
        intro x hx y hy hxy; subst hxy
        have ⟨a0, a1, a2, a3⟩ := hrem_sub x hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact a0 rfl
        · exact a1 rfl
        · exact a2 rfl
        · exact a3 rfl
      have hle1 : ([i0, i1, i2, i3] ++ rem).length ≤ 6 := fin6_nodup_len_le _ hnd_all
      have hge1 : 6 ≤ ([i0, i1, i2, i3] ++ rem).length := by
        have := List.Nodup.length_le_of_subset (List.nodup_finRange 6) (fun k _ => hall k)
        simpa using this
      simp only [List.length_append, List.length_cons, List.length_nil] at hle1 hge1
      omega
    cases hrem_eq : rem with
    | nil => simp [hrem_eq] at hlen_rem
    | cons i4 r1 =>
      cases r1 with
      | nil => simp [hrem_eq] at hlen_rem
      | cons i5 r2 =>
        have hr2 : r2 = [] := by simp [hrem_eq] at hlen_rem; exact hlen_rem
        subst hr2
        have hnd_rem : ([i4, i5] : List (Fin 6)).Nodup := by rw [← hrem_eq]; exact hrem_nodup
        have h45 : i4 ≠ i5 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_rem; exact fun h => hnd_rem.1 h
        have ⟨h40, h41, h42, h43⟩ := hrem_sub i4 (by rw [hrem_eq]; simp)
        have ⟨h50, h51, h52, h53⟩ := hrem_sub i5 (by rw [hrem_eq]; simp)
        let lift : Fin 6 -> Fin 10 := fun i => ⟨i.val + 4, by omega⟩
        have hlift_inj : Function.Injective lift := fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [lift] at this; omega)
        have hpair_lift : ∀ p q : Fin 6, f (pairVec 10 (lift p) (lift q)) = u0 (pairVec 6 p q) := by
          intro p q; dsimp only [u0]; congr 1; funext k; simp only [pairVec]
          by_cases hlt : k.val < 4
          · simp only [hlt, ↓reduceIte]
            have h1 : k ≠ lift p := fun h => by have := congrArg Fin.val h; dsimp [lift] at this; omega
            have h2 : k ≠ lift q := fun h => by have := congrArg Fin.val h; dsimp [lift] at this; omega
            simp [h1, h2]
          · simp only [hlt, ↓reduceIte]
            have h1 : decide (k = lift p) = decide ((⟨k.val - 4, by omega⟩ : Fin 6) = p) := by
              by_cases h : k = lift p; · subst h; simp [lift]
              · have : (⟨k.val - 4, by omega⟩ : Fin 6) ≠ p := fun he => h (Fin.ext (by have := congrArg Fin.val he; dsimp [lift] at *; omega))
                simp [h, this]
            have h2 : decide (k = lift q) = decide ((⟨k.val - 4, by omega⟩ : Fin 6) = q) := by
              by_cases h : k = lift q; · subst h; simp [lift]
              · have : (⟨k.val - 4, by omega⟩ : Fin 6) ≠ q := fun he => h (Fin.ext (by have := congrArg Fin.val he; dsimp [lift] at *; omega))
                simp [h, this]
            rw [h1, h2]
        have hforced := deg3_n10_S4_U6_disj_forces hf hf0 hs0 hs1 hs2 hs3
          (lift i0) (lift i1) (lift i2) (lift i3) (lift i4) (lift i5)
          (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega)
          (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega)
          (fun h => h01 (hlift_inj h)) (fun h => h02 (hlift_inj h)) (fun h => h03 (hlift_inj h))
          (fun h => h40.symm (hlift_inj h)) (fun h => h50.symm (hlift_inj h))
          (fun h => h12 (hlift_inj h)) (fun h => h13 (hlift_inj h))
          (fun h => h41.symm (hlift_inj h)) (fun h => h51.symm (hlift_inj h))
          (fun h => h23 (hlift_inj h)) (fun h => h42.symm (hlift_inj h)) (fun h => h52.symm (hlift_inj h))
          (fun h => h43.symm (hlift_inj h)) (fun h => h53.symm (hlift_inj h)) (fun h => h45 (hlift_inj h))
          (by rw [hpair_lift]; exact he01) (by rw [hpair_lift]; exact he23)
        let u : (Fin 6 -> Bool) -> Bool := fun y =>
          f (fun k => if k = lift i0 then y 0 else if k = lift i1 then y 1 else if k = lift i2 then y 2
                      else if k = lift i3 then y 3 else if k = lift i4 then y 4 else if k = lift i5 then y 5 else false)
        let σ : Fin 6 -> Fin 6 := fun j =>
          match j with
          | ⟨0,_⟩ => i0 | ⟨1,_⟩ => i1 | ⟨2,_⟩ => i2 | ⟨3,_⟩ => i3 | ⟨4,_⟩ => i4 | ⟨5,_⟩ => i5
        have hσ_inj : Function.Injective σ := by
          intro x y h; rcases x with ⟨xv, hx⟩; rcases y with ⟨yv, hy⟩
          match xv, yv with
          | 0,0|1,1|2,2|3,3|4,4|5,5 => rfl
          | 0,1 => exact absurd h h01 | 0,2 => exact absurd h h02 | 0,3 => exact absurd h h03
          | 0,4 => exact absurd h h40.symm | 0,5 => exact absurd h h50.symm
          | 1,0 => exact absurd h h01.symm | 1,2 => exact absurd h h12 | 1,3 => exact absurd h h13
          | 1,4 => exact absurd h h41.symm | 1,5 => exact absurd h h51.symm
          | 2,0 => exact absurd h h02.symm | 2,1 => exact absurd h h12.symm | 2,3 => exact absurd h h23
          | 2,4 => exact absurd h h42.symm | 2,5 => exact absurd h h52.symm
          | 3,0 => exact absurd h h03.symm | 3,1 => exact absurd h h13.symm | 3,2 => exact absurd h h23.symm
          | 3,4 => exact absurd h h43.symm | 3,5 => exact absurd h h53.symm
          | 4,0 => exact absurd h h40 | 4,1 => exact absurd h h41 | 4,2 => exact absurd h h42
          | 4,3 => exact absurd h h43 | 4,5 => exact absurd h h45
          | 5,0 => exact absurd h h50 | 5,1 => exact absurd h h51 | 5,2 => exact absurd h h52
          | 5,3 => exact absurd h h53 | 5,4 => exact absurd h h45.symm
        let τ : Fin 6 -> Fin 6 := fun m =>
          if m = i0 then 0 else if m = i1 then 1 else if m = i2 then 2
          else if m = i3 then 3 else if m = i4 then 4 else 5
        have hστ : ∀ m : Fin 6, σ (τ m) = m := by
          intro m; dsimp only [τ]
          by_cases hm0 : m = i0; · rw [ite_eq_left hm0, hm0]
          rw [ite_eq_right hm0]
          by_cases hm1 : m = i1; · rw [ite_eq_left hm1, hm1]
          rw [ite_eq_right hm1]
          by_cases hm2 : m = i2; · rw [ite_eq_left hm2, hm2]
          rw [ite_eq_right hm2]
          by_cases hm3 : m = i3; · rw [ite_eq_left hm3, hm3]
          rw [ite_eq_right hm3]
          have hmem : m ∈ rem := hrem_mem m hm0 hm1 hm2 hm3
          rw [hrem_eq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · rw [ite_eq_left rfl]
          · rw [ite_eq_right h45.symm]
        have hu_eq_u0 : ∀ y : Fin 6 -> Bool, u y = u0 (fun m => y (τ m)) := by
          intro y; dsimp only [u, u0]; congr 1; funext k
          by_cases hlt : k.val < 4
          · simp only [hlt, ↓reduceIte]
            have : ∀ p : Fin 6, k ≠ lift p := fun p h => by have := congrArg Fin.val h; dsimp [lift] at this; omega
            simp [this]
          · simp only [hlt, ↓reduceIte]
            let m : Fin 6 := ⟨k.val - 4, by omega⟩
            have hkm : ∀ p : Fin 6, (k = lift p) ↔ (m = p) := fun p =>
              ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [lift, m] at *; omega),
               fun h => Fin.ext (by have := congrArg Fin.val h; dsimp [lift, m] at *; omega)⟩
            dsimp only [τ]
            have hkmn : ∀ p : Fin 6, m ≠ p -> k ≠ lift p := fun p hmp hkl => hmp ((hkm p).mp hkl)
            by_cases hm0 : m = i0
            · rw [ite_eq_left hm0, ite_eq_left ((hkm i0).mpr hm0)]
            by_cases hm1 : m = i1
            · rw [ite_eq_right hm0, ite_eq_left hm1, ite_eq_right (hkmn i0 hm0), ite_eq_left ((hkm i1).mpr hm1)]
            by_cases hm2 : m = i2
            · rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2, ite_eq_right (hkmn i0 hm0), ite_eq_right (hkmn i1 hm1), ite_eq_left ((hkm i2).mpr hm2)]
            by_cases hm3 : m = i3
            · rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3, ite_eq_right (hkmn i0 hm0), ite_eq_right (hkmn i1 hm1), ite_eq_right (hkmn i2 hm2), ite_eq_left ((hkm i3).mpr hm3)]
            have hmem : m ∈ rem := hrem_mem m hm0 hm1 hm2 hm3
            rw [hrem_eq] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hm4 | hm5
            · rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, ite_eq_left hm4,
                  ite_eq_right (hkmn i0 hm0), ite_eq_right (hkmn i1 hm1), ite_eq_right (hkmn i2 hm2), ite_eq_right (hkmn i3 hm3), ite_eq_left ((hkm i4).mpr hm4)]
            · have hm4ne : m ≠ i4 := fun h => h45 (h.symm.trans hm5)
              rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, ite_eq_right hm4ne,
                  ite_eq_right (hkmn i0 hm0), ite_eq_right (hkmn i1 hm1), ite_eq_right (hkmn i2 hm2), ite_eq_right (hkmn i3 hm3), ite_eq_right (hkmn i4 hm4ne), ite_eq_left ((hkm i5).mpr hm5)]
        have hu_deg : BoolHasDegLe 3 u := by
          have : u = (fun y => u0 (fun m => y (τ m))) := funext hu_eq_u0
          rw [this]; exact hasDegLe_perm6 hu0_deg τ
        have hu_0 : u (fun _ => false) = false := by rw [hu_eq_u0 (fun _ => false)]; exact hu0_0
        have hu_1 : ∀ i : Fin 6, u (unitVec 6 i) = false := by
          intro i; rw [hu_eq_u0 (unitVec 6 i)]
          have : (fun m : Fin 6 => unitVec 6 i (τ m)) = unitVec 6 (σ i) := by
            funext m; simp only [unitVec]
            by_cases h : m = σ i
            · subst h
              have hτσ : τ (σ i) = i := hσ_inj (by rw [hστ])
              rw [hτσ]; simp
            · have hne : τ m ≠ i := fun he => h (by rw [← he, hστ])
              simp [h, hne]
          rw [this]; exact hu0_1 (σ i)
        rcases u6_disj_forces_has_zero_4 hu_deg hu_0 hu_1
          hforced.1 hforced.2.1 hforced.2.2.1 hforced.2.2.2.1 hforced.2.2.2.2.1 hforced.2.2.2.2.2.1
          hforced.2.2.2.2.2.2.1 hforced.2.2.2.2.2.2.2.1 hforced.2.2.2.2.2.2.2.2.1
          hforced.2.2.2.2.2.2.2.2.2.1 hforced.2.2.2.2.2.2.2.2.2.2.1 hforced.2.2.2.2.2.2.2.2.2.2.2
          with ⟨p0, p1, hpne, hzero⟩
        apply hcert_from_u0 (σ p0) (σ p1) (fun h => hpne (hσ_inj h))
        intro y hy0 hy1
        have := hzero (fun j => y (σ j)) hy0 hy1
        rw [hu_eq_u0 (fun j => y (σ j))] at this
        have hy_eq : (fun m : Fin 6 => y (σ (τ m))) = y := by funext m; rw [hστ]
        rwa [hy_eq] at this
  · have hnd : ∀ a b c d : Fin 6,
        a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
        u0 (pairVec 6 a b) = true -> u0 (pairVec 6 c d) = false := by
      intro a b c d h1 h2 h3 h4 h5 h6 he1
      cases hval : u0 (pairVec 6 c d) with
      | false => rfl
      | true => exact absurd ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, he1, hval⟩ hdisj
    rcases u6_no_disj_edges_has_zero_4 hu0_deg hu0_0 hu0_1 hnd with ⟨p0, p1, hne, hzero⟩
    exact hcert_from_u0 p0 p1 hne hzero

end Deg3CertN10S4U6
