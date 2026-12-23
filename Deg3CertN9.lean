/-
  Exact n = 9 Certificate Complexity Bound C_3(9) = 6 and Tight s <= 5 Lower Bound
  for Real Degree <= 3 Boolean Functions (Pure Lean 4, zero Mathlib):

  1. Upper Bound (`deg3_cert_le_6_n9`, Zero Search):
     For EVERY Boolean function f : (Fin 9 -> Bool) -> Bool of real multilinear
     degree <= 3 and EVERY input x0 : Fin 9 -> Bool, there exists a certificate
     S : List (Fin 9) of length <= 6 certifying f at x0 (hence C(f) <= 6).
  2. Tight Lower Bound with s(f) <= 5 (`deg3_witness_s5_c6_d6_n9`):
     Explicit 9-variable (7-relevant-variable) real degree <= 3 Boolean function
     with sensitivity s(f) <= 5 everywhere, certificate complexity C(f) >= 6
     (hence C(f) = 6), and decision tree depth D(f) >= 6.

  Zero sorry, zero admit, zero custom axioms, zero native_decide.
-/
import Deg3Isolation

/-! ## Section 1: Exact Level-Sum Identities & Combinatorial Helpers -/

/-- Exact 4-variable degree <= 1 level-sum identity: `3*S0 - S1 + S4 = 0`. -/
theorem deg1_level_id_4 {r : (Fin 4 -> Bool) -> Int} (hr : HasDegLe 1 r) :
    3 * sumLevel 4 0 r - sumLevel 4 1 r + sumLevel 4 4 r = 0 := by
  have h := sumLevel_lincomb_zero 4 1 [(3, 0), (-1, 1), (1, 4)]
    (fun w hw => by
      match w with
      | 0 | 1 => rfl
      | _ + 2 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- Exact 4-variable cubic alternating level-sum identity: `S0 - S1 + S2 - S3 + S4 = 0`. -/
theorem deg3_alt_sum_4 {r : (Fin 4 -> Bool) -> Int} (hr : HasDegLe 3 r) :
    sumLevel 4 0 r - sumLevel 4 1 r + sumLevel 4 2 r - sumLevel 4 3 r + sumLevel 4 4 r = 0 := by
  have h := sumLevel_lincomb_zero 4 3 [(1, 0), (-1, 1), (1, 2), (-1, 3), (1, 4)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- Exact 5-variable cubic level-sum identity (a): `4*S0 - 3*S1 + 2*S2 - S3 + S5 = 0`. -/
theorem deg3_level_id_5a {r : (Fin 5 -> Bool) -> Int} (hr : HasDegLe 3 r) :
    4 * sumLevel 5 0 r - 3 * sumLevel 5 1 r + 2 * sumLevel 5 2 r - sumLevel 5 3 r + sumLevel 5 5 r = 0 := by
  have h := sumLevel_lincomb_zero 5 3 [(4, 0), (-3, 1), (2, 2), (-1, 3), (1, 5)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- Exact 5-variable cubic level-sum identity (b): `3*S0 - 2*S1 + S2 - S4 + 2*S5 = 0`. -/
theorem deg3_level_id_5b {r : (Fin 5 -> Bool) -> Int} (hr : HasDegLe 3 r) :
    3 * sumLevel 5 0 r - 2 * sumLevel 5 1 r + sumLevel 5 2 r - sumLevel 5 4 r + 2 * sumLevel 5 5 r = 0 := by
  have h := sumLevel_lincomb_zero 5 3 [(3, 0), (-2, 1), (1, 2), (-1, 4), (2, 5)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- Exact 6-variable cubic level-sum identity (c): `10*S0 - 6*S1 + 3*S2 - S3 + S6 = 0`. -/
theorem deg3_level_id_6c {r : (Fin 6 -> Bool) -> Int} (hr : HasDegLe 3 r) :
    10 * sumLevel 6 0 r - 6 * sumLevel 6 1 r + 3 * sumLevel 6 2 r - sumLevel 6 3 r + sumLevel 6 6 r = 0 := by
  have h := sumLevel_lincomb_zero 6 3 [(10, 0), (-6, 1), (3, 2), (-1, 3), (1, 6)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hr
  simp only [evalLevelLinComb] at h
  omega

/-- Triple vector `e_a ∨ e_b ∨ e_c` in `{0,1}^N`. -/
def tripleVec (N : Nat) (a b c : Fin N) : Fin N -> Bool :=
  fun k => decide (k = a) || decide (k = b) || decide (k = c)

/-- Concrete 4-bit vector constructor matching `sumLevel 4`. -/
def vec4 (b0 b1 b2 b3 : Bool) : Fin 4 -> Bool :=
  consVec b0 (consVec b1 (consVec b2 (consVec b3 (fun i => Fin.elim0 i))))

/-- Concrete 5-bit vector constructor matching `sumLevel 5`. -/
def vec5 (b0 b1 b2 b3 b4 : Bool) : Fin 5 -> Bool :=
  consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (fun i => Fin.elim0 i)))))

/-- Concrete 6-bit vector constructor matching `sumLevel 6`. -/
def vec6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 -> Bool :=
  consVec b0 (consVec b1 (consVec b2 (consVec b3 (consVec b4 (consVec b5 (fun i => Fin.elim0 i))))))

/-- Concrete 9-bit vector constructor. -/
def vec9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Fin 9 -> Bool := fun i =>
  match i with
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7
  | ⟨8, _⟩ => b8

theorem sumLevel4_deg1_expand (r : (Fin 4 -> Bool) -> Int) :
    3 * sumLevel 4 0 r - sumLevel 4 1 r + sumLevel 4 4 r =
      3 * r (vec4 false false false false)
      - (r (vec4 false false false true) + r (vec4 false false true false) +
         r (vec4 false true false false) + r (vec4 true false false false))
      + r (vec4 true true true true) := by
  simp only [sumLevel, vec4]
  omega

theorem sumLevel4_alt_expand (r : (Fin 4 -> Bool) -> Int) :
    sumLevel 4 0 r - sumLevel 4 1 r + sumLevel 4 2 r - sumLevel 4 3 r + sumLevel 4 4 r =
      r (vec4 false false false false)
      - (r (vec4 false false false true) + r (vec4 false false true false) +
         r (vec4 false true false false) + r (vec4 true false false false))
      + (r (vec4 false false true true) + r (vec4 false true false true) +
         r (vec4 false true true false) + r (vec4 true false false true) +
         r (vec4 true false true false) + r (vec4 true true false false))
      - (r (vec4 false true true true) + r (vec4 true false true true) +
         r (vec4 true true false true) + r (vec4 true true true false))
      + r (vec4 true true true true) := by
  simp only [sumLevel, vec4]
  omega

theorem sumLevel5_2_expand (r : (Fin 5 -> Bool) -> Int) :
    sumLevel 5 2 r =
      r (vec5 false false false true true) + r (vec5 false false true false true) +
      r (vec5 false false true true false) + r (vec5 false true false false true) +
      r (vec5 false true false true false) + r (vec5 false true true false false) +
      r (vec5 true false false false true) + r (vec5 true false false true false) +
      r (vec5 true false true false false) + r (vec5 true true false false false) := by
  simp only [sumLevel, vec5]
  omega

theorem sumLevel5_3_expand (r : (Fin 5 -> Bool) -> Int) :
    sumLevel 5 3 r =
      r (vec5 false false true true true) + r (vec5 false true false true true) +
      r (vec5 false true true false true) + r (vec5 false true true true false) +
      r (vec5 true false false true true) + r (vec5 true false true false true) +
      r (vec5 true false true true false) + r (vec5 true true false false true) +
      r (vec5 true true false true false) + r (vec5 true true true false false) := by
  simp only [sumLevel, vec5]
  omega

theorem sumLevel5_4_expand (r : (Fin 5 -> Bool) -> Int) :
    sumLevel 5 4 r =
      r (vec5 false true true true true) + r (vec5 true false true true true) +
      r (vec5 true true false true true) + r (vec5 true true true false true) +
      r (vec5 true true true true false) := by
  simp only [sumLevel, vec5]
  omega

theorem sumLevel5_5_expand (r : (Fin 5 -> Bool) -> Int) :
    sumLevel 5 5 r = r (vec5 true true true true true) := by
  simp only [sumLevel, vec5]
  omega

theorem nodup_filter {α : Type} (p : α -> Bool) (L : List α) (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a with
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

theorem filter_compl_length {α : Type} (p : α -> Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem nodup_getElem_inj {α : Type} (L : List α) (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (heq : L[i]'hi = L[j]'hj) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso; exact hnd.1 (heq ▸ List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso; exact hnd.1 (heq.symm ▸ List.getElem_mem _)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

/-- If three distinct coordinates `a, b, c` in `Fin 9` form an all-zero 3-subcube at `0^9`,
    then leaving out `{a, b, c}` gives a size-6 certificate at `0^9`. -/
theorem cert_le_6_of_zero_triple {f : (Fin 9 -> Bool) -> Bool}
    (hf0 : f (fun _ => false) = false)
    {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f (unitVec 9 a) = false) (hb : f (unitVec 9 b) = false) (hc : f (unitVec 9 c) = false)
    (hab_f : f (pairVec 9 a b) = false) (hac_f : f (pairVec 9 a c) = false)
    (hbc_f : f (pairVec 9 b c) = false) (habc_f : f (tripleVec 9 a b c) = false) :
    ∃ S : List (Fin 9), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  let S := (((List.finRange 9).erase a).erase b).erase c
  have ha_mem : a ∈ List.finRange 9 := List.mem_finRange a
  have hb_mem : b ∈ (List.finRange 9).erase a :=
    (List.mem_erase_of_ne (Ne.symm hab)).mpr (List.mem_finRange b)
  have hc_mem : c ∈ ((List.finRange 9).erase a).erase b :=
    (List.mem_erase_of_ne (Ne.symm hbc)).mpr ((List.mem_erase_of_ne (Ne.symm hac)).mpr (List.mem_finRange c))
  have hlen1 : ((List.finRange 9).erase a).length = 8 := by
    rw [List.length_erase_of_mem ha_mem]; rfl
  have hlen2 : (((List.finRange 9).erase a).erase b).length = 7 := by
    have := List.length_erase_of_mem hb_mem; rw [hlen1] at this; omega
  have hlen3 : S.length = 6 := by
    have := List.length_erase_of_mem hc_mem; dsimp only [S]; rw [hlen2] at this; omega
  refine ⟨S, by omega, ?_⟩
  intro y hy
  have hy_out : ∀ k : Fin 9, k ≠ a -> k ≠ b -> k ≠ c -> y k = false := by
    intro k hka hkb hkc
    have hk_mem : k ∈ S := by
      dsimp only [S]
      exact (List.mem_erase_of_ne hkc).mpr
        ((List.mem_erase_of_ne hkb).mpr ((List.mem_erase_of_ne hka).mpr (List.mem_finRange k)))
    exact hy k hk_mem
  rw [hf0]
  cases hya : y a <;> cases hyb : y b <;> cases hyc : y c
  · have heq : y = fun _ => false := by
      funext k
      by_cases hka : k = a
      · rw [hka]; exact hya
      · by_cases hkb : k = b
        · rw [hkb]; exact hyb
        · by_cases hkc : k = c
          · rw [hkc]; exact hyc
          · exact hy_out k hka hkb hkc
    rw [heq]; exact hf0
  · have heq : y = unitVec 9 c := by
      funext k
      by_cases hkc : k = c
      · rw [hkc]; simp [unitVec, hyc]
      · by_cases hka : k = a
        · rw [hka]; simp [unitVec, hac, hya]
        · by_cases hkb : k = b
          · rw [hkb]; simp [unitVec, hbc, hyb]
          · simp [unitVec, hkc, hy_out k hka hkb hkc]
    rw [heq]; exact hc
  · have heq : y = unitVec 9 b := by
      funext k
      by_cases hkb : k = b
      · rw [hkb]; simp [unitVec, hyb]
      · by_cases hka : k = a
        · rw [hka]; simp [unitVec, hab, hya]
        · by_cases hkc : k = c
          · rw [hkc]; simp [unitVec, Ne.symm hbc, hyc]
          · simp [unitVec, hkb, hy_out k hka hkb hkc]
    rw [heq]; exact hb
  · have heq : y = pairVec 9 b c := by
      funext k
      by_cases hkb : k = b
      · rw [hkb]; simp [pairVec, hyb]
      · by_cases hkc : k = c
        · rw [hkc]; simp [pairVec, hyc]
        · by_cases hka : k = a
          · rw [hka]; simp [pairVec, hab, hac, hya]
          · simp [pairVec, hkb, hkc, hy_out k hka hkb hkc]
    rw [heq]; exact hbc_f
  · have heq : y = unitVec 9 a := by
      funext k
      by_cases hka : k = a
      · rw [hka]; simp [unitVec, hya]
      · by_cases hkb : k = b
        · rw [hkb]; simp [unitVec, Ne.symm hab, hyb]
        · by_cases hkc : k = c
          · rw [hkc]; simp [unitVec, Ne.symm hac, hyc]
          · simp [unitVec, hka, hy_out k hka hkb hkc]
    rw [heq]; exact ha
  · have heq : y = pairVec 9 a c := by
      funext k
      by_cases hka : k = a
      · rw [hka]; simp [pairVec, hya]
      · by_cases hkc : k = c
        · rw [hkc]; simp [pairVec, hyc]
        · by_cases hkb : k = b
          · rw [hkb]; simp [pairVec, Ne.symm hab, hbc, hyb]
          · simp [pairVec, hka, hkc, hy_out k hka hkb hkc]
    rw [heq]; exact hac_f
  · have heq : y = pairVec 9 a b := by
      funext k
      by_cases hka : k = a
      · rw [hka]; simp [pairVec, hya]
      · by_cases hkb : k = b
        · rw [hkb]; simp [pairVec, hyb]
        · by_cases hkc : k = c
          · rw [hkc]; simp [pairVec, Ne.symm hac, Ne.symm hbc, hyc]
          · simp [pairVec, hka, hkb, hy_out k hka hkb hkc]
    rw [heq]; exact hab_f
  · have heq : y = tripleVec 9 a b c := by
      funext k
      by_cases hka : k = a
      · rw [hka]; simp [tripleVec, hya]
      · by_cases hkb : k = b
        · rw [hkb]; simp [tripleVec, hyb]
        · by_cases hkc : k = c
          · rw [hkc]; simp [tripleVec, hyc]
          · simp [tripleVec, hka, hkb, hkc, hy_out k hka hkb hkc]
    rw [heq]; exact habc_f


/-! ## Section 2: Zero-Search Proof of `deg3_u6_k3_impossible` (|U| >= 6 Case) -/

/-- Exhaustive case split helper for `Fin 6`. -/
theorem fin6_cases {P : Fin 6 -> Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) :
    ∀ k : Fin 6, P k := fun k =>
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5

/-- Exhaustive case split helper for `Fin 5`. -/
theorem fin5_cases {P : Fin 5 -> Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) :
    ∀ k : Fin 5, P k := fun k =>
  match k with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

/-- Exact 4-variable restriction of a 6-variable Boolean function along 4 distinct coordinates. -/
theorem deg3_alt_sum_4_sub6 {g : (Fin 6 -> Bool) -> Bool} (hg : BoolHasDegLe 3 g)
    (c0 c1 c2 c3 : Fin 6) :
    let r := fun x => boolToInt (g x)
    let sub : (Fin 4 -> Bool) -> Fin 6 -> Bool := fun y k =>
      if k = c0 then y ⟨0, by omega⟩
      else if k = c1 then y ⟨1, by omega⟩
      else if k = c2 then y ⟨2, by omega⟩
      else if k = c3 then y ⟨3, by omega⟩
      else false
    r (sub (vec4 false false false false))
    - (r (sub (vec4 false false false true)) + r (sub (vec4 false false true false)) +
       r (sub (vec4 false true false false)) + r (sub (vec4 true false false false)))
    + (r (sub (vec4 false false true true)) + r (sub (vec4 false true false true)) +
       r (sub (vec4 false true true false)) + r (sub (vec4 true false false true)) +
       r (sub (vec4 true false true false)) + r (sub (vec4 true true false false)))
    - (r (sub (vec4 false true true true)) + r (sub (vec4 true false true true)) +
       r (sub (vec4 true true false true)) + r (sub (vec4 true true true false)))
    + r (sub (vec4 true true true true)) = 0 := by
  let phi : Fin 6 -> SubstVal 4 := fun k =>
    if k = c0 then SubstVal.var ⟨0, by omega⟩
    else if k = c1 then SubstVal.var ⟨1, by omega⟩
    else if k = c2 then SubstVal.var ⟨2, by omega⟩
    else if k = c3 then SubstVal.var ⟨3, by omega⟩
    else SubstVal.constFalse
  have hdeg : HasDegLe 3 (fun y : Fin 4 -> Bool => boolToInt (g (fun k => evalSubstVal (phi k) y))) :=
    hasDegLe_subst phi hg
  have hid := deg3_alt_sum_4 hdeg
  rw [sumLevel4_alt_expand] at hid
  have hphi : ∀ y : Fin 4 -> Bool, (fun k => evalSubstVal (phi k) y) =
      (fun k =>
        if k = c0 then y ⟨0, by omega⟩
        else if k = c1 then y ⟨1, by omega⟩
        else if k = c2 then y ⟨2, by omega⟩
        else if k = c3 then y ⟨3, by omega⟩
        else false) := by
    intro y; funext k
    dsimp only [phi]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  simpa [hphi] using hid

/-- Second discrete derivative identity on a 6-variable degree <= 3 Boolean function
    along any permutation `p` with inverse `q` of `Fin 6`. -/
theorem deg3_u6_edge_id {g : (Fin 6 -> Bool) -> Bool} (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 6, g (unitVec 6 i) = false)
    (p q : Fin 6 -> Fin 6) (hpq : ∀ k, p (q k) = k) (hqp : ∀ k, q (p k) = k) :
    let r := fun x => boolToInt (g x)
    let u := p ⟨5, by omega⟩
    let v := p ⟨4, by omega⟩
    let w0 := p ⟨0, by omega⟩
    let w1 := p ⟨1, by omega⟩
    let w2 := p ⟨2, by omega⟩
    let w3 := p ⟨3, by omega⟩
    r (tripleVec 6 u v w0) + r (tripleVec 6 u v w1) +
      r (tripleVec 6 u v w2) + r (tripleVec 6 u v w3) =
    3 * r (pairVec 6 u v)
    + (r (pairVec 6 u w0) + r (pairVec 6 u w1) + r (pairVec 6 u w2) + r (pairVec 6 u w3))
    + (r (pairVec 6 v w0) + r (pairVec 6 v w1) + r (pairVec 6 v w2) + r (pairVec 6 v w3))
    + r (fun _ => true)
    - r (fun k => decide (k ≠ u)) - r (fun k => decide (k ≠ v))
    + r (fun k => decide (k ≠ u) && decide (k ≠ v)) := by
  let f6 : (Fin 6 -> Bool) -> Int := fun y => boolToInt (g (fun k => y (q k)))
  have hf6_deg : HasDegLe 3 f6 := hasDegLe_subst (fun k => SubstVal.var (q k)) hg
  have hf5_deg : HasDegLe 2 (fun y : Fin 5 -> Bool => f6 (snocVec y true) - f6 (snocVec y false)) :=
    hasDegLe_diff_last hf6_deg
  have hf4_deg : HasDegLe 1 (fun x : Fin 4 -> Bool =>
      (f6 (snocVec (snocVec x true) true) - f6 (snocVec (snocVec x true) false)) -
      (f6 (snocVec (snocVec x false) true) - f6 (snocVec (snocVec x false) false))) :=
    hasDegLe_diff_last hf5_deg
  have hid := deg1_level_id_4 hf4_deg
  rw [sumLevel4_deg1_expand] at hid
  have hq_eq : ∀ (k j : Fin 6), (q k = j) ↔ (k = p j) := fun k j =>
    ⟨fun h => by rw [← hpq k, h], fun h => by rw [h, hqp]⟩
  have hq_dec : ∀ (k j : Fin 6), decide (k = p j) = decide (q k = j) := fun k j => by
    by_cases h : q k = j
    · have hk : k = p j := (hq_eq k j).mp h; simp [hk, hqp]
    · have hk : k ≠ p j := fun h' => h ((hq_eq k j).mpr h'); simp [h, hk]
  have hq_ne_dec : ∀ (k j : Fin 6), decide (k ≠ p j) = decide (q k ≠ j) := fun k j => by
    by_cases h : q k = j
    · have hk : k = p j := (hq_eq k j).mp h; simp [hk, hqp]
    · have hk : k ≠ p j := fun h' => h ((hq_eq k j).mpr h'); simp [h, hk]
  have heval_00 : (fun k => snocVec (snocVec (vec4 false false false false) false) false (q k)) =
      (fun _ => false) := by
    funext k; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have heval_10 : (fun k => snocVec (snocVec (vec4 false false false false) false) true (q k)) =
      unitVec 6 (p ⟨5, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j
    match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have heval_01 : (fun k => snocVec (snocVec (vec4 false false false false) true) false (q k)) =
      unitVec 6 (p ⟨4, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j
    match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have heval_11 : (fun k => snocVec (snocVec (vec4 false false false false) true) true (q k)) =
      pairVec 6 (p ⟨5, by omega⟩) (p ⟨4, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j
    match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h0_11 : (fun k => snocVec (snocVec (vec4 true false false false) true) true (q k)) =
      tripleVec 6 (p ⟨5, by omega⟩) (p ⟨4, by omega⟩) (p ⟨0, by omega⟩) := by
    funext k; simp only [tripleVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h0_01 : (fun k => snocVec (snocVec (vec4 true false false false) false) true (q k)) =
      pairVec 6 (p ⟨5, by omega⟩) (p ⟨0, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h0_10 : (fun k => snocVec (snocVec (vec4 true false false false) true) false (q k)) =
      pairVec 6 (p ⟨4, by omega⟩) (p ⟨0, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h0_00 : (fun k => snocVec (snocVec (vec4 true false false false) false) false (q k)) =
      unitVec 6 (p ⟨0, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h1_11 : (fun k => snocVec (snocVec (vec4 false true false false) true) true (q k)) =
      tripleVec 6 (p ⟨5, by omega⟩) (p ⟨4, by omega⟩) (p ⟨1, by omega⟩) := by
    funext k; simp only [tripleVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h1_01 : (fun k => snocVec (snocVec (vec4 false true false false) false) true (q k)) =
      pairVec 6 (p ⟨5, by omega⟩) (p ⟨1, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h1_10 : (fun k => snocVec (snocVec (vec4 false true false false) true) false (q k)) =
      pairVec 6 (p ⟨4, by omega⟩) (p ⟨1, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h1_00 : (fun k => snocVec (snocVec (vec4 false true false false) false) false (q k)) =
      unitVec 6 (p ⟨1, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h2_11 : (fun k => snocVec (snocVec (vec4 false false true false) true) true (q k)) =
      tripleVec 6 (p ⟨5, by omega⟩) (p ⟨4, by omega⟩) (p ⟨2, by omega⟩) := by
    funext k; simp only [tripleVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h2_01 : (fun k => snocVec (snocVec (vec4 false false true false) false) true (q k)) =
      pairVec 6 (p ⟨5, by omega⟩) (p ⟨2, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h2_10 : (fun k => snocVec (snocVec (vec4 false false true false) true) false (q k)) =
      pairVec 6 (p ⟨4, by omega⟩) (p ⟨2, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h2_00 : (fun k => snocVec (snocVec (vec4 false false true false) false) false (q k)) =
      unitVec 6 (p ⟨2, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h3_11 : (fun k => snocVec (snocVec (vec4 false false false true) true) true (q k)) =
      tripleVec 6 (p ⟨5, by omega⟩) (p ⟨4, by omega⟩) (p ⟨3, by omega⟩) := by
    funext k; simp only [tripleVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h3_01 : (fun k => snocVec (snocVec (vec4 false false false true) false) true (q k)) =
      pairVec 6 (p ⟨5, by omega⟩) (p ⟨3, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h3_10 : (fun k => snocVec (snocVec (vec4 false false false true) true) false (q k)) =
      pairVec 6 (p ⟨4, by omega⟩) (p ⟨3, by omega⟩) := by
    funext k; simp only [pairVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have h3_00 : (fun k => snocVec (snocVec (vec4 false false false true) false) false (q k)) =
      unitVec 6 (p ⟨3, by omega⟩) := by
    funext k; simp only [unitVec, hq_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have ha_11 : (fun k => snocVec (snocVec (vec4 true true true true) true) true (q k)) =
      (fun _ => true) := by
    funext k; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have ha_01 : (fun k => snocVec (snocVec (vec4 true true true true) false) true (q k)) =
      (fun k => decide (k ≠ p ⟨4, by omega⟩)) := by
    funext k; simp only [hq_ne_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have ha_10 : (fun k => snocVec (snocVec (vec4 true true true true) true) false (q k)) =
      (fun k => decide (k ≠ p ⟨5, by omega⟩)) := by
    funext k; simp only [hq_ne_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  have ha_00 : (fun k => snocVec (snocVec (vec4 true true true true) false) false (q k)) =
      (fun k => decide (k ≠ p ⟨5, by omega⟩) && decide (k ≠ p ⟨4, by omega⟩)) := by
    funext k; simp only [hq_ne_dec]; generalize q k = j; match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  dsimp only [f6] at hid
  rw [heval_00, heval_10, heval_01, heval_11,
      h0_11, h0_01, h0_10, h0_00,
      h1_11, h1_01, h1_10, h1_00,
      h2_11, h2_01, h2_10, h2_00,
      h3_11, h3_01, h3_10, h3_00,
      ha_11, ha_01, ha_10, ha_00] at hid
  simp only [hg0, hg1] at hid
  have hbf : boolToInt false = 0 := rfl
  simp only [hbf] at hid
  dsimp only
  omega

/-- Concrete `sumLevel 6 2` expansion into the 15 pairs. -/
theorem sumLevel6_2_expand (g : (Fin 6 -> Bool) -> Bool) :
    let r := fun x => boolToInt (g x)
    let e := fun i j => r (pairVec 6 i j)
    sumLevel 6 2 r =
      e 0 1 + e 0 2 + e 0 3 + e 0 4 + e 0 5 +
      e 1 2 + e 1 3 + e 1 4 + e 1 5 +
      e 2 3 + e 2 4 + e 2 5 +
      e 3 4 + e 3 5 + e 4 5 := by
  have heq : ∀ (i j : Fin 6) (b0 b1 b2 b3 b4 b5 : Bool),
      (∀ k : Fin 6, vec6 b0 b1 b2 b3 b4 b5 k = pairVec 6 i j k) ->
      boolToInt (g (vec6 b0 b1 b2 b3 b4 b5)) = boolToInt (g (pairVec 6 i j)) := by
    intro i j b0 b1 b2 b3 b4 b5 h; congr 2; funext k; exact h k
  simp only [sumLevel]
  have h01 := heq 0 1 true true false false false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h02 := heq 0 2 true false true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h03 := heq 0 3 true false false true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h04 := heq 0 4 true false false false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h05 := heq 0 5 true false false false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h12 := heq 1 2 false true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h13 := heq 1 3 false true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h14 := heq 1 4 false true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h15 := heq 1 5 false true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h23 := heq 2 3 false false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h24 := heq 2 4 false false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h25 := heq 2 5 false false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h34 := heq 3 4 false false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h35 := heq 3 5 false false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h45 := heq 4 5 false false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  dsimp only [vec6] at h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 ⊢
  omega

/-- Concrete `sumLevel 6 3` expansion into the 20 triples. -/
theorem sumLevel6_3_expand (g : (Fin 6 -> Bool) -> Bool) :
    let r := fun x => boolToInt (g x)
    let t := fun i j k => r (tripleVec 6 i j k)
    sumLevel 6 3 r =
      t 0 1 2 + t 0 1 3 + t 0 1 4 + t 0 1 5 +
      t 0 2 3 + t 0 2 4 + t 0 2 5 +
      t 0 3 4 + t 0 3 5 + t 0 4 5 +
      t 1 2 3 + t 1 2 4 + t 1 2 5 +
      t 1 3 4 + t 1 3 5 + t 1 4 5 +
      t 2 3 4 + t 2 3 5 + t 2 4 5 + t 3 4 5 := by
  have heq : ∀ (i j k : Fin 6) (b0 b1 b2 b3 b4 b5 : Bool),
      (∀ m : Fin 6, vec6 b0 b1 b2 b3 b4 b5 m = tripleVec 6 i j k m) ->
      boolToInt (g (vec6 b0 b1 b2 b3 b4 b5)) = boolToInt (g (tripleVec 6 i j k)) := by
    intro i j k b0 b1 b2 b3 b4 b5 h; congr 2; funext m; exact h m
  simp only [sumLevel]
  have h012 := heq 0 1 2 true true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h013 := heq 0 1 3 true true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h014 := heq 0 1 4 true true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h015 := heq 0 1 5 true true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h023 := heq 0 2 3 true false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h024 := heq 0 2 4 true false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h025 := heq 0 2 5 true false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h034 := heq 0 3 4 true false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h035 := heq 0 3 5 true false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h045 := heq 0 4 5 true false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h123 := heq 1 2 3 false true true true false false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h124 := heq 1 2 4 false true true false true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h125 := heq 1 2 5 false true true false false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h134 := heq 1 3 4 false true false true true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h135 := heq 1 3 5 false true false true false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h145 := heq 1 4 5 false true false false true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h234 := heq 2 3 4 false false true true true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h235 := heq 2 3 5 false false true true false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h245 := heq 2 4 5 false false true false true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h345 := heq 3 4 5 false false false true true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  dsimp only [vec6] at h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245 h345 ⊢
  omega

/-- Concrete `sumLevel 6 5` expansion into the 6 weight-5 vectors. -/
theorem sumLevel6_5_expand (g : (Fin 6 -> Bool) -> Bool) :
    let r := fun x => boolToInt (g x)
    let b := fun i : Fin 6 => r (fun k => decide (k ≠ i))
    sumLevel 6 5 r = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := by
  have heq : ∀ (i : Fin 6) (b0 b1 b2 b3 b4 b5 : Bool),
      (∀ m : Fin 6, vec6 b0 b1 b2 b3 b4 b5 m = decide (m ≠ i)) ->
      boolToInt (g (vec6 b0 b1 b2 b3 b4 b5)) = boolToInt (g (fun m => decide (m ≠ i))) := by
    intro i b0 b1 b2 b3 b4 b5 h; congr 2; funext m; exact h m
  simp only [sumLevel]
  have h0 := heq 0 false true true true true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h1 := heq 1 true false true true true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h2 := heq 2 true true false true true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h3 := heq 3 true true true false true true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h4 := heq 4 true true true true false true (fin6_cases rfl rfl rfl rfl rfl rfl)
  have h5 := heq 5 true true true true true false (fin6_cases rfl rfl rfl rfl rfl rfl)
  dsimp only [vec6] at h0 h1 h2 h3 h4 h5 ⊢
  omega

/-- Concrete `sumLevel 6 6` expansion. -/
theorem sumLevel6_6_expand (g : (Fin 6 -> Bool) -> Bool) :
    sumLevel 6 6 (fun x => boolToInt (g x)) = boolToInt (g (fun _ => true)) := by
  have h : vec6 true true true true true true = (fun _ : Fin 6 => true) := by
    funext m; match m with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
  simp only [sumLevel]
  dsimp only [vec6] at h
  rw [h]; omega

/-- Helper: `pairVec` is symmetric. -/
theorem pairVec_comm (N : Nat) (a b : Fin N) : pairVec N a b = pairVec N b a := by
  funext k; simp only [pairVec, Bool.or_comm]

/-- Helper: `tripleVec` swaps first two arguments. -/
theorem tripleVec_swap12 (N : Nat) (a b c : Fin N) : tripleVec N a b c = tripleVec N b a c := by
  funext k; simp only [tripleVec, Bool.or_comm (decide (k = a))]

/-- Helper: `tripleVec` swaps last two arguments. -/
theorem tripleVec_swap23 (N : Nat) (a b c : Fin N) : tripleVec N a b c = tripleVec N a c b := by
  funext k; simp only [tripleVec, Bool.or_assoc, Bool.or_comm (decide (k = b))]

/-- Helper: `tripleVec` rotates `(a, b, c)` to `(c, a, b)`. -/
theorem tripleVec_rot (N : Nat) (a b c : Fin N) : tripleVec N a b c = tripleVec N c a b := by
  rw [tripleVec_swap23, tripleVec_swap12]

/-- Algebraic inequality `d * (d - b) >= 2*d - 1 - b` for all `d : Int` and `b ∈ {0, 1}`. -/
theorem int_deg_quad_bound (d b : Int) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    d * (d - b) ≥ 2 * d - 1 - b := by
  have h1 : b = 0 ∨ b = 1 := by omega
  rcases h1 with rfl | rfl
  · have hsq : 0 ≤ (d - 1) * (d - 1) := by
      by_cases hd : 0 ≤ d - 1
      · exact Int.mul_nonneg hd hd
      · have hneg : 0 ≤ -(d - 1) := by omega
        have := Int.mul_nonneg hneg hneg
        have heq : -(d - 1) * -(d - 1) = (d - 1) * (d - 1) := by
          rw [Int.neg_mul_neg]
        omega
    have hexp : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hsub : d * (d - 0) = d * d := by rw [Int.sub_zero]
    omega
  · have hprod : 0 ≤ (d - 1) * (d - 2) := by
      by_cases hd : 2 ≤ d
      · exact Int.mul_nonneg (by omega) (by omega)
      · have h1' : 0 ≤ 1 - d := by omega
        have h2' : 0 ≤ 2 - d := by omega
        have hmul := Int.mul_nonneg h1' h2'
        have heq : (1 - d) * (2 - d) = (d - 1) * (d - 2) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have : d * 2 = 2 * d := Int.mul_comm d 2
          omega
        omega
    have hexp : (d - 1) * (d - 2) = d * d - 3 * d + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : d * 2 = 2 * d := Int.mul_comm d 2
      omega
    have hsub : d * (d - 1) = d * d - d := by rw [Int.mul_sub, Int.mul_one]
    omega

/-- Pointwise triple inequality: if `eT + tT >= 1` and `tT ∈ {0, 1}`, then `eT * tT <= tT + eT - 1`. -/
theorem triple_prod_le (eT tT : Int) (ht0 : 0 ≤ tT) (ht1 : tT ≤ 1) (hge : eT + tT ≥ 1) :
    eT * tT ≤ tT + eT - 1 := by
  have ht : tT = 0 ∨ tT = 1 := by omega
  rcases ht with rfl | rfl
  · rw [Int.mul_zero]; omega
  · rw [Int.mul_one]; omega

/-- Subcase `S2 = 5, S6 = 0` with `b 0 = 0` is impossible. -/
theorem deg3_u6_s2_5_v0_zero {g : (Fin 6 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 6, g (unitVec 6 i) = false)
    (hno : ∀ a b c : Fin 6, a ≠ b -> a ≠ c -> b ≠ c ->
      g (pairVec 6 a b) = true ∨ g (pairVec 6 a c) = true ∨
      g (pairVec 6 b c) = true ∨ g (tripleVec 6 a b c) = true)
    (hS2 : sumLevel 6 2 (fun x => boolToInt (g x)) = 5)
    (hS3 : sumLevel 6 3 (fun x => boolToInt (g x)) = 15)
    (hS4 : ∀ x : Fin 6 -> Bool, weight 6 x = 4 -> g x = true)
    (hb0 : g (fun k => decide (k ≠ 0)) = false)
    (hd : ∀ v : Fin 6,
      (sumList (List.finRange 6) (fun w => if w = v then 0 else boolToInt (g (pairVec 6 v w)))) =
        2 * boolToInt (g (fun k => decide (k ≠ v)))) :
    False := by
  let r := fun x => boolToInt (g x)
  let e := fun i j => r (pairVec 6 i j)
  let t := fun i j k => r (tripleVec 6 i j k)
  have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
  have hdeg_at : ∀ v : Fin 6,
      (if (0 : Fin 6) = v then 0 else e v 0) +
      (if (1 : Fin 6) = v then 0 else e v 1) +
      (if (2 : Fin 6) = v then 0 else e v 2) +
      (if (3 : Fin 6) = v then 0 else e v 3) +
      (if (4 : Fin 6) = v then 0 else e v 4) +
      (if (5 : Fin 6) = v then 0 else e v 5) =
      2 * r (fun k => decide (k ≠ v)) := by
    intro v
    have hv := hd v
    have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
    rw [hfr] at hv
    simp only [sumList] at hv
    dsimp only [r, e]
    omega
  have he_sym : ∀ i j : Fin 6, e i j = e j i := fun i j => by dsimp only [e]; rw [pairVec_comm]
  have h0 := hdeg_at 0
  have h0_eq : e 0 1 + e 0 2 + e 0 3 + e 0 4 + e 0 5 = 0 := by
    have h10 : (1 : Fin 6) ≠ 0 := by decide
    have h20 : (2 : Fin 6) ≠ 0 := by decide
    have h30 : (3 : Fin 6) ≠ 0 := by decide
    have h40 : (4 : Fin 6) ≠ 0 := by decide
    have h50 : (5 : Fin 6) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, h30, h40, h50] at h0
    dsimp only [r] at h0; rw [hb0] at h0; change _ = 2 * 0 at h0; omega
  have he01_b := hbi (g (pairVec 6 0 1))
  have he02_b := hbi (g (pairVec 6 0 2))
  have he03_b := hbi (g (pairVec 6 0 3))
  have he04_b := hbi (g (pairVec 6 0 4))
  have he05_b := hbi (g (pairVec 6 0 5))
  have he01 : e 0 1 = 0 := by dsimp only [e, r] at h0_eq ⊢; omega
  have he02 : e 0 2 = 0 := by dsimp only [e, r] at h0_eq ⊢; omega
  have he03 : e 0 3 = 0 := by dsimp only [e, r] at h0_eq ⊢; omega
  have he04 : e 0 4 = 0 := by dsimp only [e, r] at h0_eq ⊢; omega
  have he05 : e 0 5 = 0 := by dsimp only [e, r] at h0_eq ⊢; omega
  -- Restrict to {1,2,3,4,5} and apply deg3_level_id_5a: S3({1..5}) = 10
  let phi5 : Fin 6 -> SubstVal 5 := fun k =>
    match k with
    | ⟨0, _⟩ => SubstVal.constFalse
    | ⟨1, _⟩ => SubstVal.var ⟨0, by omega⟩
    | ⟨2, _⟩ => SubstVal.var ⟨1, by omega⟩
    | ⟨3, _⟩ => SubstVal.var ⟨2, by omega⟩
    | ⟨4, _⟩ => SubstVal.var ⟨3, by omega⟩
    | ⟨5, _⟩ => SubstVal.var ⟨4, by omega⟩
  have hg5 : HasDegLe 3 (fun y : Fin 5 -> Bool => r (fun k => evalSubstVal (phi5 k) y)) :=
    hasDegLe_subst phi5 hg
  have hid5a := deg3_level_id_5a hg5
  have h5_0 : sumLevel 5 0 (fun y => r (fun k => evalSubstVal (phi5 k) y)) = 0 := by
    rw [sumLevel_zero_eq_eval]
    have : (fun k => evalSubstVal (phi5 k) (fun _ => false)) = (fun _ => false) := by
      funext k; match k with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
    rw [this]; simp [r, hg0, boolToInt]
  have h5_1 : sumLevel 5 1 (fun y => r (fun k => evalSubstVal (phi5 k) y)) = 0 := by
    have := sumLevel_one_eq_of_eq 5 (fun y => r (fun k => evalSubstVal (phi5 k) y)) 0 (by
      intro j
      have : (fun k => evalSubstVal (phi5 k) (unitVec 5 j)) = unitVec 6 ⟨j.val + 1, by omega⟩ := by
        funext k
        revert j k
        exact fin5_cases (fin6_cases rfl rfl rfl rfl rfl rfl)
          (fin6_cases rfl rfl rfl rfl rfl rfl)
          (fin6_cases rfl rfl rfl rfl rfl rfl)
          (fin6_cases rfl rfl rfl rfl rfl rfl)
          (fin6_cases rfl rfl rfl rfl rfl rfl)
      rw [this]; simp [r, hg1, boolToInt])
    omega
  have h5_5 : sumLevel 5 5 (fun y => r (fun k => evalSubstVal (phi5 k) y)) = 0 := by
    rw [sumLevel5_5_expand]
    have : (fun k => evalSubstVal (phi5 k) (vec5 true true true true true)) = (fun k => decide (k ≠ 0)) := by
      funext k; match k with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
    rw [this]; dsimp only [r]; rw [hb0]; rfl
  have h5_2 : sumLevel 5 2 (fun y => r (fun k => evalSubstVal (phi5 k) y)) = 5 := by
    rw [sumLevel5_2_expand]
    have hS2' := sumLevel6_2_expand g; dsimp only at hS2'; rw [hS2] at hS2'
    have hmap : ∀ (i j : Fin 6) (b0 b1 b2 b3 b4 : Bool),
        (∀ k : Fin 6, evalSubstVal (phi5 k) (vec5 b0 b1 b2 b3 b4) = pairVec 6 i j k) ->
        r (fun k => evalSubstVal (phi5 k) (vec5 b0 b1 b2 b3 b4)) = e i j := by
      intro i j b0 b1 b2 b3 b4 h; dsimp only [e, r]; congr 2; funext k; exact h k
    rw [hmap 4 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 3 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 3 4 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 2 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 2 4 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 2 3 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 1 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 1 4 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 1 3 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
        hmap 1 2 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
    dsimp only [e, r] at he01 he02 he03 he04 he05 hS2' ⊢
    omega
  have h5_3_eq : sumLevel 5 3 (fun y => r (fun k => evalSubstVal (phi5 k) y)) = 10 := by omega
  have hall5 := eq_one_of_sumLevel_eq_binom 5 3 (fun y => r (fun k => evalSubstVal (phi5 k) y))
    (fun x _ => (hbi _).2) h5_3_eq
  have ht_sub : ∀ (a b c : Fin 6) (b0 b1 b2 b3 b4 : Bool),
      weight 5 (vec5 b0 b1 b2 b3 b4) = 3 ->
      (∀ k : Fin 6, evalSubstVal (phi5 k) (vec5 b0 b1 b2 b3 b4) = tripleVec 6 a b c k) ->
      t a b c = 1 := by
    intro a b c b0 b1 b2 b3 b4 hw hsub
    have hval := hall5 (vec5 b0 b1 b2 b3 b4) hw
    have : (fun k => evalSubstVal (phi5 k) (vec5 b0 b1 b2 b3 b4)) = tripleVec 6 a b c := by
      funext k; exact hsub k
    rw [this] at hval; exact hval
  have ht123 := ht_sub 1 2 3 true true true false false rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht124 := ht_sub 1 2 4 true true false true false rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht125 := ht_sub 1 2 5 true true false false true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht134 := ht_sub 1 3 4 true false true true false rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht135 := ht_sub 1 3 5 true false true false true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht145 := ht_sub 1 4 5 true false false true true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht234 := ht_sub 2 3 4 false true true true false rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht235 := ht_sub 2 3 5 false true true false true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht245 := ht_sub 2 4 5 false true false true true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  have ht345 := ht_sub 3 4 5 false false true true true rfl (fin6_cases rfl rfl rfl rfl rfl rfl)
  -- For every 1 <= a < b <= 5, e a b + t 0 a b >= 1
  have hge0 : ∀ a b : Fin 6, e 0 a = 0 -> e 0 b = 0 -> a ≠ 0 -> b ≠ 0 -> a ≠ b -> e a b + t 0 a b ≥ 1 := by
    intro a b h0a h0b ha0 hb0' hab
    have hn := hno 0 a b (Ne.symm ha0) (Ne.symm hb0') hab
    have hfa : g (pairVec 6 0 a) = false := by
      cases h : g (pairVec 6 0 a) <;> simp [e, r, h, boolToInt] at h0a ⊢
    have hfb : g (pairVec 6 0 b) = false := by
      cases h : g (pairVec 6 0 b) <;> simp [e, r, h, boolToInt] at h0b ⊢
    rcases hn with h1 | h2 | h3 | h4
    · rw [hfa] at h1; exact absurd h1 (by decide)
    · rw [hfb] at h2; exact absurd h2 (by decide)
    · dsimp only [e, t, r]; rw [h3]; have := (hbi (g (tripleVec 6 0 a b))).1; simp [boolToInt]; omega
    · dsimp only [e, t, r]; rw [h4]; have := (hbi (g (pairVec 6 a b))).1; simp [boolToInt]; omega
  have hS2' := sumLevel6_2_expand g; dsimp only at hS2'; rw [hS2] at hS2'
  have hS3' := sumLevel6_3_expand g; dsimp only at hS3'; rw [hS3] at hS3'
  have h12 := hge0 1 2 he01 he02 (by decide) (by decide) (by decide)
  have h13 := hge0 1 3 he01 he03 (by decide) (by decide) (by decide)
  have h14 := hge0 1 4 he01 he04 (by decide) (by decide) (by decide)
  have h15 := hge0 1 5 he01 he05 (by decide) (by decide) (by decide)
  have h23 := hge0 2 3 he02 he03 (by decide) (by decide) (by decide)
  have h24 := hge0 2 4 he02 he04 (by decide) (by decide) (by decide)
  have h25 := hge0 2 5 he02 he05 (by decide) (by decide) (by decide)
  have h34 := hge0 3 4 he03 he04 (by decide) (by decide) (by decide)
  have h35 := hge0 3 5 he03 he05 (by decide) (by decide) (by decide)
  have h45 := hge0 4 5 he04 he05 (by decide) (by decide) (by decide)
  have hsum10 : (e 1 2 + t 0 1 2) + (e 1 3 + t 0 1 3) + (e 1 4 + t 0 1 4) + (e 1 5 + t 0 1 5) +
                (e 2 3 + t 0 2 3) + (e 2 4 + t 0 2 4) + (e 2 5 + t 0 2 5) +
                (e 3 4 + t 0 3 4) + (e 3 5 + t 0 3 5) + (e 4 5 + t 0 4 5) = 10 := by
    dsimp only [e, t, r] at hS2' hS3' he01 he02 he03 he04 he05 ht123 ht124 ht125 ht134 ht135 ht145 ht234 ht235 ht245 ht345 ⊢
    omega
  -- Helper: deg3_alt_sum_4_sub6 on {0, 1, a, c} when e 1 a = 1, e 1 c = 1, e a c = 0
  have hcontra : ∀ (a c : Fin 6), a ≠ 0 -> c ≠ 0 -> a ≠ 1 -> c ≠ 1 -> a ≠ c ->
      e 0 a = 0 -> e 0 c = 0 -> e 1 a = 1 -> e 1 c = 1 -> e a c = 0 ->
      e 1 a + t 0 1 a = 1 -> e 1 c + t 0 1 c = 1 -> e a c + t 0 a c = 1 ->
      t 1 a c = 1 ->
      weight 6 (fun k => if k = 0 then true else if k = 1 then true else if k = a then true else if k = c then true else false) = 4 ->
      False := by
    intro a c ha0 hc0 ha1 hc1 hac h0a h0c he1a he1c heac hq1a hq1c hqac ht1ac hw4
    have halt := deg3_alt_sum_4_sub6 hg 0 1 a c
    let sub : (Fin 4 -> Bool) -> Fin 6 -> Bool := fun y k =>
      if k = 0 then y ⟨0, by omega⟩
      else if k = 1 then y ⟨1, by omega⟩
      else if k = a then y ⟨2, by omega⟩
      else if k = c then y ⟨3, by omega⟩
      else false
    have hsub_eval : ∀ (b0 b1 b2 b3 : Bool) (k : Fin 6),
        sub (vec4 b0 b1 b2 b3) k =
          if k = 0 then b0 else if k = 1 then b1 else if k = a then b2 else if k = c then b3 else false := by
      intro b0 b1 b2 b3 k; rfl
    have hvec_eq : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 6 -> Bool),
        target 0 = b0 -> target 1 = b1 -> target a = b2 -> target c = b3 ->
        (∀ k : Fin 6, k ≠ 0 -> k ≠ 1 -> k ≠ a -> k ≠ c -> target k = false) ->
        sub (vec4 b0 b1 b2 b3) = target := by
      intro b0 b1 b2 b3 target t0 t1 ta tc tother
      funext k; rw [hsub_eval]
      by_cases h0 : k = 0
      · subst h0; simp [t0]
      · by_cases h1 : k = 1
        · subst h1; simp [h0, t1]
        · by_cases ha : k = a
          · subst ha; simp [h0, h1, ta]
          · by_cases hc : k = c
            · subst hc; simp [h0, h1, ha, tc]
            · simp [h0, h1, ha, hc, tother k h0 h1 ha hc]
    have h0000 : sub (vec4 false false false false) = (fun _ => false) :=
      hvec_eq _ _ _ _ _ rfl rfl rfl rfl (fun _ _ _ _ _ => rfl)
    have h0001 : sub (vec4 false false false true) = unitVec 6 c :=
      hvec_eq _ _ _ _ _ (by simp [unitVec, Ne.symm hc0]) (by simp [unitVec, Ne.symm hc1])
        (by simp [unitVec, hac]) (by simp [unitVec]) (fun k _ _ _ hkc => by simp [unitVec, hkc])
    have h0010 : sub (vec4 false false true false) = unitVec 6 a :=
      hvec_eq _ _ _ _ _ (by simp [unitVec, Ne.symm ha0]) (by simp [unitVec, Ne.symm ha1])
        (by simp [unitVec]) (by simp [unitVec, Ne.symm hac]) (fun k _ _ hka _ => by simp [unitVec, hka])
    have h0100 : sub (vec4 false true false false) = unitVec 6 1 :=
      hvec_eq _ _ _ _ _ (by simp [unitVec]) (by simp [unitVec])
        (by simp [unitVec, ha1]) (by simp [unitVec, hc1]) (fun k _ hk1 _ _ => by simp [unitVec, hk1])
    have h1000 : sub (vec4 true false false false) = unitVec 6 0 :=
      hvec_eq _ _ _ _ _ (by simp [unitVec]) (by simp [unitVec])
        (by simp [unitVec, ha0]) (by simp [unitVec, hc0]) (fun k hk0 _ _ _ => by simp [unitVec, hk0])
    have h0011 : sub (vec4 false false true true) = pairVec 6 a c :=
      hvec_eq _ _ _ _ _ (by simp [pairVec, Ne.symm ha0, Ne.symm hc0]) (by simp [pairVec, Ne.symm ha1, Ne.symm hc1])
        (by simp [pairVec]) (by simp [pairVec]) (fun k _ _ hka hkc => by simp [pairVec, hka, hkc])
    have h0101 : sub (vec4 false true false true) = pairVec 6 1 c :=
      hvec_eq _ _ _ _ _ (by simp [pairVec, Ne.symm hc0]) (by simp [pairVec])
        (by simp [pairVec, ha1, hac]) (by simp [pairVec]) (fun k _ hk1 _ hkc => by simp [pairVec, hk1, hkc])
    have h0110 : sub (vec4 false true true false) = pairVec 6 1 a :=
      hvec_eq _ _ _ _ _ (by simp [pairVec, Ne.symm ha0]) (by simp [pairVec])
        (by simp [pairVec]) (by simp [pairVec, hc1, Ne.symm hac]) (fun k _ hk1 hka _ => by simp [pairVec, hk1, hka])
    have h1001 : sub (vec4 true false false true) = pairVec 6 0 c :=
      hvec_eq _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm hc1])
        (by simp [pairVec, ha0, hac]) (by simp [pairVec]) (fun k hk0 _ _ hkc => by simp [pairVec, hk0, hkc])
    have h1010 : sub (vec4 true false true false) = pairVec 6 0 a :=
      hvec_eq _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm ha1])
        (by simp [pairVec]) (by simp [pairVec, hc0, Ne.symm hac]) (fun k hk0 _ hka _ => by simp [pairVec, hk0, hka])
    have h1100 : sub (vec4 true true false false) = pairVec 6 0 1 :=
      hvec_eq _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec])
        (by simp [pairVec, ha0, ha1]) (by simp [pairVec, hc0, hc1]) (fun k hk0 hk1 _ _ => by simp [pairVec, hk0, hk1])
    have h0111 : sub (vec4 false true true true) = tripleVec 6 1 a c :=
      hvec_eq _ _ _ _ _ (by simp [tripleVec, Ne.symm ha0, Ne.symm hc0]) (by simp [tripleVec])
        (by simp [tripleVec]) (by simp [tripleVec]) (fun k _ hk1 hka hkc => by simp [tripleVec, hk1, hka, hkc])
    have h1011 : sub (vec4 true false true true) = tripleVec 6 0 a c :=
      hvec_eq _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec, Ne.symm ha1, Ne.symm hc1])
        (by simp [tripleVec]) (by simp [tripleVec]) (fun k hk0 _ hka hkc => by simp [tripleVec, hk0, hka, hkc])
    have h1101 : sub (vec4 true true false true) = tripleVec 6 0 1 c :=
      hvec_eq _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec])
        (by simp [tripleVec, ha0, ha1, hac]) (by simp [tripleVec]) (fun k hk0 hk1 _ hkc => by simp [tripleVec, hk0, hk1, hkc])
    have h1110 : sub (vec4 true true true false) = tripleVec 6 0 1 a :=
      hvec_eq _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec])
        (by simp [tripleVec]) (by simp [tripleVec, hc0, hc1, Ne.symm hac]) (fun k hk0 hk1 hka _ => by simp [tripleVec, hk0, hk1, hka])
    have h1111 : g (sub (vec4 true true true true)) = true := hS4 _ hw4
    dsimp only at halt
    change r (sub (vec4 false false false false))
      - (r (sub (vec4 false false false true)) + r (sub (vec4 false false true false)) +
         r (sub (vec4 false true false false)) + r (sub (vec4 true false false false)))
      + (r (sub (vec4 false false true true)) + r (sub (vec4 false true false true)) +
         r (sub (vec4 false true true false)) + r (sub (vec4 true false false true)) +
         r (sub (vec4 true false true false)) + r (sub (vec4 true true false false)))
      - (r (sub (vec4 false true true true)) + r (sub (vec4 true false true true)) +
         r (sub (vec4 true true false true)) + r (sub (vec4 true true true false)))
      + r (sub (vec4 true true true true)) = 0 at halt
    rw [h0000, h0001, h0010, h0100, h1000, h0011, h0101, h0110, h1001, h1010, h1100,
        h0111, h1011, h1101, h1110] at halt
    dsimp only [e, t, r] at h0a h0c he01 he1a he1c heac hq1a hq1c hqac ht1ac halt ⊢
    rw [hg0, hg1, hg1, hg1, hg1, h1111] at halt
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbt] at halt
    omega
  -- Degree equations for vertices 1..5
  have h1 : e 0 1 + e 1 2 + e 1 3 + e 1 4 + e 1 5 = 2 * r (fun k => decide (k ≠ 1)) := by
    have h := hdeg_at 1; rw [he_sym 1 0] at h
    have n0 : (0 : Fin 6) ≠ 1 := by decide
    have n2 : (2 : Fin 6) ≠ 1 := by decide
    have n3 : (3 : Fin 6) ≠ 1 := by decide
    have n4 : (4 : Fin 6) ≠ 1 := by decide
    have n5 : (5 : Fin 6) ≠ 1 := by decide
    simp only [↓reduceIte, n0, n2, n3, n4, n5] at h; omega
  have h2 : e 0 2 + e 1 2 + e 2 3 + e 2 4 + e 2 5 = 2 * r (fun k => decide (k ≠ 2)) := by
    have h := hdeg_at 2; rw [he_sym 2 0, he_sym 2 1] at h
    have n0 : (0 : Fin 6) ≠ 2 := by decide
    have n1 : (1 : Fin 6) ≠ 2 := by decide
    have n3 : (3 : Fin 6) ≠ 2 := by decide
    have n4 : (4 : Fin 6) ≠ 2 := by decide
    have n5 : (5 : Fin 6) ≠ 2 := by decide
    simp only [↓reduceIte, n0, n1, n3, n4, n5] at h; omega
  have h3 : e 0 3 + e 1 3 + e 2 3 + e 3 4 + e 3 5 = 2 * r (fun k => decide (k ≠ 3)) := by
    have h := hdeg_at 3; rw [he_sym 3 0, he_sym 3 1, he_sym 3 2] at h
    have n0 : (0 : Fin 6) ≠ 3 := by decide
    have n1 : (1 : Fin 6) ≠ 3 := by decide
    have n2 : (2 : Fin 6) ≠ 3 := by decide
    have n4 : (4 : Fin 6) ≠ 3 := by decide
    have n5 : (5 : Fin 6) ≠ 3 := by decide
    simp only [↓reduceIte, n0, n1, n2, n4, n5] at h; omega
  have h4 : e 0 4 + e 1 4 + e 2 4 + e 3 4 + e 4 5 = 2 * r (fun k => decide (k ≠ 4)) := by
    have h := hdeg_at 4; rw [he_sym 4 0, he_sym 4 1, he_sym 4 2, he_sym 4 3] at h
    have n0 : (0 : Fin 6) ≠ 4 := by decide
    have n1 : (1 : Fin 6) ≠ 4 := by decide
    have n2 : (2 : Fin 6) ≠ 4 := by decide
    have n3 : (3 : Fin 6) ≠ 4 := by decide
    have n5 : (5 : Fin 6) ≠ 4 := by decide
    simp only [↓reduceIte, n0, n1, n2, n3, n5] at h; omega
  have h5 : e 0 5 + e 1 5 + e 2 5 + e 3 5 + e 4 5 = 2 * r (fun k => decide (k ≠ 5)) := by
    have h := hdeg_at 5; rw [he_sym 5 0, he_sym 5 1, he_sym 5 2, he_sym 5 3, he_sym 5 4] at h
    have n0 : (0 : Fin 6) ≠ 5 := by decide
    have n1 : (1 : Fin 6) ≠ 5 := by decide
    have n2 : (2 : Fin 6) ≠ 5 := by decide
    have n3 : (3 : Fin 6) ≠ 5 := by decide
    have n4 : (4 : Fin 6) ≠ 5 := by decide
    simp only [↓reduceIte, n0, n1, n2, n3, n4] at h; omega
  have hbi1 := hbi (g (fun k => decide (k ≠ 1)))
  have hbi2 := hbi (g (fun k => decide (k ≠ 2)))
  have hbi3 := hbi (g (fun k => decide (k ≠ 3)))
  have hbi4 := hbi (g (fun k => decide (k ≠ 4)))
  have hbi5 := hbi (g (fun k => decide (k ≠ 5)))
  have hsum_deg :
      2 * r (fun k => decide (k ≠ 1)) + 2 * r (fun k => decide (k ≠ 2)) +
      2 * r (fun k => decide (k ≠ 3)) + 2 * r (fun k => decide (k ≠ 4)) +
      2 * r (fun k => decide (k ≠ 5)) = 10 := by
    dsimp only [e, r] at hS2' he01 he02 he03 he04 he05 h1 h2 h3 h4 h5 ⊢
    omega
  have hd1 : e 1 2 + e 1 3 + e 1 4 + e 1 5 = 2 := by
    dsimp only [e, r] at h1 he01 hbi1 hbi2 hbi3 hbi4 hbi5 hsum_deg ⊢; omega
  have hd2 : e 1 2 + e 2 3 + e 2 4 + e 2 5 = 2 := by
    dsimp only [e, r] at h2 he02 hbi1 hbi2 hbi3 hbi4 hbi5 hsum_deg ⊢; omega
  have hd3 : e 1 3 + e 2 3 + e 3 4 + e 3 5 = 2 := by
    dsimp only [e, r] at h3 he03 hbi1 hbi2 hbi3 hbi4 hbi5 hsum_deg ⊢; omega
  have hd4 : e 1 4 + e 2 4 + e 3 4 + e 4 5 = 2 := by
    dsimp only [e, r] at h4 he04 hbi1 hbi2 hbi3 hbi4 hbi5 hsum_deg ⊢; omega
  have hd5 : e 1 5 + e 2 5 + e 3 5 + e 4 5 = 2 := by
    dsimp only [e, r] at h5 he05 hbi1 hbi2 hbi3 hbi4 hbi5 hsum_deg ⊢; omega
  have he12_b := hbi (g (pairVec 6 1 2))
  have he13_b := hbi (g (pairVec 6 1 3))
  have he14_b := hbi (g (pairVec 6 1 4))
  have he15_b := hbi (g (pairVec 6 1 5))
  have he23_b := hbi (g (pairVec 6 2 3))
  have he24_b := hbi (g (pairVec 6 2 4))
  have he25_b := hbi (g (pairVec 6 2 5))
  have he34_b := hbi (g (pairVec 6 3 4))
  have he35_b := hbi (g (pairVec 6 3 5))
  have he45_b := hbi (g (pairVec 6 4 5))
  have hsum10_eq : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int,
      a0 ≥ 1 -> a1 ≥ 1 -> a2 ≥ 1 -> a3 ≥ 1 -> a4 ≥ 1 ->
      a5 ≥ 1 -> a6 ≥ 1 -> a7 ≥ 1 -> a8 ≥ 1 -> a9 ≥ 1 ->
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 10 ->
      a0 = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧
      a5 = 1 ∧ a6 = 1 ∧ a7 = 1 ∧ a8 = 1 ∧ a9 = 1 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 _ _ _ _ _ _ _ _ _ _ _; omega
  rcases
    hsum10_eq _ _ _ _ _ _ _ _ _ _ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hsum10 with ⟨hq12, hq13, hq14, hq15, hq23, hq24, hq25, hq34, hq35, hq45⟩
  have hreg : (e 1 2 = 1 ∧ e 1 3 = 1 ∧ e 2 3 = 0) ∨
              (e 1 2 = 1 ∧ e 1 4 = 1 ∧ e 2 4 = 0) ∨
              (e 1 2 = 1 ∧ e 1 5 = 1 ∧ e 2 5 = 0) ∨
              (e 1 3 = 1 ∧ e 1 4 = 1 ∧ e 3 4 = 0) ∨
              (e 1 3 = 1 ∧ e 1 5 = 1 ∧ e 3 5 = 0) ∨
              (e 1 4 = 1 ∧ e 1 5 = 1 ∧ e 4 5 = 0) := by
    have haux : ∀ (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : Int),
        0 ≤ x12 ∧ x12 ≤ 1 -> 0 ≤ x13 ∧ x13 ≤ 1 -> 0 ≤ x14 ∧ x14 ≤ 1 -> 0 ≤ x15 ∧ x15 ≤ 1 ->
        0 ≤ x23 ∧ x23 ≤ 1 -> 0 ≤ x24 ∧ x24 ≤ 1 -> 0 ≤ x25 ∧ x25 ≤ 1 ->
        0 ≤ x34 ∧ x34 ≤ 1 -> 0 ≤ x35 ∧ x35 ≤ 1 -> 0 ≤ x45 ∧ x45 ≤ 1 ->
        x12 + x13 + x14 + x15 = 2 -> x12 + x23 + x24 + x25 = 2 ->
        x13 + x23 + x34 + x35 = 2 -> x14 + x24 + x34 + x45 = 2 ->
        x15 + x25 + x35 + x45 = 2 ->
        (x12 = 1 ∧ x13 = 1 ∧ x23 = 0) ∨ (x12 = 1 ∧ x14 = 1 ∧ x24 = 0) ∨
        (x12 = 1 ∧ x15 = 1 ∧ x25 = 0) ∨ (x13 = 1 ∧ x14 = 1 ∧ x34 = 0) ∨
        (x13 = 1 ∧ x15 = 1 ∧ x35 = 0) ∨ (x14 = 1 ∧ x15 = 1 ∧ x45 = 0) := by
      intro x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 d1 d2 d3 d4 d5
      by_cases a12 : x12 = 1
      · by_cases a13 : x13 = 1
        · exact Or.inl ⟨a12, a13, by omega⟩
        · by_cases a14 : x14 = 1
          · exact Or.inr (Or.inl ⟨a12, a14, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨a12, by omega, by omega⟩))
      · by_cases a13 : x13 = 1
        · by_cases a14 : x14 = 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a13, a14, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a13, by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
    exact haux (e 1 2) (e 1 3) (e 1 4) (e 1 5) (e 2 3) (e 2 4) (e 2 5) (e 3 4) (e 3 5) (e 4 5)
      he12_b he13_b he14_b he15_b he23_b he24_b he25_b he34_b he35_b he45_b hd1 hd2 hd3 hd4 hd5
  rcases hreg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hcontra 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) he02 he03 h1 h2 h3 hq12 hq13 hq23 ht123 rfl
  · exact hcontra 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) he02 he04 h1 h2 h3 hq12 hq14 hq24 ht124 rfl
  · exact hcontra 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) he02 he05 h1 h2 h3 hq12 hq15 hq25 ht125 rfl
  · exact hcontra 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) he03 he04 h1 h2 h3 hq13 hq14 hq34 ht134 rfl
  · exact hcontra 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) he03 he05 h1 h2 h3 hq13 hq15 hq35 ht135 rfl
  · exact hcontra 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) he04 he05 h1 h2 h3 hq14 hq15 hq45 ht145 rfl

set_option maxHeartbeats 1600000 in
/-- Core |U| >= 6 theorem: no 6-variable degree <= 3 Boolean function vanishes on weights 0 and 1
    while having no all-zero 3-subcube at `0^6`. -/
theorem deg3_u6_k3_impossible {g : (Fin 6 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 6, g (unitVec 6 i) = false)
    (hno : ∀ a b c : Fin 6, a ≠ b -> a ≠ c -> b ≠ c ->
      g (pairVec 6 a b) = true ∨ g (pairVec 6 a c) = true ∨
      g (pairVec 6 b c) = true ∨ g (tripleVec 6 a b c) = true) :
    False := by
  let r := fun x => boolToInt (g x)
  let e := fun i j => r (pairVec 6 i j)
  let t := fun i j k => r (tripleVec 6 i j k)
  let b := fun i : Fin 6 => r (fun k => decide (k ≠ i))
  let s6 := r (fun _ => true)
  have hbi : ∀ x : Bool, 0 ≤ boolToInt x ∧ boolToInt x ≤ 1 := fun x => by cases x <;> simp [boolToInt]
  have hS0 : sumLevel 6 0 r = 0 := by
    rw [sumLevel_zero_eq_eval]; simp [r, hg0, boolToInt]
  have hS1 : sumLevel 6 1 r = 0 := by
    have := sumLevel_one_eq_of_eq 6 r 0 (fun j => by simp [r, hg1 j, boolToInt]); omega
  have h6a : 15 * sumLevel 6 0 r - 8 * sumLevel 6 1 r + 3 * sumLevel 6 2 r - sumLevel 6 4 r + 3 * sumLevel 6 6 r = 0 :=
    deg3_level_id_6a hg
  have h6b : 9 * sumLevel 6 0 r - 5 * sumLevel 6 1 r + 2 * sumLevel 6 2 r - sumLevel 6 4 r + sumLevel 6 5 r = 0 :=
    deg3_level_id_6b hg
  have h6c : 10 * sumLevel 6 0 r - 6 * sumLevel 6 1 r + 3 * sumLevel 6 2 r - sumLevel 6 3 r + sumLevel 6 6 r = 0 :=
    deg3_level_id_6c hg
  have hS4_le : sumLevel 6 4 r ≤ 15 := sumLevel_le_binom 6 4 r (fun x _ => (hbi (g x)).2)
  have hS5_le : sumLevel 6 5 r ≤ 6 := sumLevel_le_binom 6 5 r (fun x _ => (hbi (g x)).2)
  have hS6_ge : 0 ≤ sumLevel 6 6 r := sumLevel_nonneg 6 6 r (fun x _ => (hbi (g x)).1)
  have hS6_le : sumLevel 6 6 r ≤ 1 := sumLevel_le_binom 6 6 r (fun x _ => (hbi (g x)).2)
  have hS2_ge : 0 ≤ sumLevel 6 2 r := sumLevel_nonneg 6 2 r (fun x _ => (hbi (g x)).1)
  have hS2_exp : sumLevel 6 2 r =
      e 0 1 + e 0 2 + e 0 3 + e 0 4 + e 0 5 +
      e 1 2 + e 1 3 + e 1 4 + e 1 5 +
      e 2 3 + e 2 4 + e 2 5 +
      e 3 4 + e 3 5 + e 4 5 := sumLevel6_2_expand g
  have hS3_exp : sumLevel 6 3 r =
      t 0 1 2 + t 0 1 3 + t 0 1 4 + t 0 1 5 +
      t 0 2 3 + t 0 2 4 + t 0 2 5 +
      t 0 3 4 + t 0 3 5 + t 0 4 5 +
      t 1 2 3 + t 1 2 4 + t 1 2 5 +
      t 1 3 4 + t 1 3 5 + t 1 4 5 +
      t 2 3 4 + t 2 3 5 + t 2 4 5 + t 3 4 5 := sumLevel6_3_expand g
  have hS5_exp : sumLevel 6 5 r = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := sumLevel6_5_expand g
  have hS6_exp : sumLevel 6 6 r = s6 := sumLevel6_6_expand g
  by_cases hS2_le4 : sumLevel 6 2 r ≤ 4
  · -- Subcase S2 <= 4: sum the 15 edge bounds and 20 triple inequalities
    let d0 := e 0 1 + e 0 2 + e 0 3 + e 0 4 + e 0 5
    let d1 := e 0 1 + e 1 2 + e 1 3 + e 1 4 + e 1 5
    let d2 := e 0 2 + e 1 2 + e 2 3 + e 2 4 + e 2 5
    let d3 := e 0 3 + e 1 3 + e 2 3 + e 3 4 + e 3 5
    let d4 := e 0 4 + e 1 4 + e 2 4 + e 3 4 + e 4 5
    let d5 := e 0 5 + e 1 5 + e 2 5 + e 3 5 + e 4 5
    have hedge : ∀ (u v w0 w1 w2 w3 : Fin 6) (du dv : Int)
        (q : Fin 6 -> Fin 6),
        let p : Fin 6 -> Fin 6 := fun i => match i with
          | ⟨0, _⟩ => w0 | ⟨1, _⟩ => w1 | ⟨2, _⟩ => w2
          | ⟨3, _⟩ => w3 | ⟨4, _⟩ => v | ⟨5, _⟩ => u
        (∀ k, p (q k) = k) -> (∀ k, q (p k) = k) ->
        du = e u v + e u w0 + e u w1 + e u w2 + e u w3 ->
        dv = e u v + e v w0 + e v w1 + e v w2 + e v w3 ->
        e u v * t u v w0 + e u v * t u v w1 + e u v * t u v w2 + e u v * t u v w3 ≥
        e u v * (1 + s6) + e u v * (du - b u) + e u v * (dv - b v) := by
      intro u v w0 w1 w2 w3 du dv q p hpq hqp hdu hdv
      have hid := deg3_u6_edge_id hg hg0 hg1 p q hpq hqp
      dsimp only [p] at hid
      have hge0 : 0 ≤ r (fun k => decide (k ≠ u) && decide (k ≠ v)) := (hbi _).1
      cases heuv : g (pairVec 6 u v)
      · simp [e, r, heuv, boolToInt]
      · dsimp only [e, t, b, s6, r] at hid hdu hdv hge0 ⊢
        rw [heuv] at hid hdu hdv ⊢
        have hbt : boolToInt true = 1 := rfl
        rw [hbt] at hid hdu hdv ⊢
        simp only [Int.one_mul] at hid hdu hdv ⊢
        clear hS2_exp hS3_exp hS5_exp hS6_exp h6a h6b h6c hS0 hS1 hS4_le hS5_le hS6_ge hS6_le hS2_ge hS2_le4
        omega
    have he_c : ∀ i j : Fin 6, e i j = e j i := fun i j => by dsimp only [e]; rw [pairVec_comm]
    have ht12 : ∀ a b c : Fin 6, t a b c = t b a c := fun a b c => by dsimp only [t, r]; rw [tripleVec_swap12]
    have ht23 : ∀ a b c : Fin 6, t a b c = t a c b := fun a b c => by dsimp only [t, r]; rw [tripleVec_swap23]
    have htrot : ∀ a b c : Fin 6, t a b c = t c a b := fun a b c => by dsimp only [t, r]; rw [tripleVec_rot]
    have hE01 := hedge 0 1 2 3 4 5 d0 d1
      (fun k => match k with | ⟨0,_⟩=>5 | ⟨1,_⟩=>4 | ⟨2,_⟩=>0 | ⟨3,_⟩=>1 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      rfl rfl
    have hE02 := hedge 0 2 1 3 4 5 d0 d2
      (fun k => match k with | ⟨0,_⟩=>5 | ⟨1,_⟩=>0 | ⟨2,_⟩=>4 | ⟨3,_⟩=>1 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d0]; try omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d2]; rw [he_c 2 1]; try omega)
    have hE03 := hedge 0 3 1 2 4 5 d0 d3
      (fun k => match k with | ⟨0,_⟩=>5 | ⟨1,_⟩=>0 | ⟨2,_⟩=>1 | ⟨3,_⟩=>4 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d0]; try omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d3]; rw [he_c 3 1, he_c 3 2]; try omega)
    have hE04 := hedge 0 4 1 2 3 5 d0 d4
      (fun k => match k with | ⟨0,_⟩=>5 | ⟨1,_⟩=>0 | ⟨2,_⟩=>1 | ⟨3,_⟩=>2 | ⟨4,_⟩=>4 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d0]; try omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d4]; rw [he_c 4 1, he_c 4 2, he_c 4 3]; try omega)
    have hE05 := hedge 0 5 1 2 3 4 d0 d5
      (fun k => match k with | ⟨0,_⟩=>5 | ⟨1,_⟩=>0 | ⟨2,_⟩=>1 | ⟨3,_⟩=>2 | ⟨4,_⟩=>3 | ⟨5,_⟩=>4)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d0]; try omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d5]; rw [he_c 5 1, he_c 5 2, he_c 5 3, he_c 5 4]; try omega)
    have hE12 := hedge 1 2 0 3 4 5 d1 d2
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>5 | ⟨2,_⟩=>4 | ⟨3,_⟩=>1 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d1]; rw [he_c 1 0]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d2]; rw [he_c 2 0]; omega)
    have hE13 := hedge 1 3 0 2 4 5 d1 d3
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>5 | ⟨2,_⟩=>1 | ⟨3,_⟩=>4 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d1]; rw [he_c 1 0]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d3]; rw [he_c 3 0, he_c 3 2]; omega)
    have hE14 := hedge 1 4 0 2 3 5 d1 d4
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>5 | ⟨2,_⟩=>1 | ⟨3,_⟩=>2 | ⟨4,_⟩=>4 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d1]; rw [he_c 1 0]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d4]; rw [he_c 4 0, he_c 4 2, he_c 4 3]; omega)
    have hE15 := hedge 1 5 0 2 3 4 d1 d5
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>5 | ⟨2,_⟩=>1 | ⟨3,_⟩=>2 | ⟨4,_⟩=>3 | ⟨5,_⟩=>4)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d1]; rw [he_c 1 0]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d5]; rw [he_c 5 0, he_c 5 2, he_c 5 3, he_c 5 4]; omega)
    have hE23 := hedge 2 3 0 1 4 5 d2 d3
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>5 | ⟨3,_⟩=>4 | ⟨4,_⟩=>2 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d2]; rw [he_c 2 0, he_c 2 1]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d3]; rw [he_c 3 0, he_c 3 1]; omega)
    have hE24 := hedge 2 4 0 1 3 5 d2 d4
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>5 | ⟨3,_⟩=>2 | ⟨4,_⟩=>4 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d2]; rw [he_c 2 0, he_c 2 1]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d4]; rw [he_c 4 0, he_c 4 1, he_c 4 3]; omega)
    have hE25 := hedge 2 5 0 1 3 4 d2 d5
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>5 | ⟨3,_⟩=>2 | ⟨4,_⟩=>3 | ⟨5,_⟩=>4)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d2]; rw [he_c 2 0, he_c 2 1]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d5]; rw [he_c 5 0, he_c 5 1, he_c 5 3, he_c 5 4]; omega)
    have hE34 := hedge 3 4 0 1 2 5 d3 d4
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>2 | ⟨3,_⟩=>5 | ⟨4,_⟩=>4 | ⟨5,_⟩=>3)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d3]; rw [he_c 3 0, he_c 3 1, he_c 3 2]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d4]; rw [he_c 4 0, he_c 4 1, he_c 4 2]; omega)
    have hE35 := hedge 3 5 0 1 2 4 d3 d5
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>2 | ⟨3,_⟩=>5 | ⟨4,_⟩=>3 | ⟨5,_⟩=>4)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d3]; rw [he_c 3 0, he_c 3 1, he_c 3 2]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d5]; rw [he_c 5 0, he_c 5 1, he_c 5 2, he_c 5 4]; omega)
    have hE45 := hedge 4 5 0 1 2 3 d4 d5
      (fun k => match k with | ⟨0,_⟩=>0 | ⟨1,_⟩=>1 | ⟨2,_⟩=>2 | ⟨3,_⟩=>3 | ⟨4,_⟩=>5 | ⟨5,_⟩=>4)
      (fin6_cases rfl rfl rfl rfl rfl rfl) (fin6_cases rfl rfl rfl rfl rfl rfl)
      (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d4]; rw [he_c 4 0, he_c 4 1, he_c 4 2, he_c 4 3]; omega) (by clear hS2_exp hS3_exp hS5_exp hS6_exp; dsimp only [d5]; rw [he_c 5 0, he_c 5 1, he_c 5 2, he_c 5 3]; omega)
    -- Canonicalize triple arguments to sorted order
    rw [ht23 0 2 1] at hE02
    rw [ht23 0 3 1, ht23 0 3 2] at hE03
    rw [ht23 0 4 1, ht23 0 4 2, ht23 0 4 3] at hE04
    rw [ht23 0 5 1, ht23 0 5 2, ht23 0 5 3, ht23 0 5 4] at hE05
    rw [htrot 1 2 0] at hE12
    rw [htrot 1 3 0, ht23 1 3 2] at hE13
    rw [htrot 1 4 0, ht23 1 4 2, ht23 1 4 3] at hE14
    rw [htrot 1 5 0, ht23 1 5 2, ht23 1 5 3, ht23 1 5 4] at hE15
    rw [htrot 2 3 0, htrot 2 3 1] at hE23
    rw [htrot 2 4 0, htrot 2 4 1, ht23 2 4 3] at hE24
    rw [htrot 2 5 0, htrot 2 5 1, ht23 2 5 3, ht23 2 5 4] at hE25
    rw [htrot 3 4 0, htrot 3 4 1, htrot 3 4 2] at hE34
    rw [htrot 3 5 0, htrot 3 5 1, htrot 3 5 2, ht23 3 5 4] at hE35
    rw [htrot 4 5 0, htrot 4 5 1, htrot 4 5 2, htrot 4 5 3] at hE45
    -- 20 triple inequalities in expanded form
    have hT : ∀ i j k : Fin 6, i ≠ j -> i ≠ k -> j ≠ k ->
        e i j * t i j k + e i k * t i j k + e j k * t i j k ≤
        t i j k + e i j + e i k + e j k - 1 := by
      intro i j k hij hik hjk
      have hn := hno i j k hij hik hjk
      have hge : e i j + e i k + e j k + t i j k ≥ 1 := by
        have h1 := (hbi (g (pairVec 6 i j))).1
        have h2 := (hbi (g (pairVec 6 i k))).1
        have h3 := (hbi (g (pairVec 6 j k))).1
        have h4 := (hbi (g (tripleVec 6 i j k))).1
        rcases hn with h | h | h | h <;> (dsimp only [e, t, r]; rw [h]; simp [boolToInt]; omega)
      have hle := triple_prod_le (e i j + e i k + e j k) (t i j k) (hbi _).1 (hbi _).2 hge
      rw [Int.add_mul, Int.add_mul] at hle
      omega
    have hT012 := hT 0 1 2 (by decide) (by decide) (by decide)
    have hT013 := hT 0 1 3 (by decide) (by decide) (by decide)
    have hT014 := hT 0 1 4 (by decide) (by decide) (by decide)
    have hT015 := hT 0 1 5 (by decide) (by decide) (by decide)
    have hT023 := hT 0 2 3 (by decide) (by decide) (by decide)
    have hT024 := hT 0 2 4 (by decide) (by decide) (by decide)
    have hT025 := hT 0 2 5 (by decide) (by decide) (by decide)
    have hT034 := hT 0 3 4 (by decide) (by decide) (by decide)
    have hT035 := hT 0 3 5 (by decide) (by decide) (by decide)
    have hT045 := hT 0 4 5 (by decide) (by decide) (by decide)
    have hT123 := hT 1 2 3 (by decide) (by decide) (by decide)
    have hT124 := hT 1 2 4 (by decide) (by decide) (by decide)
    have hT125 := hT 1 2 5 (by decide) (by decide) (by decide)
    have hT134 := hT 1 3 4 (by decide) (by decide) (by decide)
    have hT135 := hT 1 3 5 (by decide) (by decide) (by decide)
    have hT145 := hT 1 4 5 (by decide) (by decide) (by decide)
    have hT234 := hT 2 3 4 (by decide) (by decide) (by decide)
    have hT235 := hT 2 3 5 (by decide) (by decide) (by decide)
    have hT245 := hT 2 4 5 (by decide) (by decide) (by decide)
    have hT345 := hT 3 4 5 (by decide) (by decide) (by decide)
    have hQ0 := int_deg_quad_bound d0 (b 0) (hbi _).1 (hbi _).2
    have hQ1 := int_deg_quad_bound d1 (b 1) (hbi _).1 (hbi _).2
    have hQ2 := int_deg_quad_bound d2 (b 2) (hbi _).1 (hbi _).2
    have hQ3 := int_deg_quad_bound d3 (b 3) (hbi _).1 (hbi _).2
    have hQ4 := int_deg_quad_bound d4 (b 4) (hbi _).1 (hbi _).2
    have hQ5 := int_deg_quad_bound d5 (b 5) (hbi _).1 (hbi _).2
    -- Factor RHS sums via Int.add_mul
    have hd0_f : d0 * (d0 - b 0) = e 0 1 * (d0 - b 0) + e 0 2 * (d0 - b 0) +
        e 0 3 * (d0 - b 0) + e 0 4 * (d0 - b 0) + e 0 5 * (d0 - b 0) := by
      dsimp only [d0]; simp only [Int.add_mul]
    have hd1_f : d1 * (d1 - b 1) = e 0 1 * (d1 - b 1) + e 1 2 * (d1 - b 1) +
        e 1 3 * (d1 - b 1) + e 1 4 * (d1 - b 1) + e 1 5 * (d1 - b 1) := by
      dsimp only [d1]; simp only [Int.add_mul]
    have hd2_f : d2 * (d2 - b 2) = e 0 2 * (d2 - b 2) + e 1 2 * (d2 - b 2) +
        e 2 3 * (d2 - b 2) + e 2 4 * (d2 - b 2) + e 2 5 * (d2 - b 2) := by
      dsimp only [d2]; simp only [Int.add_mul]
    have hd3_f : d3 * (d3 - b 3) = e 0 3 * (d3 - b 3) + e 1 3 * (d3 - b 3) +
        e 2 3 * (d3 - b 3) + e 3 4 * (d3 - b 3) + e 3 5 * (d3 - b 3) := by
      dsimp only [d3]; simp only [Int.add_mul]
    have hd4_f : d4 * (d4 - b 4) = e 0 4 * (d4 - b 4) + e 1 4 * (d4 - b 4) +
        e 2 4 * (d4 - b 4) + e 3 4 * (d4 - b 4) + e 4 5 * (d4 - b 4) := by
      dsimp only [d4]; simp only [Int.add_mul]
    have hd5_f : d5 * (d5 - b 5) = e 0 5 * (d5 - b 5) + e 1 5 * (d5 - b 5) +
        e 2 5 * (d5 - b 5) + e 3 5 * (d5 - b 5) + e 4 5 * (d5 - b 5) := by
      dsimp only [d5]; simp only [Int.add_mul]
    have hS2_f : sumLevel 6 2 r * (1 + s6) =
        e 0 1 * (1 + s6) + e 0 2 * (1 + s6) + e 0 3 * (1 + s6) + e 0 4 * (1 + s6) + e 0 5 * (1 + s6) +
        e 1 2 * (1 + s6) + e 1 3 * (1 + s6) + e 1 4 * (1 + s6) + e 1 5 * (1 + s6) +
        e 2 3 * (1 + s6) + e 2 4 * (1 + s6) + e 2 5 * (1 + s6) +
        e 3 4 * (1 + s6) + e 3 5 * (1 + s6) + e 4 5 * (1 + s6) := by
      rw [hS2_exp]; simp only [Int.add_mul]
    have hfinal_ineq : sumLevel 6 2 r * (1 + s6) +
        d0 * (d0 - b 0) + d1 * (d1 - b 1) + d2 * (d2 - b 2) +
        d3 * (d3 - b 3) + d4 * (d4 - b 4) + d5 * (d5 - b 5) ≤
        sumLevel 6 3 r + 4 * sumLevel 6 2 r - 20 := by
      rw [hS2_f, hd0_f, hd1_f, hd2_f, hd3_f, hd4_f, hd5_f, hS3_exp, hS2_exp]
      omega
    have hd_sum : d0 + d1 + d2 + d3 + d4 + d5 = 2 * sumLevel 6 2 r := by
      rw [hS2_exp]; dsimp only [d0, d1, d2, d3, d4, d5]; omega
    have hs6_cases : sumLevel 6 6 r = 0 ∨ sumLevel 6 6 r = 1 := by omega
    rcases hs6_cases with hs6_0 | hs6_1
    · have hs6_v : s6 = 0 := hS6_exp.symm.trans hs6_0
      rw [hs6_v] at hfinal_ineq
      have : sumLevel 6 2 r * (1 + 0) = sumLevel 6 2 r := by omega
      omega
    · have hs6_v : s6 = 1 := hS6_exp.symm.trans hs6_1
      rw [hs6_v] at hfinal_ineq
      have : sumLevel 6 2 r * (1 + 1) = 2 * sumLevel 6 2 r := by omega
      omega
  · -- Subcase S2 = 5, S6 = 0
    have hS2_5 : sumLevel 6 2 r = 5 := by omega
    have hS6_0 : sumLevel 6 6 r = 0 := by omega
    have hS3_15 : sumLevel 6 3 r = 15 := by omega
    have hS4_15 : sumLevel 6 4 r = 15 := by omega
    have hS5_5 : sumLevel 6 5 r = 5 := by omega
    have hS4_all : ∀ x : Fin 6 -> Bool, weight 6 x = 4 -> g x = true := by
      intro x hwx
      have h1 := eq_one_of_sumLevel_eq_binom 6 4 r (fun y _ => (hbi (g y)).2) hS4_15 x hwx
      cases hgx : g x <;> simp [r, hgx, boolToInt] at h1 ⊢
    -- For every v : Fin 6, deg(v) = 2 * b(v) via deg3_level_id_5b on Fin 6 \ {v}
    have hdeg_eq : ∀ v : Fin 6,
        sumList (List.finRange 6) (fun w => if w = v then 0 else boolToInt (g (pairVec 6 v w))) =
        2 * boolToInt (g (fun k => decide (k ≠ v))) := by
      intro v
      let idx : Fin 5 -> Fin 6 := fun i =>
        if i.val < v.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      let phi : Fin 6 -> SubstVal 5 := fun k =>
        if hlt : k.val < v.val then SubstVal.var ⟨k.val, by omega⟩
        else if heq : k.val = v.val then SubstVal.constFalse
        else SubstVal.var ⟨k.val - 1, by omega⟩
      have hg5 : HasDegLe 3 (fun y : Fin 5 -> Bool => r (fun k => evalSubstVal (phi k) y)) :=
        hasDegLe_subst phi hg
      have hid5b := deg3_level_id_5b hg5
      have h5_0 : sumLevel 5 0 (fun y => r (fun k => evalSubstVal (phi k) y)) = 0 := by
        rw [sumLevel_zero_eq_eval]
        have : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
          funext k; dsimp only [phi]; split; · rfl
          split <;> rfl
        rw [this]; simp [r, hg0, boolToInt]
      have h5_1 : sumLevel 5 1 (fun y => r (fun k => evalSubstVal (phi k) y)) = 0 := by
        have := sumLevel_one_eq_of_eq 5 (fun y => r (fun k => evalSubstVal (phi k) y)) 0 (by
          intro j
          have : (fun k => evalSubstVal (phi k) (unitVec 5 j)) = unitVec 6 (idx j) := by
            funext k; dsimp only [phi, idx]
            match v, j, k with
            | ⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨0,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨0,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
            | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨1,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨1,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
            | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨2,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨2,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
            | ⟨3,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨3,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨3,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨3,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨3,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
            | ⟨4,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨4,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨4,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨4,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨4,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
            | ⟨5,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨0,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨0,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨0,_⟩, ⟨5,_⟩ => rfl
            | ⟨5,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨1,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨1,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨1,_⟩, ⟨5,_⟩ => rfl
            | ⟨5,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨2,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨2,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨2,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨2,_⟩, ⟨5,_⟩ => rfl
            | ⟨5,_⟩, ⟨3,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨3,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨3,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨3,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨3,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨3,_⟩, ⟨5,_⟩ => rfl
            | ⟨5,_⟩, ⟨4,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨4,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨4,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨4,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨4,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨4,_⟩, ⟨5,_⟩ => rfl
          rw [this]; simp [r, hg1, boolToInt])
        omega
      have h5_4 : sumLevel 5 4 (fun y => r (fun k => evalSubstVal (phi k) y)) = 5 := by
        rw [sumLevel5_4_expand]
        have hw4_1 : weight 6 (fun k => evalSubstVal (phi k) (vec5 false true true true true)) = 4 := by
          dsimp only [phi]; match v with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
        have hw4_2 : weight 6 (fun k => evalSubstVal (phi k) (vec5 true false true true true)) = 4 := by
          dsimp only [phi]; match v with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
        have hw4_3 : weight 6 (fun k => evalSubstVal (phi k) (vec5 true true false true true)) = 4 := by
          dsimp only [phi]; match v with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
        have hw4_4 : weight 6 (fun k => evalSubstVal (phi k) (vec5 true true true false true)) = 4 := by
          dsimp only [phi]; match v with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
        have hw4_5 : weight 6 (fun k => evalSubstVal (phi k) (vec5 true true true true false)) = 4 := by
          dsimp only [phi]; match v with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
        have h1 := hS4_all _ hw4_1
        have h2 := hS4_all _ hw4_2
        have h3 := hS4_all _ hw4_3
        have h4 := hS4_all _ hw4_4
        have h5 := hS4_all _ hw4_5
        dsimp only [r]; rw [h1, h2, h3, h4, h5]; rfl
      have h5_5 : sumLevel 5 5 (fun y => r (fun k => evalSubstVal (phi k) y)) =
          boolToInt (g (fun k => decide (k ≠ v))) := by
        rw [sumLevel5_5_expand]
        have : (fun k => evalSubstVal (phi k) (vec5 true true true true true)) = (fun k => decide (k ≠ v)) := by
          funext k; dsimp only [phi]
          match v, k with
          | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨5,_⟩ => rfl
          | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨5,_⟩ => rfl
          | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨5,_⟩ => rfl
          | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨5,_⟩ => rfl
          | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨5,_⟩ => rfl
          | ⟨5,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨5,_⟩ => rfl
        rw [this]
      have h5_2 : sumLevel 5 2 (fun y => r (fun k => evalSubstVal (phi k) y)) +
          sumList (List.finRange 6) (fun w => if w = v then 0 else boolToInt (g (pairVec 6 v w))) = 5 := by
        rw [sumLevel5_2_expand]
        have hS2' : sumLevel 6 2 r = e 0 1 + e 0 2 + e 0 3 + e 0 4 + e 0 5 +
            e 1 2 + e 1 3 + e 1 4 + e 1 5 + e 2 3 + e 2 4 + e 2 5 +
            e 3 4 + e 3 5 + e 4 5 := sumLevel6_2_expand g
        rw [hS2_5] at hS2'
        have he_c : ∀ i j : Fin 6, e i j = e j i := fun i j => by dsimp only [e]; rw [pairVec_comm]
        have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl; rw [hfr]; simp only [sumList]
        have hmap : ∀ (f : Fin 6 -> SubstVal 5) (i j : Fin 6) (b0 b1 b2 b3 b4 : Bool),
            (∀ k : Fin 6, evalSubstVal (f k) (vec5 b0 b1 b2 b3 b4) = pairVec 6 i j k) ->
            r (fun k => evalSubstVal (f k) (vec5 b0 b1 b2 b3 b4)) = e i j := by
          intro f i j b0 b1 b2 b3 b4 h; dsimp only [e, r]; congr 2; funext k; exact h k
        dsimp only [phi]
        match v with
        | ⟨0, _⟩ =>
          rw [hmap _ 4 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 4 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 4 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 3 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 4 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 3 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 2 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          dsimp only [e, r] at hS2' ⊢; simp only [show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, ↓reduceIte, show (1:Fin 6) ≠ 0 by decide, show (2:Fin 6) ≠ 0 by decide, show (3:Fin 6) ≠ 0 by decide, show (4:Fin 6) ≠ 0 by decide, show (5:Fin 6) ≠ 0 by decide]; omega
        | ⟨1, _⟩ =>
          rw [hmap _ 4 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 4 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 4 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 3 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 4 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 3 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 2 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          have hc := he_c 1 0; dsimp only [e, r] at hS2' hc ⊢
          simp only [show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, ↓reduceIte, show (0:Fin 6) ≠ 1 by decide, show (2:Fin 6) ≠ 1 by decide, show (3:Fin 6) ≠ 1 by decide, show (4:Fin 6) ≠ 1 by decide, show (5:Fin 6) ≠ 1 by decide]; omega
        | ⟨2, _⟩ =>
          rw [hmap _ 4 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 3 4 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 4 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 3 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 4 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 3 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 1 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          have hc1 := he_c 2 0; have hc2 := he_c 2 1; dsimp only [e, r] at hS2' hc1 hc2 ⊢
          simp only [show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, ↓reduceIte, show (0:Fin 6) ≠ 2 by decide, show (1:Fin 6) ≠ 2 by decide, show (3:Fin 6) ≠ 2 by decide, show (4:Fin 6) ≠ 2 by decide, show (5:Fin 6) ≠ 2 by decide]; omega
        | ⟨3, _⟩ =>
          rw [hmap _ 4 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 4 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 4 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 2 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 4 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 2 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 1 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          have hc1 := he_c 3 0; have hc2 := he_c 3 1; have hc3 := he_c 3 2
          dsimp only [e, r] at hS2' hc1 hc2 hc3 ⊢
          simp only [show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, ↓reduceIte, show (0:Fin 6) ≠ 3 by decide, show (1:Fin 6) ≠ 3 by decide, show (2:Fin 6) ≠ 3 by decide, show (4:Fin 6) ≠ 3 by decide, show (5:Fin 6) ≠ 3 by decide]; omega
        | ⟨4, _⟩ =>
          rw [hmap _ 3 5 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 5 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 3 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 5 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 3 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 2 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 5 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 3 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 2 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 1 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          have hc1 := he_c 4 0; have hc2 := he_c 4 1; have hc3 := he_c 4 2; have hc4 := he_c 4 3
          dsimp only [e, r] at hS2' hc1 hc2 hc3 hc4 ⊢
          simp only [show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, ↓reduceIte, show (0:Fin 6) ≠ 4 by decide, show (1:Fin 6) ≠ 4 by decide, show (2:Fin 6) ≠ 4 by decide, show (3:Fin 6) ≠ 4 by decide, show (5:Fin 6) ≠ 4 by decide]; omega
        | ⟨5, _⟩ =>
          rw [hmap _ 3 4 false false false true true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 4 false false true false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 2 3 false false true true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 4 false true false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 3 false true false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 1 2 false true true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 4 true false false false true (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 3 true false false true false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 2 true false true false false (fin6_cases rfl rfl rfl rfl rfl rfl),
              hmap _ 0 1 true true false false false (fin6_cases rfl rfl rfl rfl rfl rfl)]
          have hc1 := he_c 5 0; have hc2 := he_c 5 1; have hc3 := he_c 5 2; have hc4 := he_c 5 3; have hc5 := he_c 5 4
          dsimp only [e, r] at hS2' hc1 hc2 hc3 hc4 hc5 ⊢
          simp only [show (⟨5, by omega⟩ : Fin 6) = 5 from rfl, ↓reduceIte, show (0:Fin 6) ≠ 5 by decide, show (1:Fin 6) ≠ 5 by decide, show (2:Fin 6) ≠ 5 by decide, show (3:Fin 6) ≠ 5 by decide, show (4:Fin 6) ≠ 5 by decide]; omega
      omega
    have hex_v0 : ∃ v0 : Fin 6, g (fun k => decide (k ≠ v0)) = false := by
      apply Classical.byContradiction
      intro hall
      have h0 : g (fun k => decide (k ≠ 0)) = true := by cases h : g (fun k => decide (k ≠ 0)) with | false => exact absurd ⟨0, h⟩ hall | true => rfl
      have h1 : g (fun k => decide (k ≠ 1)) = true := by cases h : g (fun k => decide (k ≠ 1)) with | false => exact absurd ⟨1, h⟩ hall | true => rfl
      have h2 : g (fun k => decide (k ≠ 2)) = true := by cases h : g (fun k => decide (k ≠ 2)) with | false => exact absurd ⟨2, h⟩ hall | true => rfl
      have h3 : g (fun k => decide (k ≠ 3)) = true := by cases h : g (fun k => decide (k ≠ 3)) with | false => exact absurd ⟨3, h⟩ hall | true => rfl
      have h4 : g (fun k => decide (k ≠ 4)) = true := by cases h : g (fun k => decide (k ≠ 4)) with | false => exact absurd ⟨4, h⟩ hall | true => rfl
      have h5 : g (fun k => decide (k ≠ 5)) = true := by cases h : g (fun k => decide (k ≠ 5)) with | false => exact absurd ⟨5, h⟩ hall | true => rfl
      rw [hS5_5] at hS5_exp
      dsimp only [b, r] at hS5_exp
      rw [h0, h1, h2, h3, h4, h5] at hS5_exp
      have hbt : boolToInt true = 1 := rfl
      rw [hbt] at hS5_exp
      omega
    rcases hex_v0 with ⟨v0, hv0⟩
    let sw : Fin 6 -> Fin 6 := fun k => if k = 0 then v0 else if k = v0 then 0 else k
    have hsw_inv : ∀ k, sw (sw k) = k := by
      intro k; dsimp only [sw]
      by_cases h0 : k = 0
      · subst h0; by_cases hv : v0 = 0 <;> simp [hv]
      · by_cases hv : k = v0
        · subst hv; simp [h0]
        · simp [h0, hv]
    have hsw_inj : ∀ a b, sw a = sw b -> a = b := fun a b h => by
      have := congrArg sw h; rw [hsw_inv, hsw_inv] at this; exact this
    let g' : (Fin 6 -> Bool) -> Bool := fun x => g (fun k => x (sw k))
    have hg'_deg : BoolHasDegLe 3 g' := hasDegLe_subst (fun k => SubstVal.var (sw k)) hg
    have hg'_0 : g' (fun _ => false) = false := hg0
    have hsw_dec : ∀ k a : Fin 6, decide (sw k = a) = decide (k = sw a) := by
      intro k a
      have ha : (sw k = a) ↔ (k = sw a) := ⟨fun h => by rw [← hsw_inv k, h], fun h => by rw [h, hsw_inv]⟩
      by_cases h : k = sw a
      · have h' : sw k = a := ha.mpr h; rw [decide_eq_true h', decide_eq_true h]
      · have h' : sw k ≠ a := fun x => h (ha.mp x); rw [decide_eq_false h', decide_eq_false h]
    have hsw_ne_dec : ∀ k a : Fin 6, decide (sw k ≠ a) = decide (k ≠ sw a) := by
      intro k a
      have ha : (sw k = a) ↔ (k = sw a) := ⟨fun h => by rw [← hsw_inv k, h], fun h => by rw [h, hsw_inv]⟩
      by_cases h : k = sw a
      · have h' : sw k = a := ha.mpr h; rw [decide_eq_false ((fun hn => hn h')), decide_eq_false ((fun hn => hn h))]
      · have h' : sw k ≠ a := fun x => h (ha.mp x); rw [decide_eq_true h', decide_eq_true h]
    have hg'_1 : ∀ i : Fin 6, g' (unitVec 6 i) = false := by
      intro i
      have : (fun k => unitVec 6 i (sw k)) = unitVec 6 (sw i) := by
        funext k; simp only [unitVec, hsw_dec]
      dsimp only [g']; rw [this]; exact hg1 (sw i)
    have hpair_sw : ∀ a b : Fin 6, (fun k => pairVec 6 a b (sw k)) = pairVec 6 (sw a) (sw b) := by
      intro a b; funext k; simp only [pairVec, hsw_dec]
    have htri_sw : ∀ a b c : Fin 6, (fun k => tripleVec 6 a b c (sw k)) = tripleVec 6 (sw a) (sw b) (sw c) := by
      intro a b c; funext k; simp only [tripleVec, hsw_dec]
    have hg'_no : ∀ a b c : Fin 6, a ≠ b -> a ≠ c -> b ≠ c ->
        g' (pairVec 6 a b) = true ∨ g' (pairVec 6 a c) = true ∨
        g' (pairVec 6 b c) = true ∨ g' (tripleVec 6 a b c) = true := by
      intro a b c hab hac hbc
      dsimp only [g']
      rw [hpair_sw, hpair_sw, hpair_sw, htri_sw]
      exact hno (sw a) (sw b) (sw c) (fun h => hab (hsw_inj _ _ h))
        (fun h => hac (hsw_inj _ _ h)) (fun h => hbc (hsw_inj _ _ h))
    have hwt_expand : ∀ y : Fin 6 -> Bool,
        weight 6 y = (if y 0 then 1 else 0) + (if y 1 then 1 else 0) + (if y 2 then 1 else 0) +
                     (if y 3 then 1 else 0) + (if y 4 then 1 else 0) + (if y 5 then 1 else 0) := by
      intro y
      change (if y 0 then 1 else 0) + ((if y 1 then 1 else 0) + ((if y 2 then 1 else 0) +
             ((if y 3 then 1 else 0) + ((if y 4 then 1 else 0) + ((if y 5 then 1 else 0) + 0))))) = _
      omega
    have hwt_sw : ∀ x : Fin 6 -> Bool, weight 6 (fun k => x (sw k)) = weight 6 x := by
      intro x
      rw [hwt_expand, hwt_expand]
      have hsw_def : ∀ k, sw k = if k = 0 then v0 else if k = v0 then 0 else k := fun _ => rfl
      simp only [hsw_def]
      match v0 with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp; try omega
    have hg'_S4 : ∀ x : Fin 6 -> Bool, weight 6 x = 4 -> g' x = true := by
      intro x hwx; dsimp only [g']; exact hS4_all _ (by rw [hwt_sw]; exact hwx)
    have hg'_b0 : g' (fun k => decide (k ≠ 0)) = false := by
      have hsw0 : sw 0 = v0 := by dsimp only [sw]; simp
      have : (fun k => decide (sw k ≠ 0)) = (fun k => decide (k ≠ v0)) := by
        funext k; rw [hsw_ne_dec, hsw0]
      dsimp only [g']; rw [this]; exact hv0
    have hg'_hd : ∀ v : Fin 6,
        sumList (List.finRange 6) (fun w => if w = v then 0 else boolToInt (g' (pairVec 6 v w))) =
        2 * boolToInt (g' (fun k => decide (k ≠ v))) := by
      intro v
      have hbv : (fun k => decide (sw k ≠ v)) = (fun k => decide (k ≠ sw v)) := by
        funext k; exact hsw_ne_dec k v
      have hdv := hdeg_eq (sw v)
      dsimp only [g']; rw [hbv]; simp only [hpair_sw]; rw [← hdv]
      have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl; rw [hfr]; simp only [sumList]
      have hsw_def : ∀ k, sw k = if k = 0 then v0 else if k = v0 then 0 else k := fun _ => rfl
      simp only [hsw_def]
      match v0, v with
      | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨5,_⟩ => simp
      | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨5,_⟩ => simp; try omega
      | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨5,_⟩ => simp; try omega
      | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨3,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨5,_⟩ => simp; try omega
      | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ | ⟨4,_⟩, ⟨5,_⟩ => simp; try omega
      | ⟨5,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨5,_⟩ => simp; try omega
    have hg'_S2 : sumLevel 6 2 (fun x => boolToInt (g' x)) = 5 := by
      have h1 := sumLevel6_2_expand g'
      dsimp only [g'] at h1; simp only [hpair_sw] at h1
      have he_c : ∀ i j : Fin 6, boolToInt (g (pairVec 6 i j)) = boolToInt (g (pairVec 6 j i)) :=
        fun i j => by rw [pairVec_comm]
      rw [h1, ← hS2_5, hS2_exp]
      dsimp only [e, r, sw]
      match v0 with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp; rw [he_c 1 0]; omega
      | ⟨2, _⟩ => simp; rw [he_c 2 1, he_c 2 0, he_c 1 0]; omega
      | ⟨3, _⟩ => simp; rw [he_c 3 1, he_c 3 2, he_c 3 0, he_c 1 0, he_c 2 0]; omega
      | ⟨4, _⟩ => simp; rw [he_c 4 1, he_c 4 2, he_c 4 3, he_c 4 0, he_c 1 0, he_c 2 0, he_c 3 0]; omega
      | ⟨5, _⟩ => simp; rw [he_c 5 1, he_c 5 2, he_c 5 3, he_c 5 4, he_c 5 0, he_c 1 0, he_c 2 0, he_c 3 0, he_c 4 0]; omega
    have hg'_S3 : sumLevel 6 3 (fun x => boolToInt (g' x)) = 15 := by
      have h6c' := deg3_level_id_6c hg'_deg
      have h0' : sumLevel 6 0 (fun x => boolToInt (g' x)) = 0 := by
        rw [sumLevel_zero_eq_eval]; simp [hg'_0, boolToInt]
      have h1' : sumLevel 6 1 (fun x => boolToInt (g' x)) = 0 := by
        have := sumLevel_one_eq_of_eq 6 (fun x => boolToInt (g' x)) 0 (fun j => by simp [hg'_1 j, boolToInt]); omega
      have h6' : sumLevel 6 6 (fun x => boolToInt (g' x)) = 0 := by
        rw [sumLevel6_6_expand]; exact hS6_exp.symm.trans hS6_0
      omega
    exact deg3_u6_s2_5_v0_zero hg'_deg hg'_0 hg'_1 hg'_no hg'_S2 hg'_S3 hg'_S4 hg'_b0 hg'_hd

/-! ## Section 3: Zero-Search Proof of `|S| = 5, |U| = 4` (`deg3_n9_case_S5_U4_canonical`) -/

/-- On a 6-variable degree <= 3 Boolean function with `h(0) = 0` and `h(e_i) = 1` for all `i`,
    every weight-2 vector has `h(pairVec 6 i j) = 1`. -/
theorem deg3_sens6_weight2_one {h : (Fin 6 -> Bool) -> Bool}
    (hh : BoolHasDegLe 3 h)
    (hh0 : h (fun _ => false) = false)
    (hh1 : ∀ i : Fin 6, h (unitVec 6 i) = true) :
    ∀ i j : Fin 6, i ≠ j -> h (pairVec 6 i j) = true := by
  let r := fun x => boolToInt (h x)
  have hbi : ∀ x : Bool, 0 ≤ boolToInt x ∧ boolToInt x ≤ 1 := fun x => by cases x <;> simp [boolToInt]
  have hS0 : sumLevel 6 0 r = 0 := by
    rw [sumLevel_zero_eq_eval]; simp [r, hh0, boolToInt]
  have hS1 : sumLevel 6 1 r = 6 := by
    have := sumLevel_one_eq_of_eq 6 r 1 (fun j => by simp [r, hh1 j, boolToInt]); omega
  have h6a : 15 * sumLevel 6 0 r - 8 * sumLevel 6 1 r + 3 * sumLevel 6 2 r - sumLevel 6 4 r + 3 * sumLevel 6 6 r = 0 :=
    deg3_level_id_6a hh
  have hS2_le : sumLevel 6 2 r ≤ 15 := sumLevel_le_binom 6 2 r (fun x _ => (hbi (h x)).2)
  have hS4_ge : 0 ≤ sumLevel 6 4 r := sumLevel_nonneg 6 4 r (fun x _ => (hbi (h x)).1)
  have hS6_le : sumLevel 6 6 r ≤ 1 := sumLevel_le_binom 6 6 r (fun x _ => (hbi (h x)).2)
  have hS2_15 : sumLevel 6 2 r = 15 := by omega
  have hall := eq_one_of_sumLevel_eq_binom 6 2 r (fun x _ => (hbi (h x)).2) hS2_15
  intro i j hij
  have hw : weight 6 (pairVec 6 i j) = 2 := by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨5,_⟩ => exact absurd rfl hij
    | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩ | ⟨0,_⟩, ⟨5,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩ | ⟨1,_⟩, ⟨5,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩ | ⟨2,_⟩, ⟨5,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨4,_⟩ | ⟨3,_⟩, ⟨5,_⟩
    | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨5,_⟩
    | ⟨5,_⟩, ⟨0,_⟩ | ⟨5,_⟩, ⟨1,_⟩ | ⟨5,_⟩, ⟨2,_⟩ | ⟨5,_⟩, ⟨3,_⟩ | ⟨5,_⟩, ⟨4,_⟩ => rfl
  have h1 := hall (pairVec 6 i j) hw
  cases hv : h (pairVec 6 i j) <;> simp [r, hv, boolToInt] at h1 ⊢

/-- Helper: concrete `Fin 4` restriction of a `Fin 9` Boolean function satisfies `deg3_alt_sum_4`. -/
theorem deg3_alt_sum_4_sub9 {f : (Fin 9 -> Bool) -> Bool} (hf : BoolHasDegLe 3 f)
    (c0 c1 c2 c3 : Fin 9) :
    let r := fun x => boolToInt (f x)
    let sub : (Fin 4 -> Bool) -> Fin 9 -> Bool := fun y k =>
      if k = c0 then y ⟨0, by omega⟩
      else if k = c1 then y ⟨1, by omega⟩
      else if k = c2 then y ⟨2, by omega⟩
      else if k = c3 then y ⟨3, by omega⟩
      else false
    r (sub (vec4 false false false false))
    - (r (sub (vec4 false false false true)) + r (sub (vec4 false false true false)) +
       r (sub (vec4 false true false false)) + r (sub (vec4 true false false false)))
    + (r (sub (vec4 false false true true)) + r (sub (vec4 false true false true)) +
       r (sub (vec4 false true true false)) + r (sub (vec4 true false false true)) +
       r (sub (vec4 true false true false)) + r (sub (vec4 true true false false)))
    - (r (sub (vec4 false true true true)) + r (sub (vec4 true false true true)) +
       r (sub (vec4 true true false true)) + r (sub (vec4 true true true false)))
    + r (sub (vec4 true true true true)) = 0 := by
  let phi : Fin 9 -> SubstVal 4 := fun k =>
    if k = c0 then SubstVal.var ⟨0, by omega⟩
    else if k = c1 then SubstVal.var ⟨1, by omega⟩
    else if k = c2 then SubstVal.var ⟨2, by omega⟩
    else if k = c3 then SubstVal.var ⟨3, by omega⟩
    else SubstVal.constFalse
  have hdeg : HasDegLe 3 (fun y : Fin 4 -> Bool => boolToInt (f (fun k => evalSubstVal (phi k) y))) :=
    hasDegLe_subst phi hf
  have hid := deg3_alt_sum_4 hdeg
  rw [sumLevel4_alt_expand] at hid
  have hphi : ∀ y : Fin 4 -> Bool, (fun k => evalSubstVal (phi k) y) =
      (fun k =>
        if k = c0 then y ⟨0, by omega⟩
        else if k = c1 then y ⟨1, by omega⟩
        else if k = c2 then y ⟨2, by omega⟩
        else if k = c3 then y ⟨3, by omega⟩
        else false) := by
    intro y; funext k; dsimp only [phi]
    split; · rfl
    split; · rfl
    split; · rfl
    split <;> rfl
  simpa [hphi] using hid

/-- Theorem 1 edge-collapse forcing for `|S| = 5, |U| = 4` on `Fin 9`:
    if `a, b, c, d` are a permutation of `{5,6,7,8}` and `f(pairVec 9 a b) = true`, then:
    (1) `f(pairVec 9 c d) = false` (no disjoint edges),
    (2) `f(tripleVec 9 a b c) = true`, `f(tripleVec 9 a b d) = true`, `f(a∨b∨c∨d) = true`,
    (3) `f(pairVec 9 0 c) = true`, `f(pairVec 9 0 d) = true`, `f(tripleVec 9 0 c d) = true`,
    (4) `f(tripleVec 9 0 a b) = true`, `f(0∨a∨b∨c) = true`. -/
theorem deg3_n9_S5_U4_edge_forces {f : (Fin 9 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 9 0) = true) (hs1 : f (unitVec 9 1) = true) (hs2 : f (unitVec 9 2) = true)
    (hs3 : f (unitVec 9 3) = true) (hs4 : f (unitVec 9 4) = true)
    (a b c d : Fin 9)
    (ha : a.val ≥ 5) (hb : b.val ≥ 5) (hc : c.val ≥ 5) (hd : d.val ≥ 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heab : f (pairVec 9 a b) = true) :
    f (pairVec 9 c d) = false ∧
    f (tripleVec 9 a b c) = true ∧
    f (tripleVec 9 a b d) = true ∧
    f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true ∧
    f (pairVec 9 0 c) = true ∧
    f (pairVec 9 0 d) = true ∧
    f (tripleVec 9 0 c d) = true ∧
    f (tripleVec 9 0 a b) = true ∧
    f (fun k => decide (k = 0) || decide (k = a) || decide (k = b) || decide (k = c)) = true := by
  -- Collapse a and b into y 5, map c -> y 6, d -> y 7, and 0..4 -> y 0..4
  let phi : Fin 9 -> SubstVal 8 := fun k =>
    if hlt : k.val < 5 then SubstVal.var ⟨k.val, by omega⟩
    else if k = a || k = b then SubstVal.var ⟨5, by omega⟩
    else if k = c then SubstVal.var ⟨6, by omega⟩
    else SubstVal.var ⟨7, by omega⟩
  let f8 : (Fin 8 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hf8_deg : BoolHasDegLe 3 f8 := hasDegLe_subst phi hf
  have hphi_0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]
    split; · rfl
    split; · rfl
    split <;> rfl
  have hf8_0 : f8 (fun _ => false) = false := by dsimp only [f8]; rw [hphi_0]; exact hf0
  have hidx_inj : Function.Injective (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 8)) := by
    intro i j h; exact Fin.ext (by simpa using congrArg Fin.val h)
  have hsens8 : SensitiveCoords f8 (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩) := by
    intro i
    rw [hf8_0]
    dsimp only [f8]
    have hunit : ∀ (m : Fin 9) (hm : m.val < 5),
        (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨m.val, by omega⟩)) = unitVec 9 m := by
      intro m hm; funext k; dsimp only [phi]
      by_cases hlt : k.val < 5
      · simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, unitVec]
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : (⟨k.val, by omega⟩ : Fin 8) ≠ ⟨m.val, by omega⟩ := fun h => hkm (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hkm, hne]
      · have hkm : k ≠ m := fun h => hlt (by rw [h]; exact hm)
        simp only [hlt, ↓reduceDIte, unitVec, hkm, decide_false]
        split
        · simp only [evalSubstVal, flipBit]
          split
          · next he => have := congrArg Fin.val he; dsimp at this; omega
          · rfl
        · split
          · simp only [evalSubstVal, flipBit]
            split
            · next he => have := congrArg Fin.val he; dsimp at this; omega
            · rfl
          · simp only [evalSubstVal, flipBit]
            split
            · next he => have := congrArg Fin.val he; dsimp at this; omega
            · rfl
    match i with
    | ⟨0, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(0:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 0 (by decide), hs0]; decide
    | ⟨1, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(1:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 1 (by decide), hs1]; decide
    | ⟨2, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(2:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 2 (by decide), hs2]; decide
    | ⟨3, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(3:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 3 (by decide), hs3]; decide
    | ⟨4, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(4:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 4 (by decide), hs4]; decide
    | ⟨5, _⟩ =>
      have : (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨5, by omega⟩)) = pairVec 9 a b := by
        funext k; dsimp only [phi]
        by_cases hlt : k.val < 5
        · have hka : k ≠ a := fun h => by rw [h] at hlt; omega
          have hkb : k ≠ b := fun h => by rw [h] at hlt; omega
          simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, pairVec, hka, hkb, decide_false, Bool.or_self]
          split
          · next he => have := congrArg Fin.val he; dsimp at this; omega
          · rfl
        · by_cases hab' : k = a ∨ k = b
          · rcases hab' with rfl | rfl <;> simp [hlt, evalSubstVal, flipBit, pairVec]
          · have hka : k ≠ a := fun h => hab' (Or.inl h)
            have hkb : k ≠ b := fun h => hab' (Or.inr h)
            simp only [hlt, ↓reduceDIte, hka, hkb, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pairVec]
            split <;> rfl
      rw [this, heab]; decide
  have hiso := deg3_sensitivity6_isolation (fun _ => false) (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 8)) hf8_deg hidx_inj hsens8
  -- Helper: evaluate f8 on y with y 0 = b0, y 1..4 = false, y 5 = b5, y 6 = b6, y 7 = b7
  let mk8 : Bool -> Bool -> Bool -> Bool -> Fin 8 -> Bool := fun b0 b5 b6 b7 j =>
    match j with
    | ⟨0, _⟩ => b0 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 | _ => false
  have hiso_mk : ∀ b0 b5 b6 b7 : Bool, f8 (mk8 b0 b5 b6 b7) = f8 (mk8 b0 b5 false false) := by
    intro b0 b5 b6 b7
    apply hiso
    intro j; match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  -- Evaluate phi on mk8 b0 b5 b6 b7: every k >= 5 is one of a, b, c, d!
  have hge5_mem : ∀ k : Fin 9, k.val ≥ 5 -> k = a ∨ k = b ∨ k = c ∨ k = d := by
    intro k hk
    have hsum : a.val + b.val + c.val + d.val = 5 + 6 + 7 + 8 := by
      have ha8 : a.val ≤ 8 := by omega
      have hb8 : b.val ≤ 8 := by omega
      have hc8 : c.val ≤ 8 := by omega
      have hd8 : d.val ≤ 8 := by omega
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
      have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
      have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
      omega
    have hk8 : k.val ≤ 8 := by omega
    by_cases h1 : k.val = a.val
    · exact Or.inl (Fin.ext h1)
    · by_cases h2 : k.val = b.val
      · exact Or.inr (Or.inl (Fin.ext h2))
      · by_cases h3 : k.val = c.val
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        · by_cases h4 : k.val = d.val
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h4)))
          · exfalso
            have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
            have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
            have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
            have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
            have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
            have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
            omega
  have hmk_eval : ∀ b0 b5 b6 b7 : Bool,
      (fun k => evalSubstVal (phi k) (mk8 b0 b5 b6 b7)) =
      (fun k =>
        if k = 0 then b0
        else if k = a || k = b then b5
        else if k = c then b6
        else if k = d then b7
        else false) := by
    intro b0 b5 b6 b7; funext k; dsimp only [phi]
    by_cases hlt : k.val < 5
    · have hka : k ≠ a := fun h => by rw [h] at hlt; omega
      have hkb : k ≠ b := fun h => by rw [h] at hlt; omega
      have hkc : k ≠ c := fun h => by rw [h] at hlt; omega
      have hkd : k ≠ d := fun h => by rw [h] at hlt; omega
      simp only [hlt, ↓reduceDIte, evalSubstVal, hka, hkb, hkc, hkd, decide_false, Bool.or_self, ↓reduceIte]
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
    · have hk0 : k ≠ 0 := fun h => hlt (by rw [h]; decide)
      rcases hge5_mem k (by omega) with rfl | rfl | rfl | rfl
      · simp only [hlt, ↓reduceDIte, hk0, ↓reduceIte, decide_true, Bool.true_or]; rfl
      · simp only [hlt, ↓reduceDIte, hk0, ↓reduceIte, decide_true, Bool.or_true]; rfl
      · simp only [hlt, ↓reduceDIte, hk0, ↓reduceIte, Ne.symm hac, Ne.symm hbc, decide_false, Bool.or_self, Bool.false_eq_true]; rfl
      · simp only [hlt, ↓reduceDIte, hk0, ↓reduceIte, Ne.symm had, Ne.symm hbd, Ne.symm hcd, decide_false, Bool.or_self, Bool.false_eq_true]; rfl
  -- Clean helper to identify the vector evaluated by phi on mk8
  have h0a : (0:Fin 9) ≠ a := fun h => by rw [← h] at ha; omega
  have h0b : (0:Fin 9) ≠ b := fun h => by rw [← h] at hb; omega
  have h0c : (0:Fin 9) ≠ c := fun h => by rw [← h] at hc; omega
  have h0d : (0:Fin 9) ≠ d := fun h => by rw [← h] at hd; omega
  have hmk_eq : ∀ (b0 b5 b6 b7 : Bool) (target : Fin 9 -> Bool),
      target 0 = b0 -> target a = b5 -> target b = b5 -> target c = b6 -> target d = b7 ->
      (∀ k : Fin 9, k ≠ 0 -> k ≠ a -> k ≠ b -> k ≠ c -> k ≠ d -> target k = false) ->
      (fun k => evalSubstVal (phi k) (mk8 b0 b5 b6 b7)) = target := by
    intro b0 b5 b6 b7 target t0 ta tb tc td tother
    rw [hmk_eval]; funext k
    by_cases h0 : k = 0; · subst h0; simp [t0]
    by_cases hka : k = a; · subst hka; simp [h0, ta]
    by_cases hkb : k = b; · subst hkb; simp [h0, tb]
    by_cases hkc : k = c; · subst hkc; simp [h0, hka, hkb, tc]
    by_cases hkd : k = d; · subst hkd; simp [h0, hka, hkb, hkc, td]
    simp [h0, hka, hkb, hkc, hkd, tother k h0 hka hkb hkc hkd]
  -- Base values of f8 (mk8 b0 b5 false false)
  have hf8_00 : f8 (mk8 false false false false) = false := by
    dsimp only [f8]; rw [hmk_eq false false false false (fun _ => false) rfl rfl rfl rfl rfl (fun _ _ _ _ _ _ => rfl)]; exact hf0
  have hf8_01 : f8 (mk8 false true false false) = true := by
    dsimp only [f8]
    rw [hmk_eq false true false false (pairVec 9 a b)
      (by simp [pairVec, h0a, h0b]) (by simp [pairVec]) (by simp [pairVec])
      (by simp [pairVec, Ne.symm hac, Ne.symm hbc]) (by simp [pairVec, Ne.symm had, Ne.symm hbd])
      (fun k _ h1 h2 _ _ => by simp [pairVec, h1, h2])]
    exact heab
  have hf8_10 : f8 (mk8 true false false false) = true := by
    dsimp only [f8]
    rw [hmk_eq true false false false (unitVec 9 0)
      (by simp [unitVec]) (by simp [unitVec, Ne.symm h0a]) (by simp [unitVec, Ne.symm h0b])
      (by simp [unitVec, Ne.symm h0c]) (by simp [unitVec, Ne.symm h0d])
      (fun k h0 _ _ _ _ => by simp [unitVec, h0])]
    exact hs0
  -- Also f8 (mk8 true true false false) = true by deg3_sens6_weight2_one!
  have hf8_11 : f8 (mk8 true true false false) = true := by
    let psi : Fin 8 -> SubstVal 6 := fun j => if hlt : j.val < 6 then SubstVal.var ⟨j.val, hlt⟩ else SubstVal.constFalse
    let h6 : (Fin 6 -> Bool) -> Bool := fun y => f8 (fun j => evalSubstVal (psi j) y)
    have hh6_deg : BoolHasDegLe 3 h6 := hasDegLe_subst psi hf8_deg
    have hh6_0 : h6 (fun _ => false) = false := by
      have : (fun j : Fin 8 => evalSubstVal (psi j) (fun _ => false)) = (fun _ => false) := by
        funext j; dsimp only [psi]; split <;> rfl
      dsimp only [h6]; rw [this]; exact hf8_0
    have hh6_1 : ∀ i : Fin 6, h6 (unitVec 6 i) = true := by
      intro i
      have hsi := hsens8 i
      rw [hf8_0] at hsi
      have heq : (fun j : Fin 8 => evalSubstVal (psi j) (unitVec 6 i)) =
          flipBit (fun _ => false) ⟨i.val, by omega⟩ := by
        funext j; dsimp only [psi, unitVec, flipBit]
        by_cases hlt : j.val < 6
        · simp [hlt, evalSubstVal, unitVec, Fin.ext_iff]
        · have hne : j ≠ ⟨i.val, by omega⟩ := fun h => hlt (by rw [h]; exact i.isLt)
          simp [hlt, hne]; rfl
      dsimp only [h6]; rw [heq]
      cases hv : f8 (flipBit (fun _ => false) ⟨i.val, by omega⟩) <;> simp [hv] at hsi ⊢
    have hw2 := deg3_sens6_weight2_one hh6_deg hh6_0 hh6_1 0 5 (by decide)
    have heq : (fun j : Fin 8 => evalSubstVal (psi j) (pairVec 6 0 5)) = mk8 true true false false := by
      funext j; match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
    dsimp only [h6] at hw2; rw [heq] at hw2; exact hw2
  -- Extract all 9 conclusions from hiso_mk + hf8_00/01/10/11!
  have h1 : f (pairVec 9 c d) = false := by
    have h := hiso_mk false false true true; rw [hf8_00] at h; dsimp only [f8] at h
    rw [hmk_eq false false true true (pairVec 9 c d)
      (by simp [pairVec, h0c, h0d]) (by simp [pairVec, hac, had]) (by simp [pairVec, hbc, hbd])
      (by simp [pairVec]) (by simp [pairVec]) (fun k _ _ _ h1 h2 => by simp [pairVec, h1, h2])] at h
    exact h
  have h2 : f (tripleVec 9 a b c) = true := by
    have h := hiso_mk false true true false; rw [hf8_01] at h; dsimp only [f8] at h
    rw [hmk_eq false true true false (tripleVec 9 a b c)
      (by simp [tripleVec, h0a, h0b, h0c]) (by simp [tripleVec]) (by simp [tripleVec])
      (by simp [tripleVec]) (by simp [tripleVec, Ne.symm had, Ne.symm hbd, Ne.symm hcd])
      (fun k _ h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])] at h
    exact h
  have h3 : f (tripleVec 9 a b d) = true := by
    have h := hiso_mk false true false true; rw [hf8_01] at h; dsimp only [f8] at h
    rw [hmk_eq false true false true (tripleVec 9 a b d)
      (by simp [tripleVec, h0a, h0b, h0d]) (by simp [tripleVec]) (by simp [tripleVec])
      (by simp [tripleVec, Ne.symm hac, Ne.symm hbc, hcd]) (by simp [tripleVec])
      (fun k _ h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3])] at h
    exact h
  have h4 : f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true := by
    have h := hiso_mk false true true true; rw [hf8_01] at h; dsimp only [f8] at h
    rw [hmk_eq false true true true (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d))
      (by simp [h0a, h0b, h0c, h0d]) (by simp) (by simp) (by simp) (by simp)
      (fun k _ h1 h2 h3 h4 => by simp [h1, h2, h3, h4])] at h
    exact h
  have h5 : f (pairVec 9 0 c) = true := by
    have h := hiso_mk true false true false; rw [hf8_10] at h; dsimp only [f8] at h
    rw [hmk_eq true false true false (pairVec 9 0 c)
      (by simp [pairVec]) (by simp [pairVec, Ne.symm h0a, hac]) (by simp [pairVec, Ne.symm h0b, hbc])
      (by simp [pairVec]) (by simp [pairVec, Ne.symm h0d, Ne.symm hcd])
      (fun k h0 _ _ h3 _ => by simp [pairVec, h0, h3])] at h
    exact h
  have h6 : f (pairVec 9 0 d) = true := by
    have h := hiso_mk true false false true; rw [hf8_10] at h; dsimp only [f8] at h
    rw [hmk_eq true false false true (pairVec 9 0 d)
      (by simp [pairVec]) (by simp [pairVec, Ne.symm h0a, had]) (by simp [pairVec, Ne.symm h0b, hbd])
      (by simp [pairVec, Ne.symm h0c, hcd]) (by simp [pairVec])
      (fun k h0 _ _ _ h4 => by simp [pairVec, h0, h4])] at h
    exact h
  have h7 : f (tripleVec 9 0 c d) = true := by
    have h := hiso_mk true false true true; rw [hf8_10] at h; dsimp only [f8] at h
    rw [hmk_eq true false true true (tripleVec 9 0 c d)
      (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0a, hac, had]) (by simp [tripleVec, Ne.symm h0b, hbc, hbd])
      (by simp [tripleVec]) (by simp [tripleVec])
      (fun k h0 _ _ h3 h4 => by simp [tripleVec, h0, h3, h4])] at h
    exact h
  have h8 : f (tripleVec 9 0 a b) = true := by
    have h := hf8_11; dsimp only [f8] at h
    rw [hmk_eq true true false false (tripleVec 9 0 a b)
      (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec])
      (by simp [tripleVec, Ne.symm h0c, Ne.symm hac, Ne.symm hbc]) (by simp [tripleVec, Ne.symm h0d, Ne.symm had, Ne.symm hbd])
      (fun k h0 h1 h2 _ _ => by simp [tripleVec, h0, h1, h2])] at h
    exact h
  have h9 : f (fun k => decide (k = 0) || decide (k = a) || decide (k = b) || decide (k = c)) = true := by
    have h := hiso_mk true true true false; rw [hf8_11] at h; dsimp only [f8] at h
    rw [hmk_eq true true true false (fun k => decide (k = 0) || decide (k = a) || decide (k = b) || decide (k = c))
      (by simp) (by simp) (by simp) (by simp) (by simp [Ne.symm h0d, Ne.symm had, Ne.symm hbd, Ne.symm hcd])
      (fun k h0 h1 h2 h3 _ => by simp [h0, h1, h2, h3])] at h
    exact h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Canonical `|S| = 5, |U| = 4` theorem on `Fin 9`: impossible to have no all-zero triple in `{5,6,7,8}`. -/
theorem deg3_n9_case_S5_U4_canonical {f : (Fin 9 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 9 0) = true) (hs1 : f (unitVec 9 1) = true) (hs2 : f (unitVec 9 2) = true)
    (hs3 : f (unitVec 9 3) = true) (hs4 : f (unitVec 9 4) = true)
    (hu5 : f (unitVec 9 5) = false) (hu6 : f (unitVec 9 6) = false)
    (hu7 : f (unitVec 9 7) = false) (hu8 : f (unitVec 9 8) = false)
    (hno : ∀ a b c : Fin 9, a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 ->
      a ≠ b -> a ≠ c -> b ≠ c ->
      f (pairVec 9 a b) = true ∨ f (pairVec 9 a c) = true ∨
      f (pairVec 9 b c) = true ∨ f (tripleVec 9 a b c) = true) :
    False := by
  let r := fun x => boolToInt (f x)
  have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
  -- Helper: triangle {a,b,c} ⊆ {5,6,7,8} (with 4th vertex d) is impossible via deg3_alt_sum_4_sub9 on (0, a, b, c)
  have htri_contra : ∀ (a b c d : Fin 9),
      a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 -> d.val ≥ 5 ->
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      f (pairVec 9 a b) = true -> f (pairVec 9 a c) = true -> f (pairVec 9 b c) = true ->
      False := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd heab heac hebc
    have hf_ab := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a b c d ha hb hc hd hab hac had hbc hbd hcd heab
    have hf_ac := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a c b d ha hc hb hd hac hab had (Ne.symm hbc) hcd hbd heac
    have hf_bc := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 b c a d hb hc ha hd hbc (Ne.symm hab) hbd (Ne.symm hac) hcd had hebc
    have halt := deg3_alt_sum_4_sub9 hf 0 a b c
    let sub : (Fin 4 -> Bool) -> Fin 9 -> Bool := fun y k =>
      if k = 0 then y ⟨0, by omega⟩
      else if k = a then y ⟨1, by omega⟩
      else if k = b then y ⟨2, by omega⟩
      else if k = c then y ⟨3, by omega⟩
      else false
    have h0a : (0:Fin 9) ≠ a := fun h => by rw [← h] at ha; omega
    have h0b : (0:Fin 9) ≠ b := fun h => by rw [← h] at hb; omega
    have h0c : (0:Fin 9) ≠ c := fun h => by rw [← h] at hc; omega
    have hvec : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 9 -> Bool),
        target 0 = b0 -> target a = b1 -> target b = b2 -> target c = b3 ->
        (∀ k : Fin 9, k ≠ 0 -> k ≠ a -> k ≠ b -> k ≠ c -> target k = false) ->
        sub (vec4 b0 b1 b2 b3) = target := by
      intro b0 b1 b2 b3 target t0 ta tb tc tother
      funext k; dsimp only [sub, vec4, consVec]
      by_cases h0 : k = 0
      · subst h0; simp only [↓reduceIte, t0]; rfl
      · by_cases h1 : k = a
        · subst h1; simp only [h0, ↓reduceIte, ta]; rfl
        · by_cases h2 : k = b
          · subst h2; simp only [h0, h1, ↓reduceIte, tb]; rfl
          · by_cases h3 : k = c
            · subst h3; simp only [h0, h1, h2, ↓reduceIte, tc]; rfl
            · simp only [h0, h1, h2, h3, ↓reduceIte, tother k h0 h1 h2 h3]
    have hu_of : ∀ x : Fin 9, x.val ≥ 5 -> f (unitVec 9 x) = false := by
      intro x hx; match x with
      | ⟨5,_⟩ => exact hu5 | ⟨6,_⟩ => exact hu6 | ⟨7,_⟩ => exact hu7 | ⟨8,_⟩ => exact hu8
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => dsimp at hx; omega
    have h0000 : sub (vec4 false false false false) = (fun _ => false) :=
      hvec _ _ _ _ _ rfl rfl rfl rfl (fun _ _ _ _ _ => rfl)
    have h0001 : sub (vec4 false false false true) = unitVec 9 c :=
      hvec _ _ _ _ _ (by simp [unitVec, h0c]) (by simp [unitVec, hac]) (by simp [unitVec, hbc]) (by simp [unitVec])
        (fun k _ _ _ hk => by simp [unitVec, hk])
    have h0010 : sub (vec4 false false true false) = unitVec 9 b :=
      hvec _ _ _ _ _ (by simp [unitVec, h0b]) (by simp [unitVec, hab]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hbc])
        (fun k _ _ hk _ => by simp [unitVec, hk])
    have h0100 : sub (vec4 false true false false) = unitVec 9 a :=
      hvec _ _ _ _ _ (by simp [unitVec, h0a]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hab]) (by simp [unitVec, Ne.symm hac])
        (fun k _ hk _ _ => by simp [unitVec, hk])
    have h1000 : sub (vec4 true false false false) = unitVec 9 0 :=
      hvec _ _ _ _ _ (by simp [unitVec]) (by simp [unitVec, Ne.symm h0a]) (by simp [unitVec, Ne.symm h0b]) (by simp [unitVec, Ne.symm h0c])
        (fun k hk _ _ _ => by simp [unitVec, hk])
    have h0011 : sub (vec4 false false true true) = pairVec 9 b c :=
      hvec _ _ _ _ _ (by simp [pairVec, h0b, h0c]) (by simp [pairVec, hab, hac]) (by simp [pairVec]) (by simp [pairVec])
        (fun k _ _ h1 h2 => by simp [pairVec, h1, h2])
    have h0101 : sub (vec4 false true false true) = pairVec 9 a c :=
      hvec _ _ _ _ _ (by simp [pairVec, h0a, h0c]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hab, hbc]) (by simp [pairVec])
        (fun k _ h1 _ h2 => by simp [pairVec, h1, h2])
    have h0110 : sub (vec4 false true true false) = pairVec 9 a b :=
      hvec _ _ _ _ _ (by simp [pairVec, h0a, h0b]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hac, Ne.symm hbc])
        (fun k _ h1 h2 _ => by simp [pairVec, h1, h2])
    have h1001 : sub (vec4 true false false true) = pairVec 9 0 c :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm h0a, hac]) (by simp [pairVec, Ne.symm h0b, hbc]) (by simp [pairVec])
        (fun k h1 _ _ h2 => by simp [pairVec, h1, h2])
    have h1010 : sub (vec4 true false true false) = pairVec 9 0 b :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm h0a, hab]) (by simp [pairVec]) (by simp [pairVec, Ne.symm h0c, Ne.symm hbc])
        (fun k h1 _ h2 _ => by simp [pairVec, h1, h2])
    have h1100 : sub (vec4 true true false false) = pairVec 9 0 a :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm h0b, Ne.symm hab]) (by simp [pairVec, Ne.symm h0c, Ne.symm hac])
        (fun k h1 h2 _ _ => by simp [pairVec, h1, h2])
    have h0111 : sub (vec4 false true true true) = tripleVec 9 a b c :=
      hvec _ _ _ _ _ (by simp [tripleVec, h0a, h0b, h0c]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec])
        (fun k _ h1 h2 h3 => by simp [tripleVec, h1, h2, h3])
    have h1011 : sub (vec4 true false true true) = tripleVec 9 0 b c :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0a, hab, hac]) (by simp [tripleVec]) (by simp [tripleVec])
        (fun k h1 _ h2 h3 => by simp [tripleVec, h1, h2, h3])
    have h1101 : sub (vec4 true true false true) = tripleVec 9 0 a c :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0b, Ne.symm hab, hbc]) (by simp [tripleVec])
        (fun k h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3])
    have h1110 : sub (vec4 true true true false) = tripleVec 9 0 a b :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0c, Ne.symm hac, Ne.symm hbc])
        (fun k h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])
    have h1111 : sub (vec4 true true true true) = (fun k => decide (k = 0) || decide (k = a) || decide (k = b) || decide (k = c)) :=
      hvec _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (fun k h0 h1 h2 h3 => by simp [h0, h1, h2, h3])
    dsimp only at halt
    change r (sub (vec4 false false false false))
      - (r (sub (vec4 false false false true)) + r (sub (vec4 false false true false)) +
         r (sub (vec4 false true false false)) + r (sub (vec4 true false false false)))
      + (r (sub (vec4 false false true true)) + r (sub (vec4 false true false true)) +
         r (sub (vec4 false true true false)) + r (sub (vec4 true false false true)) +
         r (sub (vec4 true false true false)) + r (sub (vec4 true true false false)))
      - (r (sub (vec4 false true true true)) + r (sub (vec4 true false true true)) +
         r (sub (vec4 true true false true)) + r (sub (vec4 true true true false)))
      + r (sub (vec4 true true true true)) = 0 at halt
    rw [h0000, h0001, h0010, h0100, h1000, h0011, h0101, h0110, h1001, h1010, h1100,
        h0111, h1011, h1101, h1110, h1111] at halt
    dsimp only [r] at halt
    rw [hf0, hu_of c hc, hu_of b hb, hu_of a ha, hs0,
        hebc, heac, heab, hf_ab.2.2.2.2.1, hf_ac.2.2.2.2.1, hf_bc.2.2.2.2.1,
        hf_ab.2.1, hf_bc.2.2.2.2.2.2.2.1, hf_ac.2.2.2.2.2.2.2.1, hf_ab.2.2.2.2.2.2.2.1,
        hf_ab.2.2.2.2.2.2.2.2] at halt
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbt] at halt
    omega
  -- Helper: star centered at `a` with edges `{a,b}, {a,c}, {a,d}` is impossible via deg3_alt_sum_4_sub9 on (0, b, c, d)
  have hstar_contra : ∀ (a b c d : Fin 9),
      a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 -> d.val ≥ 5 ->
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      f (pairVec 9 a b) = true -> f (pairVec 9 a c) = true -> f (pairVec 9 a d) = true ->
      False := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd heab heac head
    have hf_ab := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a b c d ha hb hc hd hab hac had hbc hbd hcd heab
    have hf_ac := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a c b d ha hc hb hd hac hab had (Ne.symm hbc) hcd hbd heac
    have hf_ad := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a d b c ha hd hb hc had hab hac (Ne.symm hbd) (Ne.symm hcd) hbc head
    -- No disjoint edges => pairVec b c, b d, c d are all false
    have hebc : f (pairVec 9 b c) = false := hf_ad.1
    have hebd : f (pairVec 9 b d) = false := hf_ac.1
    have hecd : f (pairVec 9 c d) = false := hf_ab.1
    -- From hno on b, c, d: tripleVec b c d = true!
    have htbcd : f (tripleVec 9 b c d) = true := by
      rcases hno b c d hb hc hd hbc hbd hcd with h | h | h | h
      · rw [hebc] at h; exact absurd h (by decide)
      · rw [hebd] at h; exact absurd h (by decide)
      · rw [hecd] at h; exact absurd h (by decide)
      · exact h
    -- Apply deg3_alt_sum_4_sub9 on (0, b, c, d)
    have halt := deg3_alt_sum_4_sub9 hf 0 b c d
    let sub : (Fin 4 -> Bool) -> Fin 9 -> Bool := fun y k =>
      if k = 0 then y ⟨0, by omega⟩
      else if k = b then y ⟨1, by omega⟩
      else if k = c then y ⟨2, by omega⟩
      else if k = d then y ⟨3, by omega⟩
      else false
    have h0b : (0:Fin 9) ≠ b := fun h => by rw [← h] at hb; omega
    have h0c : (0:Fin 9) ≠ c := fun h => by rw [← h] at hc; omega
    have h0d : (0:Fin 9) ≠ d := fun h => by rw [← h] at hd; omega
    have hvec : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 9 -> Bool),
        target 0 = b0 -> target b = b1 -> target c = b2 -> target d = b3 ->
        (∀ k : Fin 9, k ≠ 0 -> k ≠ b -> k ≠ c -> k ≠ d -> target k = false) ->
        sub (vec4 b0 b1 b2 b3) = target := by
      intro b0 b1 b2 b3 target t0 tb tc td tother
      funext k; dsimp only [sub, vec4, consVec]
      by_cases h0 : k = 0
      · subst h0; simp only [↓reduceIte, t0]; rfl
      · by_cases h1 : k = b
        · subst h1; simp only [h0, ↓reduceIte, tb]; rfl
        · by_cases h2 : k = c
          · subst h2; simp only [h0, h1, ↓reduceIte, tc]; rfl
          · by_cases h3 : k = d
            · subst h3; simp only [h0, h1, h2, ↓reduceIte, td]; rfl
            · simp only [h0, h1, h2, h3, ↓reduceIte, tother k h0 h1 h2 h3]
    have hu_of : ∀ x : Fin 9, x.val ≥ 5 -> f (unitVec 9 x) = false := by
      intro x hx; match x with
      | ⟨5,_⟩ => exact hu5 | ⟨6,_⟩ => exact hu6 | ⟨7,_⟩ => exact hu7 | ⟨8,_⟩ => exact hu8
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => dsimp at hx; omega
    have h0000 : sub (vec4 false false false false) = (fun _ => false) :=
      hvec _ _ _ _ _ rfl rfl rfl rfl (fun _ _ _ _ _ => rfl)
    have h0001 : sub (vec4 false false false true) = unitVec 9 d :=
      hvec _ _ _ _ _ (by simp [unitVec, h0d]) (by simp [unitVec, hbd]) (by simp [unitVec, hcd]) (by simp [unitVec])
        (fun k _ _ _ hk => by simp [unitVec, hk])
    have h0010 : sub (vec4 false false true false) = unitVec 9 c :=
      hvec _ _ _ _ _ (by simp [unitVec, h0c]) (by simp [unitVec, hbc]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hcd])
        (fun k _ _ hk _ => by simp [unitVec, hk])
    have h0100 : sub (vec4 false true false false) = unitVec 9 b :=
      hvec _ _ _ _ _ (by simp [unitVec, h0b]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hbc]) (by simp [unitVec, Ne.symm hbd])
        (fun k _ hk _ _ => by simp [unitVec, hk])
    have h1000 : sub (vec4 true false false false) = unitVec 9 0 :=
      hvec _ _ _ _ _ (by simp [unitVec]) (by simp [unitVec, Ne.symm h0b]) (by simp [unitVec, Ne.symm h0c]) (by simp [unitVec, Ne.symm h0d])
        (fun k hk _ _ _ => by simp [unitVec, hk])
    have h0011 : sub (vec4 false false true true) = pairVec 9 c d :=
      hvec _ _ _ _ _ (by simp [pairVec, h0c, h0d]) (by simp [pairVec, hbc, hbd]) (by simp [pairVec]) (by simp [pairVec])
        (fun k _ _ h1 h2 => by simp [pairVec, h1, h2])
    have h0101 : sub (vec4 false true false true) = pairVec 9 b d :=
      hvec _ _ _ _ _ (by simp [pairVec, h0b, h0d]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hbc, hcd]) (by simp [pairVec])
        (fun k _ h1 _ h2 => by simp [pairVec, h1, h2])
    have h0110 : sub (vec4 false true true false) = pairVec 9 b c :=
      hvec _ _ _ _ _ (by simp [pairVec, h0b, h0c]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hbd, Ne.symm hcd])
        (fun k _ h1 h2 _ => by simp [pairVec, h1, h2])
    have h1001 : sub (vec4 true false false true) = pairVec 9 0 d :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm h0b, hbd]) (by simp [pairVec, Ne.symm h0c, hcd]) (by simp [pairVec])
        (fun k h1 _ _ h2 => by simp [pairVec, h1, h2])
    have h1010 : sub (vec4 true false true false) = pairVec 9 0 c :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec, Ne.symm h0b, hbc]) (by simp [pairVec]) (by simp [pairVec, Ne.symm h0d, Ne.symm hcd])
        (fun k h1 _ h2 _ => by simp [pairVec, h1, h2])
    have h1100 : sub (vec4 true true false false) = pairVec 9 0 b :=
      hvec _ _ _ _ _ (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm h0c, Ne.symm hbc]) (by simp [pairVec, Ne.symm h0d, Ne.symm hbd])
        (fun k h1 h2 _ _ => by simp [pairVec, h1, h2])
    have h0111 : sub (vec4 false true true true) = tripleVec 9 b c d :=
      hvec _ _ _ _ _ (by simp [tripleVec, h0b, h0c, h0d]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec])
        (fun k _ h1 h2 h3 => by simp [tripleVec, h1, h2, h3])
    have h1011 : sub (vec4 true false true true) = tripleVec 9 0 c d :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0b, hbc, hbd]) (by simp [tripleVec]) (by simp [tripleVec])
        (fun k h1 _ h2 h3 => by simp [tripleVec, h1, h2, h3])
    have h1101 : sub (vec4 true true false true) = tripleVec 9 0 b d :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0c, Ne.symm hbc, hcd]) (by simp [tripleVec])
        (fun k h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3])
    have h1110 : sub (vec4 true true true false) = tripleVec 9 0 b c :=
      hvec _ _ _ _ _ (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm h0d, Ne.symm hbd, Ne.symm hcd])
        (fun k h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])
    have h1111_b := hbi (f (sub (vec4 true true true true)))
    dsimp only at halt
    change r (sub (vec4 false false false false))
      - (r (sub (vec4 false false false true)) + r (sub (vec4 false false true false)) +
         r (sub (vec4 false true false false)) + r (sub (vec4 true false false false)))
      + (r (sub (vec4 false false true true)) + r (sub (vec4 false true false true)) +
         r (sub (vec4 false true true false)) + r (sub (vec4 true false false true)) +
         r (sub (vec4 true false true false)) + r (sub (vec4 true true false false)))
      - (r (sub (vec4 false true true true)) + r (sub (vec4 true false true true)) +
         r (sub (vec4 true true false true)) + r (sub (vec4 true true true false)))
      + r (sub (vec4 true true true true)) = 0 at halt
    rw [h0000, h0001, h0010, h0100, h1000, h0011, h0101, h0110, h1001, h1010, h1100,
        h0111, h1011, h1101, h1110] at halt
    dsimp only [r] at halt
    rw [hf0, hu_of d hd, hu_of c hc, hu_of b hb, hs0,
        hecd, hebd, hebc, hf_ab.2.2.2.2.2.1, hf_ab.2.2.2.2.1, hf_ac.2.2.2.2.1,
        htbcd, hf_ab.2.2.2.2.2.2.1, hf_ac.2.2.2.2.2.2.1, hf_ad.2.2.2.2.2.2.1] at halt
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbt] at halt
    omega
  -- Now inspect the 6 edges on {5,6,7,8} via deg3_alt_sum_4_sub9 on (5, 6, 7, 8)
  have haltU := deg3_alt_sum_4_sub9 hf 5 6 7 8
  let subU : (Fin 4 -> Bool) -> Fin 9 -> Bool := fun y k =>
    if k = 5 then y ⟨0, by omega⟩
    else if k = 6 then y ⟨1, by omega⟩
    else if k = 7 then y ⟨2, by omega⟩
    else if k = 8 then y ⟨3, by omega⟩
    else false
  have heqU : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 9 -> Bool),
      (∀ k : Fin 9, subU (vec4 b0 b1 b2 b3) k = target k) ->
      subU (vec4 b0 b1 b2 b3) = target := fun _ _ _ _ _ h => funext h
  have fin9_rfl : ∀ {P : Fin 9 -> Prop}, P 0 -> P 1 -> P 2 -> P 3 -> P 4 -> P 5 -> P 6 -> P 7 -> P 8 -> ∀ k : Fin 9, P k :=
    fun h0 h1 h2 h3 h4 h5 h6 h7 h8 k => match k with
      | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3 | ⟨4,_⟩=>h4 | ⟨5,_⟩=>h5 | ⟨6,_⟩=>h6 | ⟨7,_⟩=>h7 | ⟨8,_⟩=>h8
  have hU_0000 : subU (vec4 false false false false) = (fun _ => false) := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0001 : subU (vec4 false false false true) = unitVec 9 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0010 : subU (vec4 false false true false) = unitVec 9 7 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0100 : subU (vec4 false true false false) = unitVec 9 6 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1000 : subU (vec4 true false false false) = unitVec 9 5 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0011 : subU (vec4 false false true true) = pairVec 9 7 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0101 : subU (vec4 false true false true) = pairVec 9 6 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0110 : subU (vec4 false true true false) = pairVec 9 6 7 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1001 : subU (vec4 true false false true) = pairVec 9 5 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1010 : subU (vec4 true false true false) = pairVec 9 5 7 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1100 : subU (vec4 true true false false) = pairVec 9 5 6 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_0111 : subU (vec4 false true true true) = tripleVec 9 6 7 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1011 : subU (vec4 true false true true) = tripleVec 9 5 7 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1101 : subU (vec4 true true false true) = tripleVec 9 5 6 8 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hU_1110 : subU (vec4 true true true false) = tripleVec 9 5 6 7 := heqU _ _ _ _ _ (fin9_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  dsimp only at haltU
  change r (subU (vec4 false false false false))
    - (r (subU (vec4 false false false true)) + r (subU (vec4 false false true false)) +
       r (subU (vec4 false true false false)) + r (subU (vec4 true false false false)))
    + (r (subU (vec4 false false true true)) + r (subU (vec4 false true false true)) +
       r (subU (vec4 false true true false)) + r (subU (vec4 true false false true)) +
       r (subU (vec4 true false true false)) + r (subU (vec4 true true false false)))
    - (r (subU (vec4 false true true true)) + r (subU (vec4 true false true true)) +
       r (subU (vec4 true true false true)) + r (subU (vec4 true true true false)))
    + r (subU (vec4 true true true true)) = 0 at haltU
  rw [hU_0000, hU_0001, hU_0010, hU_0100, hU_1000, hU_0011, hU_0101, hU_0110, hU_1001, hU_1010, hU_1100,
      hU_0111, hU_1011, hU_1101, hU_1110] at haltU
  dsimp only [r] at haltU
  rw [hf0, hu8, hu7, hu6, hu5] at haltU
  have hbf : boolToInt false = 0 := rfl
  have hbt : boolToInt true = 1 := rfl
  simp only [hbf] at haltU
  -- Case split on the 6 edges (only 2^6 = 64 combinations, pruned immediately by no-disjoint-edges!)
  have hnd_56_78 : ¬(f (pairVec 9 5 6) = true ∧ f (pairVec 9 7 8) = true) := fun ⟨h1, h2⟩ => by
    have := (deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1).1
    rw [h2] at this; exact absurd this (by decide)
  have hnd_57_68 : ¬(f (pairVec 9 5 7) = true ∧ f (pairVec 9 6 8) = true) := fun ⟨h1, h2⟩ => by
    have := (deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 7 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1).1
    rw [h2] at this; exact absurd this (by decide)
  have hnd_58_67 : ¬(f (pairVec 9 5 8) = true ∧ f (pairVec 9 6 7) = true) := fun ⟨h1, h2⟩ => by
    have := (deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 8 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1).1
    rw [h2] at this; exact absurd this (by decide)
  have ht_ge : ∀ a b c : Fin 9, a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 -> a ≠ b -> a ≠ c -> b ≠ c ->
      f (pairVec 9 a b) = false -> f (pairVec 9 a c) = false -> f (pairVec 9 b c) = false ->
      f (tripleVec 9 a b c) = true := by
    intro a b c ha hb hc hab hac hbc h1 h2 h3
    rcases hno a b c ha hb hc hab hac hbc with h | h | h | h
    · rw [h1] at h; exact absurd h (by decide)
    · rw [h2] at h; exact absurd h (by decide)
    · rw [h3] at h; exact absurd h (by decide)
    · exact h
  have hsubU_all : ∀ a b c d : Fin 9, a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 -> d.val ≥ 5 ->
      a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
      f (pairVec 9 a b) = true -> f (subU (vec4 true true true true)) = true := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd heab
    have hf4 := (deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 a b c d ha hb hc hd hab hac had hbc hbd hcd heab).2.2.2.1
    have heq : (fun k : Fin 9 => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) =
        subU (vec4 true true true true) := by
      funext k
      have hk_or : k.val ≥ 5 -> k = a ∨ k = b ∨ k = c ∨ k = d := by
        intro hk
        have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
        have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
        have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
        have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
        by_cases h1 : k.val = a.val; · exact Or.inl (Fin.ext h1)
        by_cases h2 : k.val = b.val; · exact Or.inr (Or.inl (Fin.ext h2))
        by_cases h3 : k.val = c.val; · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        by_cases h4 : k.val = d.val; · exact Or.inr (Or.inr (Or.inr (Fin.ext h4)))
        omega
      by_cases hlt : k.val < 5
      · have h1 : k ≠ a := fun h => by rw [h] at hlt; omega
        have h2 : k ≠ b := fun h => by rw [h] at hlt; omega
        have h3 : k ≠ c := fun h => by rw [h] at hlt; omega
        have h4 : k ≠ d := fun h => by rw [h] at hlt; omega
        have h5 : k ≠ 5 := fun h => by rw [h] at hlt; omega
        have h6 : k ≠ 6 := fun h => by rw [h] at hlt; omega
        have h7 : k ≠ 7 := fun h => by rw [h] at hlt; omega
        have h8 : k ≠ 8 := fun h => by rw [h] at hlt; omega
        simp [subU, vec4, consVec, h1, h2, h3, h4, h5, h6, h7, h8]
      · have hsubT : subU (vec4 true true true true) k = true := by
          match k with
          | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ => rfl
          | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => dsimp at hlt; omega
        rw [hsubT]
        rcases hk_or (by omega) with rfl | rfl | rfl | rfl <;> simp
    rw [← heq]; exact hf4
  -- Helper: if S2 <= 2 and every edge forces 2 triples + 1 weight-4, then haltU fails!
  -- Actually even simpler: split on the 6 edge booleans; every branch is either disjoint, star, triangle, or <= 2 edges!
  have h56_b := hbi (f (pairVec 9 5 6))
  have h57_b := hbi (f (pairVec 9 5 7))
  have h58_b := hbi (f (pairVec 9 5 8))
  have h67_b := hbi (f (pairVec 9 6 7))
  have h68_b := hbi (f (pairVec 9 6 8))
  have h78_b := hbi (f (pairVec 9 7 8))
  have ht567_b := hbi (f (tripleVec 9 5 6 7))
  have ht568_b := hbi (f (tripleVec 9 5 6 8))
  have ht578_b := hbi (f (tripleVec 9 5 7 8))
  have ht678_b := hbi (f (tripleVec 9 6 7 8))
  have hall4_b := hbi (f (subU (vec4 true true true true)))
  -- For any edge {a,b}, it forces S4 = 1 and its 2 containing triples = 1, and every independent triple = 1:
  -- In every <= 2 edge case, S3 >= S2 + S4 + 1 (specifically: S2=0 -> S3=4 > S4<=1; S2=1 -> S3>=2+1=3 > 1+1=2; S2=2 -> S3>=3+1=4 > 2+1=3)!
  cases e56 : f (pairVec 9 5 6) <;> cases e57 : f (pairVec 9 5 7) <;> cases e58 : f (pairVec 9 5 8) <;>
    cases e67 : f (pairVec 9 6 7) <;> cases e68 : f (pairVec 9 6 8) <;> cases e78 : f (pairVec 9 7 8)
  all_goals
    (try exact hnd_56_78 ⟨e56, e78⟩)
    (try exact hnd_57_68 ⟨e57, e68⟩)
    (try exact hnd_58_67 ⟨e58, e67⟩)
    (try exact hstar_contra 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e57 e58)
    (try exact hstar_contra 6 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [pairVec_comm]; exact e56) e67 e68)
    (try exact hstar_contra 7 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [pairVec_comm]; exact e57) (by rw [pairVec_comm]; exact e67) e78)
    (try exact hstar_contra 8 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [pairVec_comm]; exact e58) (by rw [pairVec_comm]; exact e68) (by rw [pairVec_comm]; exact e78))
    (try exact htri_contra 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e57 e67)
    (try exact htri_contra 5 6 8 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e58 e68)
    (try exact htri_contra 5 7 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e57 e58 e78)
    (try exact htri_contra 6 7 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e67 e68 e78)
  -- Only the <= 2 edge cases remain (1 + 6 + 12 = 19 tiny cases), each closed in 2 lines by haltU!
  -- Wait: for every remaining case, S2 <= 2 and all forced triples + independent triples exceed S2 + 1!
  all_goals
    (rw [e56, e57, e58, e67, e68, e78] at haltU; simp only [hbf, hbt] at haltU)
  -- Case 0 edges: all 4 triples = 1
  · have h1 := ht_ge 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e57 e67
    have h2 := ht_ge 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e58 e68
    have h3 := ht_ge 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e57 e58 e78
    have h4 := ht_ge 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e67 e68 e78
    rw [h1, h2, h3, h4] at haltU; simp only [hbt] at haltU; omega
  -- Remaining 18 cases (1 edge: 6 cases; 2 incident edges: 12 cases):
  -- Every 1-edge case has 2 forced triples + 2 independent triples = 4 triples, S2 = 1, S4 = 1 -> 1 - 4 + 1 = -2 != 0!
  -- Every 2-incident-edge case has 3 forced triples + 1 independent triple = 4 triples, S2 = 2, S4 = 1 -> 2 - 4 + 1 = -1 != 0!
  all_goals
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 7 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e57; rw [tripleVec_swap23 9 5 7 6] at h; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 5 8 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e58; rw [tripleVec_swap23 9 5 8 6, tripleVec_swap23 9 5 8 7] at h; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 6 7 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e67; rw [tripleVec_rot 9 6 7 5] at h; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 6 8 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e68; rw [tripleVec_rot 9 6 8 5, tripleVec_swap23 9 6 8 7] at h; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := deg3_n9_S5_U4_edge_forces hf hf0 hs0 hs1 hs2 hs3 hs4 7 8 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e78; rw [tripleVec_rot 9 7 8 5, tripleVec_rot 9 7 8 6] at h; (try rw [h.2.1] at haltU); (try rw [h.2.2.1] at haltU)))
    (try (have h := ht_ge 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e57 e67; rw [h] at haltU))
    (try (have h := ht_ge 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e56 e58 e68; rw [h] at haltU))
    (try (have h := ht_ge 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e57 e58 e78; rw [h] at haltU))
    (try (have h := ht_ge 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e67 e68 e78; rw [h] at haltU))
    (simp only [hbt] at haltU; omega)

/-!
## Section 4: `|S| = 4, |U| = 5` Algebraic Contradiction on `Fin 9`
-/

/-- Helper: collapsing two disjoint edges `{a,b}` and `{c,d}` in `U = {4,5,6,7,8}`
    with remaining vertex `e` yields a 7-variable cubic function sensitive on `0..5`.
    By Theorem 1 (`deg3_sensitivity6_isolation`) + `deg3_sens6_weight2_one`, this forces
    `f(abe) = f(cde) = f(abcd) = f(abcde) = true`. -/
theorem deg3_n9_S4_U5_disj_forces {f : (Fin 9 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 9 0) = true) (hs1 : f (unitVec 9 1) = true)
    (hs2 : f (unitVec 9 2) = true) (hs3 : f (unitVec 9 3) = true)
    (a b c d e : Fin 9)
    (ha : a.val ≥ 4) (hb : b.val ≥ 4) (hc : c.val ≥ 4) (hd : d.val ≥ 4) (he : e.val ≥ 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (heab : f (pairVec 9 a b) = true) (hecd : f (pairVec 9 c d) = true) :
    f (tripleVec 9 a b e) = true ∧
    f (tripleVec 9 c d e) = true ∧
    f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true ∧
    f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d) || decide (k = e)) = true := by
  let phi : Fin 9 -> SubstVal 7 := fun k =>
    if hlt : k.val < 4 then SubstVal.var ⟨k.val, by omega⟩
    else if k = a || k = b then SubstVal.var ⟨4, by omega⟩
    else if k = c || k = d then SubstVal.var ⟨5, by omega⟩
    else SubstVal.var ⟨6, by omega⟩
  let f7 : (Fin 7 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hf7_deg : BoolHasDegLe 3 f7 := hasDegLe_subst phi hf
  have hphi_0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]
    split; · rfl
    split; · rfl
    split <;> rfl
  have hf7_0 : f7 (fun _ => false) = false := by dsimp only [f7]; rw [hphi_0]; exact hf0
  have hidx_inj : Function.Injective (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 7)) := by
    intro i j h; exact Fin.ext (by simpa using congrArg Fin.val h)
  have hge4_mem : ∀ k : Fin 9, k.val ≥ 4 -> k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e := by
    intro k hk
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
    have hae' : a.val ≠ e.val := fun h => hae (Fin.ext h)
    have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    have hbe' : b.val ≠ e.val := fun h => hbe (Fin.ext h)
    have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    have hce' : c.val ≠ e.val := fun h => hce (Fin.ext h)
    have hde' : d.val ≠ e.val := fun h => hde (Fin.ext h)
    by_cases h1 : k.val = a.val; · exact Or.inl (Fin.ext h1)
    by_cases h2 : k.val = b.val; · exact Or.inr (Or.inl (Fin.ext h2))
    by_cases h3 : k.val = c.val; · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
    by_cases h4 : k.val = d.val; · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))
    by_cases h5 : k.val = e.val; · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h5))))
    omega
  have hsens7 : SensitiveCoords f7 (fun _ => false) (fun i : Fin 6 => ⟨i.val, by omega⟩) := by
    intro i; rw [hf7_0]; dsimp only [f7]
    have hunit : ∀ (m : Fin 9) (hm : m.val < 4),
        (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨m.val, by omega⟩)) = unitVec 9 m := by
      intro m hm; funext k; dsimp only [phi]
      by_cases hlt : k.val < 4
      · simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, unitVec]
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : (⟨k.val, by omega⟩ : Fin 7) ≠ ⟨m.val, by omega⟩ := fun h => hkm (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hkm, hne]
      · have hkm : k ≠ m := fun h => hlt (by rw [h]; exact hm)
        simp only [hlt, ↓reduceDIte, unitVec, hkm, decide_false]
        split
        · simp only [evalSubstVal, flipBit]
          split
          · next h => have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        · split
          · simp only [evalSubstVal, flipBit]
            split
            · next h => have := congrArg Fin.val h; dsimp at this; omega
            · rfl
          · simp only [evalSubstVal, flipBit]
            split
            · next h => have := congrArg Fin.val h; dsimp at this; omega
            · rfl
    match i with
    | ⟨0, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(0:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 0 (by decide), hs0]; decide
    | ⟨1, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(1:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 1 (by decide), hs1]; decide
    | ⟨2, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(2:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 2 (by decide), hs2]; decide
    | ⟨3, _⟩ => change f (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨(3:Fin 9).val, by omega⟩)) ≠ false; rw [hunit 3 (by decide), hs3]; decide
    | ⟨4, _⟩ =>
      have : (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨4, by omega⟩)) = pairVec 9 a b := by
        funext k; dsimp only [phi]
        by_cases hlt : k.val < 4
        · have hka : k ≠ a := fun h => by rw [h] at hlt; omega
          have hkb : k ≠ b := fun h => by rw [h] at hlt; omega
          simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, pairVec, hka, hkb, decide_false, Bool.or_self]
          split
          · next h => have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        · by_cases hab' : k = a ∨ k = b
          · rcases hab' with rfl | rfl <;> simp [hlt, evalSubstVal, flipBit, pairVec]
          · have hka : k ≠ a := fun h => hab' (Or.inl h)
            have hkb : k ≠ b := fun h => hab' (Or.inr h)
            simp only [hlt, ↓reduceDIte, hka, hkb, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pairVec]
            split <;> rfl
      rw [this, heab]; decide
    | ⟨5, _⟩ =>
      have : (fun k => evalSubstVal (phi k) (flipBit (fun _ => false) ⟨5, by omega⟩)) = pairVec 9 c d := by
        funext k; dsimp only [phi]
        by_cases hlt : k.val < 4
        · have hkc : k ≠ c := fun h => by rw [h] at hlt; omega
          have hkd : k ≠ d := fun h => by rw [h] at hlt; omega
          simp only [hlt, ↓reduceDIte, evalSubstVal, flipBit, pairVec, hkc, hkd, decide_false, Bool.or_self]
          split
          · next h => have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        · rcases hge4_mem k (by omega) with rfl | rfl | rfl | rfl | rfl
          · simp [hlt, evalSubstVal, flipBit, pairVec, hac, had]
          · simp [hlt, evalSubstVal, flipBit, pairVec, hbc, hbd]
          · simp [hlt, evalSubstVal, flipBit, pairVec, Ne.symm hac, Ne.symm hbc]
          · simp [hlt, evalSubstVal, flipBit, pairVec, Ne.symm had, Ne.symm hbd]
          · simp [hlt, evalSubstVal, flipBit, pairVec, Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde]
      rw [this, hecd]; decide
  have hiso := deg3_sensitivity6_isolation (fun _ => false) (fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 7)) hf7_deg hidx_inj hsens7
  let mk7 : Bool -> Bool -> Bool -> Fin 7 -> Bool := fun b4 b5 b6 j =>
    match j with | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | _ => false
  have hiso_mk : ∀ b4 b5 b6 : Bool, f7 (mk7 b4 b5 b6) = f7 (mk7 b4 b5 false) := by
    intro b4 b5 b6; apply hiso
    intro j; match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  have hmk_eq : ∀ (b4 b5 b6 : Bool) (target : Fin 9 -> Bool),
      target a = b4 -> target b = b4 -> target c = b5 -> target d = b5 -> target e = b6 ->
      (∀ k : Fin 9, k.val < 4 -> target k = false) ->
      (fun k => evalSubstVal (phi k) (mk7 b4 b5 b6)) = target := by
    intro b4 b5 b6 target ta tb tc td te tlt
    funext k; dsimp only [phi]
    by_cases hlt : k.val < 4
    · rw [tlt k hlt]; simp only [hlt, ↓reduceDIte, evalSubstVal]
      match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ => dsimp at hlt; omega
    · rcases hge4_mem k (by omega) with rfl | rfl | rfl | rfl | rfl
      · simp only [hlt, ↓reduceDIte, decide_true, Bool.true_or, ↓reduceIte, ta]; rfl
      · simp only [hlt, ↓reduceDIte, decide_true, Bool.or_true, ↓reduceIte, tb]; rfl
      · simp only [hlt, ↓reduceDIte, Ne.symm hac, Ne.symm hbc, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_or, tc]; rfl
      · simp only [hlt, ↓reduceDIte, Ne.symm had, Ne.symm hbd, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.or_true, td]; rfl
      · simp only [hlt, ↓reduceDIte, Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, te]; rfl
  have hf7_10 : f7 (mk7 true false false) = true := by
    dsimp only [f7]
    rw [hmk_eq true false false (pairVec 9 a b) (by simp [pairVec]) (by simp [pairVec])
      (by simp [pairVec, Ne.symm hac, Ne.symm hbc]) (by simp [pairVec, Ne.symm had, Ne.symm hbd])
      (by simp [pairVec, Ne.symm hae, Ne.symm hbe])
      (fun k hk => by
        have h1 : k ≠ a := fun h => by rw [h] at hk; omega
        have h2 : k ≠ b := fun h => by rw [h] at hk; omega
        simp [pairVec, h1, h2])]
    exact heab
  have hf7_01 : f7 (mk7 false true false) = true := by
    dsimp only [f7]
    rw [hmk_eq false true false (pairVec 9 c d)
      (by simp [pairVec, hac, had]) (by simp [pairVec, hbc, hbd]) (by simp [pairVec]) (by simp [pairVec])
      (by simp [pairVec, Ne.symm hce, Ne.symm hde])
      (fun k hk => by
        have h1 : k ≠ c := fun h => by rw [h] at hk; omega
        have h2 : k ≠ d := fun h => by rw [h] at hk; omega
        simp [pairVec, h1, h2])]
    exact hecd
  have hf7_11 : f7 (mk7 true true false) = true := by
    let psi : Fin 7 -> SubstVal 6 := fun j => if hlt : j.val < 6 then SubstVal.var ⟨j.val, hlt⟩ else SubstVal.constFalse
    let h6 : (Fin 6 -> Bool) -> Bool := fun y => f7 (fun j => evalSubstVal (psi j) y)
    have hh6_deg : BoolHasDegLe 3 h6 := hasDegLe_subst psi hf7_deg
    have hh6_0 : h6 (fun _ => false) = false := by
      have : (fun j : Fin 7 => evalSubstVal (psi j) (fun _ => false)) = (fun _ => false) := by
        funext j; dsimp only [psi]; split <;> rfl
      dsimp only [h6]; rw [this]; exact hf7_0
    have hh6_1 : ∀ i : Fin 6, h6 (unitVec 6 i) = true := by
      intro i
      have hsi := hsens7 i; rw [hf7_0] at hsi
      have heq : (fun j : Fin 7 => evalSubstVal (psi j) (unitVec 6 i)) = flipBit (fun _ => false) ⟨i.val, by omega⟩ := by
        funext j; dsimp only [psi, unitVec, flipBit]
        by_cases hlt : j.val < 6
        · simp [hlt, evalSubstVal, unitVec, Fin.ext_iff]
        · have hne : j ≠ ⟨i.val, by omega⟩ := fun h => hlt (by rw [h]; exact i.isLt)
          simp [hlt, hne]; rfl
      dsimp only [h6]; rw [heq]
      cases hv : f7 (flipBit (fun _ => false) ⟨i.val, by omega⟩) <;> simp [hv] at hsi ⊢
    have hw2 := deg3_sens6_weight2_one hh6_deg hh6_0 hh6_1 4 5 (by decide)
    have heq : (fun j : Fin 7 => evalSubstVal (psi j) (pairVec 6 4 5)) = mk7 true true false := by
      funext j; match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
    dsimp only [h6] at hw2; rw [heq] at hw2; exact hw2
  -- Extract all 4 forced values
  have h1 : f (tripleVec 9 a b e) = true := by
    have h := hiso_mk true false true; rw [hf7_10] at h; dsimp only [f7] at h
    rw [hmk_eq true false true (tripleVec 9 a b e) (by simp [tripleVec]) (by simp [tripleVec])
      (by simp [tripleVec, Ne.symm hac, Ne.symm hbc, hce]) (by simp [tripleVec, Ne.symm had, Ne.symm hbd, hde])
      (by simp [tripleVec])
      (fun k hk => by
        have h1 : k ≠ a := fun h => by rw [h] at hk; omega
        have h2 : k ≠ b := fun h => by rw [h] at hk; omega
        have h3 : k ≠ e := fun h => by rw [h] at hk; omega
        simp [tripleVec, h1, h2, h3])] at h
    exact h
  have h2 : f (tripleVec 9 c d e) = true := by
    have h := hiso_mk false true true; rw [hf7_01] at h; dsimp only [f7] at h
    rw [hmk_eq false true true (tripleVec 9 c d e)
      (by simp [tripleVec, hac, had, hae]) (by simp [tripleVec, hbc, hbd, hbe])
      (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec])
      (fun k hk => by
        have h1 : k ≠ c := fun h => by rw [h] at hk; omega
        have h2 : k ≠ d := fun h => by rw [h] at hk; omega
        have h3 : k ≠ e := fun h => by rw [h] at hk; omega
        simp [tripleVec, h1, h2, h3])] at h
    exact h
  have h3 : f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true := by
    have h := hf7_11; dsimp only [f7] at h
    rw [hmk_eq true true false (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d))
      (by simp) (by simp) (by simp) (by simp)
      (by simp [Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde])
      (fun k hk => by
        have h1 : k ≠ a := fun h => by rw [h] at hk; omega
        have h2 : k ≠ b := fun h => by rw [h] at hk; omega
        have h3 : k ≠ c := fun h => by rw [h] at hk; omega
        have h4 : k ≠ d := fun h => by rw [h] at hk; omega
        simp [h1, h2, h3, h4])] at h
    exact h
  have h4 : f (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d) || decide (k = e)) = true := by
    have h := hiso_mk true true true; rw [hf7_11] at h; dsimp only [f7] at h
    rw [hmk_eq true true true (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d) || decide (k = e))
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun k hk => by
        have h1 : k ≠ a := fun h => by rw [h] at hk; omega
        have h2 : k ≠ b := fun h => by rw [h] at hk; omega
        have h3 : k ≠ c := fun h => by rw [h] at hk; omega
        have h4 : k ≠ d := fun h => by rw [h] at hk; omega
        have h5 : k ≠ e := fun h => by rw [h] at hk; omega
        simp [h1, h2, h3, h4, h5])] at h
    exact h
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 2000000 in
/-- Pure 5-variable contradiction helper for `U = Fin 5`: if `g` has degree `<= 3`, `g(0)=0`,
    all weight-1 values are `0`, no all-zero triple exists, and every pair of disjoint edges
    forces `g(abe) = g(cde) = g(abcd) = g(1^5) = true`, then `False`. -/
theorem deg3_u5_with_disj_forces_impossible {g : (Fin 5 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 5, g (unitVec 5 i) = false)
    (hno : ∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
      g (pairVec 5 a b) = true ∨ g (pairVec 5 a c) = true ∨
      g (pairVec 5 b c) = true ∨ g (tripleVec 5 a b c) = true)
    (hdisj : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      g (pairVec 5 a b) = true -> g (pairVec 5 c d) = true ->
      g (tripleVec 5 a b e) = true ∧ g (tripleVec 5 c d e) = true ∧
      g (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true ∧
      g (fun _ => true) = true) :
    False := by
  -- Helper: reindexing g by any 5 distinct coordinates (a,b,c,d,e) preserves all hypotheses!
  have hreindex : ∀ (a b c d e : Fin 5),
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      ∃ g' : (Fin 5 -> Bool) -> Bool,
        BoolHasDegLe 3 g' ∧
        g' (fun _ => false) = false ∧
        (∀ i : Fin 5, g' (unitVec 5 i) = false) ∧
        (∀ i j k : Fin 5, i ≠ j -> i ≠ k -> j ≠ k ->
          g' (pairVec 5 i j) = true ∨ g' (pairVec 5 i k) = true ∨
          g' (pairVec 5 j k) = true ∨ g' (tripleVec 5 i j k) = true) ∧
        (∀ i j k l m : Fin 5,
          i ≠ j -> i ≠ k -> i ≠ l -> i ≠ m -> j ≠ k -> j ≠ l -> j ≠ m -> k ≠ l -> k ≠ m -> l ≠ m ->
          g' (pairVec 5 i j) = true -> g' (pairVec 5 k l) = true ->
          g' (tripleVec 5 i j m) = true ∧ g' (tripleVec 5 k l m) = true ∧
          g' (fun x => decide (x = i) || decide (x = j) || decide (x = k) || decide (x = l)) = true ∧
          g' (fun _ => true) = true) ∧
        (∀ i j : Fin 5, g' (pairVec 5 i j) = g (pairVec 5
          (match i with | ⟨0,_⟩ => a | ⟨1,_⟩ => b | ⟨2,_⟩ => c | ⟨3,_⟩ => d | ⟨4,_⟩ => e)
          (match j with | ⟨0,_⟩ => a | ⟨1,_⟩ => b | ⟨2,_⟩ => c | ⟨3,_⟩ => d | ⟨4,_⟩ => e))) := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    let idx : Fin 5 -> Fin 5 := fun i => match i with | ⟨0,_⟩=>a | ⟨1,_⟩=>b | ⟨2,_⟩=>c | ⟨3,_⟩=>d | ⟨4,_⟩=>e
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      match i, j with
      | ⟨0,_⟩, ⟨0,_⟩ => rfl | ⟨1,_⟩, ⟨1,_⟩ => rfl | ⟨2,_⟩, ⟨2,_⟩ => rfl | ⟨3,_⟩, ⟨3,_⟩ => rfl | ⟨4,_⟩, ⟨4,_⟩ => rfl
      | ⟨0,_⟩, ⟨1,_⟩ => exact absurd hij hab | ⟨0,_⟩, ⟨2,_⟩ => exact absurd hij hac
      | ⟨0,_⟩, ⟨3,_⟩ => exact absurd hij had | ⟨0,_⟩, ⟨4,_⟩ => exact absurd hij hae
      | ⟨1,_⟩, ⟨0,_⟩ => exact absurd hij.symm hab | ⟨1,_⟩, ⟨2,_⟩ => exact absurd hij hbc
      | ⟨1,_⟩, ⟨3,_⟩ => exact absurd hij hbd | ⟨1,_⟩, ⟨4,_⟩ => exact absurd hij hbe
      | ⟨2,_⟩, ⟨0,_⟩ => exact absurd hij.symm hac | ⟨2,_⟩, ⟨1,_⟩ => exact absurd hij.symm hbc
      | ⟨2,_⟩, ⟨3,_⟩ => exact absurd hij hcd | ⟨2,_⟩, ⟨4,_⟩ => exact absurd hij hce
      | ⟨3,_⟩, ⟨0,_⟩ => exact absurd hij.symm had | ⟨3,_⟩, ⟨1,_⟩ => exact absurd hij.symm hbd
      | ⟨3,_⟩, ⟨2,_⟩ => exact absurd hij.symm hcd | ⟨3,_⟩, ⟨4,_⟩ => exact absurd hij hde
      | ⟨4,_⟩, ⟨0,_⟩ => exact absurd hij.symm hae | ⟨4,_⟩, ⟨1,_⟩ => exact absurd hij.symm hbe
      | ⟨4,_⟩, ⟨2,_⟩ => exact absurd hij.symm hce | ⟨4,_⟩, ⟨3,_⟩ => exact absurd hij.symm hde
    have hmem : ∀ k : Fin 5, k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e := by
      intro k
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
      have hae' : a.val ≠ e.val := fun h => hae (Fin.ext h)
      have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
      have hbe' : b.val ≠ e.val := fun h => hbe (Fin.ext h)
      have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
      have hce' : c.val ≠ e.val := fun h => hce (Fin.ext h)
      have hde' : d.val ≠ e.val := fun h => hde (Fin.ext h)
      by_cases h1 : k.val = a.val; · exact Or.inl (Fin.ext h1)
      by_cases h2 : k.val = b.val; · exact Or.inr (Or.inl (Fin.ext h2))
      by_cases h3 : k.val = c.val; · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
      by_cases h4 : k.val = d.val; · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))
      by_cases h5 : k.val = e.val; · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h5))))
      omega
    let phi : Fin 5 -> SubstVal 5 := fun k =>
      if k = a then SubstVal.var 0 else if k = b then SubstVal.var 1
      else if k = c then SubstVal.var 2 else if k = d then SubstVal.var 3 else SubstVal.var 4
    let g' : (Fin 5 -> Bool) -> Bool := fun x => g (fun k => evalSubstVal (phi k) x)
    have hphi_eq : ∀ x : Fin 5 -> Bool, (fun k => evalSubstVal (phi k) x) =
        (fun k => if k = a then x 0 else if k = b then x 1 else if k = c then x 2 else if k = d then x 3 else x 4) := by
      intro x; funext k; dsimp only [phi]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl
    have hphi_idx : ∀ (x : Fin 5 -> Bool) (i : Fin 5), evalSubstVal (phi (idx i)) x = x i := by
      intro x i; rw [show evalSubstVal (phi (idx i)) x = _ from congrFun (hphi_eq x) (idx i)]
      match i with
      | ⟨0,_⟩ => simp [idx]
      | ⟨1,_⟩ => simp [idx, Ne.symm hab]
      | ⟨2,_⟩ => simp [idx, Ne.symm hac, Ne.symm hbc]
      | ⟨3,_⟩ => simp [idx, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
      | ⟨4,_⟩ => simp [idx, Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde]
    have hphi_unit : ∀ i : Fin 5, (fun k => evalSubstVal (phi k) (unitVec 5 i)) = unitVec 5 (idx i) := by
      intro i; funext k
      have hpoint : ∀ t : Fin 5, evalSubstVal (phi (idx t)) (unitVec 5 i) = unitVec 5 (idx i) (idx t) := by
        intro t; rw [hphi_idx]; simp only [unitVec, decide_eq_decide]; exact ⟨fun h => by rw [h], fun h => hidx_inj h⟩
      rcases hmem k with rfl | rfl | rfl | rfl | rfl
      · exact hpoint 0
      · exact hpoint 1
      · exact hpoint 2
      · exact hpoint 3
      · exact hpoint 4
    have hphi_pair : ∀ i j : Fin 5, (fun k => evalSubstVal (phi k) (pairVec 5 i j)) = pairVec 5 (idx i) (idx j) := by
      intro i j; funext k
      have hpoint : ∀ t : Fin 5, evalSubstVal (phi (idx t)) (pairVec 5 i j) = pairVec 5 (idx i) (idx j) (idx t) := by
        intro t; rw [hphi_idx]; simp only [pairVec]
        by_cases h1 : t = i
        · subst h1; simp
        · by_cases h2 : t = j
          · subst h2; simp
          · have h1' : idx t ≠ idx i := fun h => h1 (hidx_inj h)
            have h2' : idx t ≠ idx j := fun h => h2 (hidx_inj h)
            simp [h1, h2, h1', h2']
      rcases hmem k with rfl | rfl | rfl | rfl | rfl
      · exact hpoint 0
      · exact hpoint 1
      · exact hpoint 2
      · exact hpoint 3
      · exact hpoint 4
    have hphi_triple : ∀ i j l : Fin 5, (fun k => evalSubstVal (phi k) (tripleVec 5 i j l)) = tripleVec 5 (idx i) (idx j) (idx l) := by
      intro i j l; funext k
      have hpoint : ∀ t : Fin 5, evalSubstVal (phi (idx t)) (tripleVec 5 i j l) = tripleVec 5 (idx i) (idx j) (idx l) (idx t) := by
        intro t; rw [hphi_idx]; simp only [tripleVec]
        by_cases h1 : t = i; · subst h1; simp
        by_cases h2 : t = j; · subst h2; simp
        by_cases h3 : t = l; · subst h3; simp
        have h1' : idx t ≠ idx i := fun h => h1 (hidx_inj h)
        have h2' : idx t ≠ idx j := fun h => h2 (hidx_inj h)
        have h3' : idx t ≠ idx l := fun h => h3 (hidx_inj h)
        simp [h1, h2, h3, h1', h2', h3']
      rcases hmem k with rfl | rfl | rfl | rfl | rfl
      · exact hpoint 0
      · exact hpoint 1
      · exact hpoint 2
      · exact hpoint 3
      · exact hpoint 4
    have hphi_quad : ∀ i j l m : Fin 5,
        (fun k => evalSubstVal (phi k) (fun x => decide (x = i) || decide (x = j) || decide (x = l) || decide (x = m))) =
        (fun k => decide (k = idx i) || decide (k = idx j) || decide (k = idx l) || decide (k = idx m)) := by
      intro i j l m; funext k
      have hpoint : ∀ t : Fin 5, evalSubstVal (phi (idx t)) (fun x => decide (x = i) || decide (x = j) || decide (x = l) || decide (x = m)) =
          (decide (idx t = idx i) || decide (idx t = idx j) || decide (idx t = idx l) || decide (idx t = idx m)) := by
        intro t; rw [hphi_idx]
        by_cases h1 : t = i; · subst h1; simp
        by_cases h2 : t = j; · subst h2; simp
        by_cases h3 : t = l; · subst h3; simp
        by_cases h4 : t = m; · subst h4; simp
        have h1' : idx t ≠ idx i := fun h => h1 (hidx_inj h)
        have h2' : idx t ≠ idx j := fun h => h2 (hidx_inj h)
        have h3' : idx t ≠ idx l := fun h => h3 (hidx_inj h)
        have h4' : idx t ≠ idx m := fun h => h4 (hidx_inj h)
        simp [h1, h2, h3, h4, h1', h2', h3', h4']
      rcases hmem k with rfl | rfl | rfl | rfl | rfl
      · exact hpoint 0
      · exact hpoint 1
      · exact hpoint 2
      · exact hpoint 3
      · exact hpoint 4
    refine ⟨g', hasDegLe_subst phi hg, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [g']; rw [hphi_eq]; have : (fun k : Fin 5 => if k = a then false else if k = b then false else if k = c then false else if k = d then false else false) = (fun _ => false) := by
        funext k; split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split <;> rfl
      rw [this]; exact hg0
    · intro i; dsimp only [g']; rw [hphi_unit]; exact hg1 (idx i)
    · intro i j k hij hik hjk; dsimp only [g']; rw [hphi_pair, hphi_pair, hphi_pair, hphi_triple]
      exact hno (idx i) (idx j) (idx k) (fun h => hij (hidx_inj h)) (fun h => hik (hidx_inj h)) (fun h => hjk (hidx_inj h))
    · intro i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm h1 h2
      dsimp only [g'] at h1 h2 ⊢; rw [hphi_pair] at h1 h2
      have hres := hdisj (idx i) (idx j) (idx k) (idx l) (idx m)
        (fun h => hij (hidx_inj h)) (fun h => hik (hidx_inj h)) (fun h => hil (hidx_inj h)) (fun h => him (hidx_inj h))
        (fun h => hjk (hidx_inj h)) (fun h => hjl (hidx_inj h)) (fun h => hjm (hidx_inj h))
        (fun h => hkl (hidx_inj h)) (fun h => hkm (hidx_inj h)) (fun h => hlm (hidx_inj h)) h1 h2
      have hphi_true : (fun k => evalSubstVal (phi k) (fun _ => true)) = (fun _ => true) := by
        rw [hphi_eq]; funext k; split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split <;> rfl
      rw [hphi_triple, hphi_triple, hphi_quad, hphi_true]; exact hres
    · intro i j; dsimp only [g']; rw [hphi_pair]
  -- Canonical contradiction 1: 4 independent vertices {0,1,2,3}
  have hcanon_indep4 : ∀ {h : (Fin 5 -> Bool) -> Bool},
      BoolHasDegLe 3 h -> h (fun _ => false) = false -> (∀ i, h (unitVec 5 i) = false) ->
      (∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
        h (pairVec 5 a b) = true ∨ h (pairVec 5 a c) = true ∨ h (pairVec 5 b c) = true ∨ h (tripleVec 5 a b c) = true) ->
      h (pairVec 5 0 1) = false -> h (pairVec 5 0 2) = false -> h (pairVec 5 0 3) = false ->
      h (pairVec 5 1 2) = false -> h (pairVec 5 1 3) = false -> h (pairVec 5 2 3) = false ->
      False := by
    intro h hh hh0 hh1 hhno e01 e02 e03 e12 e13 e23
    let psi : Fin 5 -> SubstVal 4 := fun k => if hlt : k.val < 4 then SubstVal.var ⟨k.val, hlt⟩ else SubstVal.constFalse
    let h4 : (Fin 4 -> Bool) -> Bool := fun y => h (fun k => evalSubstVal (psi k) y)
    have halt := deg3_alt_sum_4 (hasDegLe_subst psi hh)
    rw [sumLevel4_alt_expand] at halt
    have heq4 : ∀ b0 b1 b2 b3 : Bool, (fun k => evalSubstVal (psi k) (vec4 b0 b1 b2 b3)) = vec5 b0 b1 b2 b3 false := by
      intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    have ht : ∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
        h (pairVec 5 a b) = false -> h (pairVec 5 a c) = false -> h (pairVec 5 b c) = false ->
        h (tripleVec 5 a b c) = true := by
      intro a b c hab hac hbc h1 h2 h3
      rcases hhno a b c hab hac hbc with r | r | r | r
      · rw [h1] at r; exact absurd r (by decide)
      · rw [h2] at r; exact absurd r (by decide)
      · rw [h3] at r; exact absurd r (by decide)
      · exact r
    have t012 := ht 0 1 2 (by decide) (by decide) (by decide) e01 e02 e12
    have t013 := ht 0 1 3 (by decide) (by decide) (by decide) e01 e03 e13
    have t023 := ht 0 2 3 (by decide) (by decide) (by decide) e02 e03 e23
    have t123 := ht 1 2 3 (by decide) (by decide) (by decide) e12 e13 e23
    have fin5_eq : ∀ u v : Fin 5 -> Bool, u 0 = v 0 -> u 1 = v 1 -> u 2 = v 2 -> u 3 = v 3 -> u 4 = v 4 -> u = v :=
      fun u v h0 h1 h2 h3 h4 => funext fun k => match k with | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3 | ⟨4,_⟩=>h4
    have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
    have h4b := hbi (h (vec5 true true true true false))
    simp only [heq4] at halt
    rw [show vec5 false false false false false = (fun _ => false) from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false false true false = unitVec 5 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true false false = unitVec 5 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false false false = unitVec 5 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false false false = unitVec 5 0 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true true false = pairVec 5 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false true false = pairVec 5 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true false false = pairVec 5 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false true false = pairVec 5 0 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true false false = pairVec 5 0 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false false false = pairVec 5 0 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true true false = tripleVec 5 1 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true true false = tripleVec 5 0 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false true false = tripleVec 5 0 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true true false false = tripleVec 5 0 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl] at halt
    rw [hh0, hh1 3, hh1 2, hh1 1, hh1 0, e23, e13, e12, e03, e02, e01, t123, t023, t013, t012] at halt
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbt] at halt
    omega
  -- Canonical contradiction 2: triangle {0,1,2} + isolated {3,4}
  have hcanon_tri : ∀ {h : (Fin 5 -> Bool) -> Bool},
      BoolHasDegLe 3 h -> h (fun _ => false) = false -> (∀ i, h (unitVec 5 i) = false) ->
      (∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
        h (pairVec 5 a b) = true ∨ h (pairVec 5 a c) = true ∨ h (pairVec 5 b c) = true ∨ h (tripleVec 5 a b c) = true) ->
      h (pairVec 5 0 1) = true -> h (pairVec 5 0 2) = true -> h (pairVec 5 1 2) = true ->
      h (pairVec 5 0 3) = false -> h (pairVec 5 0 4) = false -> h (pairVec 5 1 3) = false ->
      h (pairVec 5 1 4) = false -> h (pairVec 5 2 3) = false -> h (pairVec 5 2 4) = false ->
      h (pairVec 5 3 4) = false -> False := by
    intro h hh hh0 hh1 hhno e01 e02 e12 e03 e04 e13 e14 e23 e24 e34
    -- Helper: for any edge {i,j} ⊆ {0,1,2} with {3,4} isolated, deg3_alt_sum_4 on {i,j,3,4} forces h(ij3) = h(ij4) = false!
    have hpair_zero : ∀ i j : Fin 5, i ≠ j -> i ≠ 3 -> i ≠ 4 -> j ≠ 3 -> j ≠ 4 ->
        h (pairVec 5 i j) = true ->
        h (pairVec 5 i 3) = false -> h (pairVec 5 i 4) = false ->
        h (pairVec 5 j 3) = false -> h (pairVec 5 j 4) = false ->
        h (tripleVec 5 i j 3) = false ∧ h (tripleVec 5 i j 4) = false := by
      intro i j hij hi3 hi4 hj3 hj4 heij hi3f hi4f hj3f hj4f
      let psi : Fin 5 -> SubstVal 4 := fun k =>
        if k = i then SubstVal.var 0 else if k = j then SubstVal.var 1
        else if k = 3 then SubstVal.var 2 else if k = 4 then SubstVal.var 3 else SubstVal.constFalse
      have halt := deg3_alt_sum_4 (hasDegLe_subst psi hh)
      rw [sumLevel4_alt_expand] at halt
      have hvec : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 5 -> Bool),
          target i = b0 -> target j = b1 -> target 3 = b2 -> target 4 = b3 ->
          (∀ k : Fin 5, k ≠ i -> k ≠ j -> k ≠ 3 -> k ≠ 4 -> target k = false) ->
          (fun k => evalSubstVal (psi k) (vec4 b0 b1 b2 b3)) = target := by
        intro b0 b1 b2 b3 target ti tj t3 t4 tother
        funext k; dsimp only [psi, vec4, consVec]
        by_cases h0 : k = i; · subst h0; simp only [↓reduceIte, ti]; rfl
        by_cases h1 : k = j; · subst h1; simp only [h0, ↓reduceIte, tj]; rfl
        by_cases h2 : k = 3; · subst h2; simp only [h0, h1, ↓reduceIte, t3]; rfl
        by_cases h3 : k = 4; · subst h3; simp only [h0, h1, h2, ↓reduceIte, t4]; rfl
        simp only [h0, h1, h2, h3, ↓reduceIte, evalSubstVal, tother k h0 h1 h2 h3]
      have ht_i34 : h (tripleVec 5 i 3 4) = true := by
        rcases hhno i 3 4 hi3 hi4 (by decide) with r | r | r | r
        · rw [hi3f] at r; exact absurd r (by decide)
        · rw [hi4f] at r; exact absurd r (by decide)
        · rw [e34] at r; exact absurd r (by decide)
        · exact r
      have ht_j34 : h (tripleVec 5 j 3 4) = true := by
        rcases hhno j 3 4 hj3 hj4 (by decide) with r | r | r | r
        · rw [hj3f] at r; exact absurd r (by decide)
        · rw [hj4f] at r; exact absurd r (by decide)
        · rw [e34] at r; exact absurd r (by decide)
        · exact r
      rw [hvec false false false false (fun _ => false) rfl rfl rfl rfl (fun _ _ _ _ _ => rfl),
          hvec false false false true (unitVec 5 4) (by simp [unitVec, hi4]) (by simp [unitVec, hj4]) (by simp [unitVec]) (by simp [unitVec]) (fun k _ _ _ hk => by simp [unitVec, hk]),
          hvec false false true false (unitVec 5 3) (by simp [unitVec, hi3]) (by simp [unitVec, hj3]) (by simp [unitVec]) (by simp [unitVec]) (fun k _ _ hk _ => by simp [unitVec, hk]),
          hvec false true false false (unitVec 5 j) (by simp [unitVec, hij]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hj3]) (by simp [unitVec, Ne.symm hj4]) (fun k _ hk _ _ => by simp [unitVec, hk]),
          hvec true false false false (unitVec 5 i) (by simp [unitVec]) (by simp [unitVec, Ne.symm hij]) (by simp [unitVec, Ne.symm hi3]) (by simp [unitVec, Ne.symm hi4]) (fun k hk _ _ _ => by simp [unitVec, hk]),
          hvec false false true true (pairVec 5 3 4) (by simp [pairVec, hi3, hi4]) (by simp [pairVec, hj3, hj4]) (by simp [pairVec]) (by simp [pairVec]) (fun k _ _ h1 h2 => by simp [pairVec, h1, h2]),
          hvec false true false true (pairVec 5 j 4) (by simp [pairVec, hij, hi4]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hj3]) (by simp [pairVec]) (fun k _ h1 _ h2 => by simp [pairVec, h1, h2]),
          hvec false true true false (pairVec 5 j 3) (by simp [pairVec, hij, hi3]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hj4]) (fun k _ h1 h2 _ => by simp [pairVec, h1, h2]),
          hvec true false false true (pairVec 5 i 4) (by simp [pairVec]) (by simp [pairVec, Ne.symm hij, hj4]) (by simp [pairVec, Ne.symm hi3]) (by simp [pairVec]) (fun k h1 _ _ h2 => by simp [pairVec, h1, h2]),
          hvec true false true false (pairVec 5 i 3) (by simp [pairVec]) (by simp [pairVec, Ne.symm hij, hj3]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hi4]) (fun k h1 _ h2 _ => by simp [pairVec, h1, h2]),
          hvec true true false false (pairVec 5 i j) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hi3, Ne.symm hj3]) (by simp [pairVec, Ne.symm hi4, Ne.symm hj4]) (fun k h1 h2 _ _ => by simp [pairVec, h1, h2]),
          hvec false true true true (tripleVec 5 j 3 4) (by simp [tripleVec, hij, hi3, hi4]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k _ h1 h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true false true true (tripleVec 5 i 3 4) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hij, hj3, hj4]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k h1 _ h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true false true (tripleVec 5 i j 4) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hi3, Ne.symm hj3]) (by simp [tripleVec]) (fun k h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true true false (tripleVec 5 i j 3) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hi4, Ne.symm hj4]) (fun k h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])] at halt
      rw [hh0, hh1 4, hh1 3, hh1 j, hh1 i, e34, hj4f, hj3f, hi4f, hi3f, heij, ht_j34, ht_i34] at halt
      have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
      have h4b := hbi (h (fun k => evalSubstVal (psi k) (vec4 true true true true)))
      have hbf : boolToInt false = 0 := rfl
      have hbt : boolToInt true = 1 := rfl
      simp only [hbt] at halt
      cases hv1 : h (tripleVec 5 i j 3) <;> cases hv2 : h (tripleVec 5 i j 4)
      · exact ⟨rfl, rfl⟩
      · rw [hv1, hv2] at halt; simp only [hbt] at halt; omega
      · rw [hv1, hv2] at halt; simp only [hbt] at halt; omega
      · rw [hv1, hv2] at halt; simp only [hbt] at halt; omega
    have ⟨h013, h014⟩ := hpair_zero 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) e01 e03 e04 e13 e14
    have ⟨h023, h024⟩ := hpair_zero 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) e02 e03 e04 e23 e24
    have ⟨h123, h124⟩ := hpair_zero 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) e12 e13 e14 e23 e24
    have hid := deg3_level_id_5a hh
    rw [sumLevel5_2_expand, sumLevel5_3_expand, sumLevel5_5_expand] at hid
    have hS0 : sumLevel 5 0 (fun x => boolToInt (h x)) = 0 := by
      simp only [sumLevel]; rw [show consVec false (consVec false (consVec false (consVec false (consVec false Fin.elim0)))) = (fun _ => false) from funext fun k => match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl, hh0]; rfl
    have hS1 : sumLevel 5 1 (fun x => boolToInt (h x)) = 0 := by
      simp only [sumLevel]
      have fin5_eq : ∀ u v : Fin 5 -> Bool, u 0 = v 0 -> u 1 = v 1 -> u 2 = v 2 -> u 3 = v 3 -> u 4 = v 4 -> u = v :=
        fun u v h0 h1 h2 h3 h4 => funext fun k => match k with | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3 | ⟨4,_⟩=>h4
      rw [show consVec false (consVec false (consVec false (consVec false (consVec true Fin.elim0)))) = unitVec 5 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec false (consVec false (consVec true (consVec false Fin.elim0)))) = unitVec 5 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec false (consVec true (consVec false (consVec false Fin.elim0)))) = unitVec 5 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec true (consVec false (consVec false (consVec false Fin.elim0)))) = unitVec 5 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec true (consVec false (consVec false (consVec false (consVec false Fin.elim0)))) = unitVec 5 0 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          hh1 4, hh1 3, hh1 2, hh1 1, hh1 0]; rfl
    rw [hS0, hS1] at hid
    have fin5_eq : ∀ u v : Fin 5 -> Bool, u 0 = v 0 -> u 1 = v 1 -> u 2 = v 2 -> u 3 = v 3 -> u 4 = v 4 -> u = v :=
      fun u v h0 h1 h2 h3 h4 => funext fun k => match k with | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3 | ⟨4,_⟩=>h4
    rw [show vec5 false false false true true = pairVec 5 3 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true false true = pairVec 5 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true true false = pairVec 5 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false false true = pairVec 5 1 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false true false = pairVec 5 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true false false = pairVec 5 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false false true = pairVec 5 0 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false true false = pairVec 5 0 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true false false = pairVec 5 0 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false false false = pairVec 5 0 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true false true = tripleVec 5 1 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true true false = tripleVec 5 1 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true false true = tripleVec 5 0 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true true false = tripleVec 5 0 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false false true = tripleVec 5 0 1 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false true false = tripleVec 5 0 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl] at hid
    rw [e34, e24, e23, e14, e13, e12, e04, e03, e02, e01, h124, h123, h024, h023, h014, h013] at hid
    have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
    have b1 := hbi (h (vec5 false false true true true))
    have b2 := hbi (h (vec5 false true false true true))
    have b3 := hbi (h (vec5 true false false true true))
    have b4 := hbi (h (vec5 true true true false false))
    have b5 := hbi (h (vec5 true true true true true))
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbf, hbt] at hid
    omega
  -- Canonical contradiction 3: disjoint edges {0,1} and {2,3} with 5th vertex 4
  have hcanon_disj : ∀ {h : (Fin 5 -> Bool) -> Bool},
      BoolHasDegLe 3 h -> h (fun _ => false) = false -> (∀ i, h (unitVec 5 i) = false) ->
      (∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
        h (pairVec 5 a b) = true ∨ h (pairVec 5 a c) = true ∨ h (pairVec 5 b c) = true ∨ h (tripleVec 5 a b c) = true) ->
      (∀ a b c d e : Fin 5,
        a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
        h (pairVec 5 a b) = true -> h (pairVec 5 c d) = true ->
        h (tripleVec 5 a b e) = true ∧ h (tripleVec 5 c d e) = true ∧
        h (fun k => decide (k = a) || decide (k = b) || decide (k = c) || decide (k = d)) = true ∧
        h (fun _ => true) = true) ->
      h (pairVec 5 0 1) = true -> h (pairVec 5 2 3) = true -> False := by
    intro h hh hh0 hh1 hhno hhdisj e01 e23
    have hf0123 := hhdisj 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e01 e23
    have h014 : h (tripleVec 5 0 1 4) = true := hf0123.1
    have h234 : h (tripleVec 5 2 3 4) = true := hf0123.2.1
    have h0123 : h (fun k => decide (k = 0) || decide (k = 1) || decide (k = 2) || decide (k = 3)) = true := hf0123.2.2.1
    have hall : h (fun _ => true) = true := hf0123.2.2.2
    have hida := deg3_level_id_5a hh
    have hidb := deg3_level_id_5b hh
    rw [sumLevel5_2_expand, sumLevel5_3_expand, sumLevel5_5_expand] at hida
    rw [sumLevel5_2_expand, sumLevel5_4_expand, sumLevel5_5_expand] at hidb
    have fin5_eq : ∀ u v : Fin 5 -> Bool, u 0 = v 0 -> u 1 = v 1 -> u 2 = v 2 -> u 3 = v 3 -> u 4 = v 4 -> u = v :=
      fun u v h0 h1 h2 h3 h4 => funext fun k => match k with | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3 | ⟨4,_⟩=>h4
    have hS0 : sumLevel 5 0 (fun x => boolToInt (h x)) = 0 := by
      simp only [sumLevel]; rw [show consVec false (consVec false (consVec false (consVec false (consVec false Fin.elim0)))) = (fun _ => false) from fin5_eq _ _ rfl rfl rfl rfl rfl, hh0]; rfl
    have hS1 : sumLevel 5 1 (fun x => boolToInt (h x)) = 0 := by
      simp only [sumLevel]
      rw [show consVec false (consVec false (consVec false (consVec false (consVec true Fin.elim0)))) = unitVec 5 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec false (consVec false (consVec true (consVec false Fin.elim0)))) = unitVec 5 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec false (consVec true (consVec false (consVec false Fin.elim0)))) = unitVec 5 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec false (consVec true (consVec false (consVec false (consVec false Fin.elim0)))) = unitVec 5 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show consVec true (consVec false (consVec false (consVec false (consVec false Fin.elim0)))) = unitVec 5 0 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          hh1 4, hh1 3, hh1 2, hh1 1, hh1 0]; rfl
    rw [hS0, hS1] at hida hidb
    have hS5eq : vec5 true true true true true = (fun _ => true) := fin5_eq _ _ rfl rfl rfl rfl rfl
    rw [hS5eq, hall] at hida hidb
    rw [show vec5 false false false true true = pairVec 5 3 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true false true = pairVec 5 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false false true true false = pairVec 5 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false false true = pairVec 5 1 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false true false = pairVec 5 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true false false = pairVec 5 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false false true = pairVec 5 0 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false true false = pairVec 5 0 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true false false = pairVec 5 0 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false false false = pairVec 5 0 1 from fin5_eq _ _ rfl rfl rfl rfl rfl] at hida hidb
    rw [e01, e23] at hida hidb
    -- From hidb: S4 <= 5 and S5 = 1 => at most 1 of the remaining 8 edges can be true!
    have hbi : ∀ b : Bool, 0 ≤ boolToInt b ∧ boolToInt b ≤ 1 := fun b => by cases b <;> simp [boolToInt]
    have b4_1 := hbi (h (vec5 false true true true true))
    have b4_2 := hbi (h (vec5 true false true true true))
    have b4_3 := hbi (h (vec5 true true false true true))
    have b4_4 := hbi (h (vec5 true true true false true))
    have b4_5 := hbi (h (vec5 true true true true false))
    have hbf : boolToInt false = 0 := rfl
    have hbt : boolToInt true = 1 := rfl
    simp only [hbt] at hida hidb
    have hS2_le1 : boolToInt (h (pairVec 5 3 4)) + boolToInt (h (pairVec 5 2 4)) +
        boolToInt (h (pairVec 5 1 4)) + boolToInt (h (pairVec 5 1 3)) +
        boolToInt (h (pairVec 5 1 2)) + boolToInt (h (pairVec 5 0 4)) +
        boolToInt (h (pairVec 5 0 3)) + boolToInt (h (pairVec 5 0 2)) ≤ 1 := by omega
    -- Also rewrite triples in hida
    rw [show vec5 false false true true true = tripleVec 5 2 3 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true false true true = tripleVec 5 1 3 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true false true = tripleVec 5 1 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 false true true true false = tripleVec 5 1 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false false true true = tripleVec 5 0 3 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true false true = tripleVec 5 0 2 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true false true true false = tripleVec 5 0 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false false true = tripleVec 5 0 1 4 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true false true false = tripleVec 5 0 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
        show vec5 true true true false false = tripleVec 5 0 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl] at hida
    rw [h234, h014] at hida; simp only [hbt] at hida
    -- Helper: independent triple is true
    have ht_ind : ∀ a b c : Fin 5, a ≠ b -> a ≠ c -> b ≠ c ->
        h (pairVec 5 a b) = false -> h (pairVec 5 a c) = false -> h (pairVec 5 b c) = false ->
        h (tripleVec 5 a b c) = true := by
      intro a b c hab hac hbc h1 h2 h3
      rcases hhno a b c hab hac hbc with r | r | r | r
      · rw [h1] at r; exact absurd r (by decide)
      · rw [h2] at r; exact absurd r (by decide)
      · rw [h3] at r; exact absurd r (by decide)
      · exact r
    -- Helper for Case A: exactly 1 edge between {0,1} and {2,3}, e.g. e02 = true (all other 7 = false)
    -- Apply deg3_alt_sum_4 on {0,1,2,3}: S0=0, S1=0, S2=3, S4=1 => all 4 triples in {0,1,2,3} are 1 => S3 >= 9 > 7!
    have hcaseA : h (pairVec 5 0 4) = false -> h (pairVec 5 1 4) = false ->
        h (pairVec 5 2 4) = false -> h (pairVec 5 3 4) = false ->
        boolToInt (h (pairVec 5 0 2)) + boolToInt (h (pairVec 5 0 3)) +
        boolToInt (h (pairVec 5 1 2)) + boolToInt (h (pairVec 5 1 3)) = 1 -> False := by
      intro f04 f14 f24 f34 hsum1
      let psi : Fin 5 -> SubstVal 4 := fun k => if hlt : k.val < 4 then SubstVal.var ⟨k.val, hlt⟩ else SubstVal.constFalse
      have halt := deg3_alt_sum_4 (hasDegLe_subst psi hh)
      rw [sumLevel4_alt_expand] at halt
      have heq4 : ∀ b0 b1 b2 b3 : Bool, (fun k => evalSubstVal (psi k) (vec4 b0 b1 b2 b3)) = vec5 b0 b1 b2 b3 false := by
        intro b0 b1 b2 b3; funext k; match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
      simp only [heq4] at halt
      rw [show vec5 false false false false false = (fun _ => false) from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false false false true false = unitVec 5 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false false true false false = unitVec 5 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false true false false false = unitVec 5 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true false false false false = unitVec 5 0 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false false true true false = pairVec 5 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false true false true false = pairVec 5 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false true true false false = pairVec 5 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true false false true false = pairVec 5 0 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true false true false false = pairVec 5 0 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true true false false false = pairVec 5 0 1 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 false true true true false = tripleVec 5 1 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true false true true false = tripleVec 5 0 2 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true true false true false = tripleVec 5 0 1 3 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true true true false false = tripleVec 5 0 1 2 from fin5_eq _ _ rfl rfl rfl rfl rfl,
          show vec5 true true true true false = (fun k => decide (k = 0) || decide (k = 1) || decide (k = 2) || decide (k = 3)) from fin5_eq _ _ rfl rfl rfl rfl rfl] at halt
      rw [hh0, hh1 3, hh1 2, hh1 1, hh1 0, e01, e23, h0123] at halt
      simp only [hbt] at halt
      -- From halt: sum of 4 triples in {0,1,2,3} = 4, and at least 3 of {024, 034, 124, 134} are independent!
      have b_024 := hbi (h (tripleVec 5 0 2 4))
      have b_034 := hbi (h (tripleVec 5 0 3 4))
      have b_124 := hbi (h (tripleVec 5 1 2 4))
      have b_134 := hbi (h (tripleVec 5 1 3 4))
      have h3_ind : boolToInt (h (tripleVec 5 0 2 4)) + boolToInt (h (tripleVec 5 0 3 4)) +
          boolToInt (h (tripleVec 5 1 2 4)) + boolToInt (h (tripleVec 5 1 3 4)) ≥ 3 := by
        have h02_b := hbi (h (pairVec 5 0 2)); have h03_b := hbi (h (pairVec 5 0 3))
        have h12_b := hbi (h (pairVec 5 1 2)); have h13_b := hbi (h (pairVec 5 1 3))
        cases c02 : h (pairVec 5 0 2) <;> cases c03 : h (pairVec 5 0 3) <;>
          cases c12 : h (pairVec 5 1 2) <;> cases c13 : h (pairVec 5 1 3)
        all_goals (rw [c02, c03, c12, c13] at hsum1; simp only [hbf, hbt] at hsum1; try omega)
        · have t1 := ht_ind 0 2 4 (by decide) (by decide) (by decide) c02 f04 f24
          have t2 := ht_ind 0 3 4 (by decide) (by decide) (by decide) c03 f04 f34
          have t3 := ht_ind 1 2 4 (by decide) (by decide) (by decide) c12 f14 f24
          rw [t1, t2, t3]; simp only [hbt]; omega
        · have t1 := ht_ind 0 2 4 (by decide) (by decide) (by decide) c02 f04 f24
          have t2 := ht_ind 0 3 4 (by decide) (by decide) (by decide) c03 f04 f34
          have t3 := ht_ind 1 3 4 (by decide) (by decide) (by decide) c13 f14 f34
          rw [t1, t2, t3]; simp only [hbt]; omega
        · have t1 := ht_ind 0 2 4 (by decide) (by decide) (by decide) c02 f04 f24
          have t2 := ht_ind 1 2 4 (by decide) (by decide) (by decide) c12 f14 f24
          have t3 := ht_ind 1 3 4 (by decide) (by decide) (by decide) c13 f14 f34
          rw [t1, t2, t3]; simp only [hbt]; omega
        · have t1 := ht_ind 0 3 4 (by decide) (by decide) (by decide) c03 f04 f34
          have t2 := ht_ind 1 2 4 (by decide) (by decide) (by decide) c12 f14 f24
          have t3 := ht_ind 1 3 4 (by decide) (by decide) (by decide) c13 f14 f34
          rw [t1, t2, t3]; simp only [hbt]; omega
      rw [f04, f14, f24, f34] at hida; simp only [hbf] at hida
      omega
    -- Helper for Case B: 3rd edge is incident to 4:
    -- Suppose {x, 4} is true with x ∈ {0,1} (with partner y ∈ {0,1} and disjoint edge {2,3}):
    -- Then ({x,4}, {2,3}) is disjoint with 5th vertex y -> hhdisj gives h(23y) = 1!
    -- Apply deg3_alt_sum_4 on {y, 2, 3, 4}: S0=0, S1=0, S2=1 ({2,3}), S3=4 ({23y, 234, y24, y34}), S4<=1 -> contradiction!
    have hcaseB_01 : ∀ x y : Fin 5, (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ->
        h (pairVec 5 x 4) = true -> h (pairVec 5 y 4) = false ->
        h (pairVec 5 2 4) = false -> h (pairVec 5 3 4) = false ->
        h (pairVec 5 y 2) = false -> h (pairVec 5 y 3) = false -> False := by
      intro x y hxy hex4 fey4 f24 f34 fey2 fey3
      have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      have hx2 : x ≠ 2 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hx3 : x ≠ 3 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hx4 : x ≠ 4 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hy2 : y ≠ 2 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have hy3 : y ≠ 3 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have hy4 : y ≠ 4 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have h23y : h (tripleVec 5 2 3 y) = true :=
        (hhdisj x 4 2 3 y hx4 hx2 hx3 hxy_ne (by decide) (by decide) (Ne.symm hy4) (by decide) (Ne.symm hy2) (Ne.symm hy3) hex4 e23).2.1
      have hy24 := ht_ind y 2 4 hy2 hy4 (by decide) fey2 fey4 f24
      have hy34 := ht_ind y 3 4 hy3 hy4 (by decide) fey3 fey4 f34
      let psi : Fin 5 -> SubstVal 4 := fun k =>
        if k = y then SubstVal.var 0 else if k = 2 then SubstVal.var 1
        else if k = 3 then SubstVal.var 2 else if k = 4 then SubstVal.var 3 else SubstVal.constFalse
      have halt := deg3_alt_sum_4 (hasDegLe_subst psi hh)
      rw [sumLevel4_alt_expand] at halt
      have hvec : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 5 -> Bool),
          target y = b0 -> target 2 = b1 -> target 3 = b2 -> target 4 = b3 ->
          (∀ k : Fin 5, k ≠ y -> k ≠ 2 -> k ≠ 3 -> k ≠ 4 -> target k = false) ->
          (fun k => evalSubstVal (psi k) (vec4 b0 b1 b2 b3)) = target := by
        intro b0 b1 b2 b3 target ty t2 t3 t4 tother
        funext k; dsimp only [psi, vec4, consVec]
        by_cases h0 : k = y; · subst h0; simp only [↓reduceIte, ty]; rfl
        by_cases h1 : k = 2; · subst h1; simp only [h0, ↓reduceIte, t2]; rfl
        by_cases h2 : k = 3; · subst h2; simp only [h0, h1, ↓reduceIte, t3]; rfl
        by_cases h3 : k = 4; · subst h3; simp only [h0, h1, h2, ↓reduceIte, t4]; rfl
        simp only [h0, h1, h2, h3, ↓reduceIte, evalSubstVal, tother k h0 h1 h2 h3]
      rw [hvec false false false false (fun _ => false) rfl rfl rfl rfl (fun _ _ _ _ _ => rfl),
          hvec false false false true (unitVec 5 4) (by simp [unitVec, hy4]) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec]) (fun k _ _ _ hk => by simp [unitVec, hk]),
          hvec false false true false (unitVec 5 3) (by simp [unitVec, hy3]) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec]) (fun k _ _ hk _ => by simp [unitVec, hk]),
          hvec false true false false (unitVec 5 2) (by simp [unitVec, hy2]) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec]) (fun k _ hk _ _ => by simp [unitVec, hk]),
          hvec true false false false (unitVec 5 y) (by simp [unitVec]) (by simp [unitVec, Ne.symm hy2]) (by simp [unitVec, Ne.symm hy3]) (by simp [unitVec, Ne.symm hy4]) (fun k hk _ _ _ => by simp [unitVec, hk]),
          hvec false false true true (pairVec 5 3 4) (by simp [pairVec, hy3, hy4]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec]) (fun k _ _ h1 h2 => by simp [pairVec, h1, h2]),
          hvec false true false true (pairVec 5 2 4) (by simp [pairVec, hy2, hy4]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec]) (fun k _ h1 _ h2 => by simp [pairVec, h1, h2]),
          hvec false true true false (pairVec 5 2 3) (by simp [pairVec, hy2, hy3]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec]) (fun k _ h1 h2 _ => by simp [pairVec, h1, h2]),
          hvec true false false true (pairVec 5 y 4) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy2]) (by simp [pairVec, Ne.symm hy3]) (by simp [pairVec]) (fun k h1 _ _ h2 => by simp [pairVec, h1, h2]),
          hvec true false true false (pairVec 5 y 3) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy2]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy4]) (fun k h1 _ h2 _ => by simp [pairVec, h1, h2]),
          hvec true true false false (pairVec 5 y 2) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy3]) (by simp [pairVec, Ne.symm hy4]) (fun k h1 h2 _ _ => by simp [pairVec, h1, h2]),
          hvec false true true true (tripleVec 5 2 3 4) (by simp [tripleVec, hy2, hy3, hy4]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k _ h1 h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true false true true (tripleVec 5 y 3 4) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hy2]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k h1 _ h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true false true (tripleVec 5 y 2 4) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hy3]) (by simp [tripleVec]) (fun k h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true true false (tripleVec 5 2 3 y) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hy4]) (fun k h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])] at halt
      rw [hh0, hh1 4, hh1 3, hh1 2, hh1 y, f34, f24, e23, fey4, fey3, fey2, h234, hy34, hy24, h23y] at halt
      have h4b := hbi (h (fun k => evalSubstVal (psi k) (vec4 true true true true)))
      simp only [hbt] at halt
      omega
    -- Symmetric helper for {x, 4} with x ∈ {2,3}:
    have hcaseB_23 : ∀ x y : Fin 5, (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ->
        h (pairVec 5 x 4) = true -> h (pairVec 5 y 4) = false ->
        h (pairVec 5 0 4) = false -> h (pairVec 5 1 4) = false ->
        h (pairVec 5 0 y) = false -> h (pairVec 5 1 y) = false -> False := by
      intro x y hxy hex4 fey4 f04 f14 f0y f1y
      have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      have hx0 : x ≠ 0 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hx1 : x ≠ 1 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hx4 : x ≠ 4 := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have hy0 : y ≠ 0 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have hy1 : y ≠ 1 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have hy4 : y ≠ 4 := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      have h01y : h (tripleVec 5 0 1 y) = true :=
        (hhdisj x 4 0 1 y hx4 hx0 hx1 hxy_ne (by decide) (by decide) (Ne.symm hy4) (by decide) (Ne.symm hy0) (Ne.symm hy1) hex4 e01).2.1
      have h0y4 := ht_ind 0 y 4 (Ne.symm hy0) (by decide) hy4 f0y f04 fey4
      have h1y4 := ht_ind 1 y 4 (Ne.symm hy1) (by decide) hy4 f1y f14 fey4
      let psi : Fin 5 -> SubstVal 4 := fun k =>
        if k = 0 then SubstVal.var 0 else if k = 1 then SubstVal.var 1
        else if k = y then SubstVal.var 2 else if k = 4 then SubstVal.var 3 else SubstVal.constFalse
      have halt := deg3_alt_sum_4 (hasDegLe_subst psi hh)
      rw [sumLevel4_alt_expand] at halt
      have hvec : ∀ (b0 b1 b2 b3 : Bool) (target : Fin 5 -> Bool),
          target 0 = b0 -> target 1 = b1 -> target y = b2 -> target 4 = b3 ->
          (∀ k : Fin 5, k ≠ 0 -> k ≠ 1 -> k ≠ y -> k ≠ 4 -> target k = false) ->
          (fun k => evalSubstVal (psi k) (vec4 b0 b1 b2 b3)) = target := by
        intro b0 b1 b2 b3 target t0 t1 ty t4 tother
        funext k; dsimp only [psi, vec4, consVec]
        by_cases h0 : k = 0; · subst h0; simp only [↓reduceIte, t0]; rfl
        by_cases h1 : k = 1; · subst h1; simp only [h0, ↓reduceIte, t1]; rfl
        by_cases h2 : k = y; · subst h2; simp only [h0, h1, ↓reduceIte, ty]; rfl
        by_cases h3 : k = 4; · subst h3; simp only [h0, h1, h2, ↓reduceIte, t4]; rfl
        simp only [h0, h1, h2, h3, ↓reduceIte, evalSubstVal, tother k h0 h1 h2 h3]
      rw [hvec false false false false (fun _ => false) rfl rfl rfl rfl (fun _ _ _ _ _ => rfl),
          hvec false false false true (unitVec 5 4) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec, hy4]) (by simp [unitVec]) (fun k _ _ _ hk => by simp [unitVec, hk]),
          hvec false false true false (unitVec 5 y) (by simp [unitVec, Ne.symm hy0]) (by simp [unitVec, Ne.symm hy1]) (by simp [unitVec]) (by simp [unitVec, Ne.symm hy4]) (fun k _ _ hk _ => by simp [unitVec, hk]),
          hvec false true false false (unitVec 5 1) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec, hy1]) (by simp [unitVec]) (fun k _ hk _ _ => by simp [unitVec, hk]),
          hvec true false false false (unitVec 5 0) (by simp [unitVec]) (by simp [unitVec]) (by simp [unitVec, hy0]) (by simp [unitVec]) (fun k hk _ _ _ => by simp [unitVec, hk]),
          hvec false false true true (pairVec 5 y 4) (by simp [pairVec, Ne.symm hy0]) (by simp [pairVec, Ne.symm hy1]) (by simp [pairVec]) (by simp [pairVec]) (fun k _ _ h1 h2 => by simp [pairVec, h1, h2]),
          hvec false true false true (pairVec 5 1 4) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hy1, hy4]) (by simp [pairVec]) (fun k _ h1 _ h2 => by simp [pairVec, h1, h2]),
          hvec false true true false (pairVec 5 1 y) (by simp [pairVec, Ne.symm hy0]) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy4]) (fun k _ h1 h2 _ => by simp [pairVec, h1, h2]),
          hvec true false false true (pairVec 5 0 4) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hy0, hy4]) (by simp [pairVec]) (fun k h1 _ _ h2 => by simp [pairVec, h1, h2]),
          hvec true false true false (pairVec 5 0 y) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy1]) (by simp [pairVec]) (by simp [pairVec, Ne.symm hy4]) (fun k h1 _ h2 _ => by simp [pairVec, h1, h2]),
          hvec true true false false (pairVec 5 0 1) (by simp [pairVec]) (by simp [pairVec]) (by simp [pairVec, hy0, hy1]) (by simp [pairVec]) (fun k h1 h2 _ _ => by simp [pairVec, h1, h2]),
          hvec false true true true (tripleVec 5 1 y 4) (by simp [tripleVec, Ne.symm hy0]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k _ h1 h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true false true true (tripleVec 5 0 y 4) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hy1]) (by simp [tripleVec]) (by simp [tripleVec]) (fun k h1 _ h2 h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true false true (tripleVec 5 0 1 4) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, hy0, hy1, hy4]) (by simp [tripleVec]) (fun k h1 h2 _ h3 => by simp [tripleVec, h1, h2, h3]),
          hvec true true true false (tripleVec 5 0 1 y) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec]) (by simp [tripleVec, Ne.symm hy4]) (fun k h1 h2 h3 _ => by simp [tripleVec, h1, h2, h3])] at halt
      rw [hh0, hh1 4, hh1 y, hh1 1, hh1 0, fey4, f14, f1y, f04, f0y, e01, h1y4, h0y4, h014, h01y] at halt
      have h4b := hbi (h (fun k => evalSubstVal (psi k) (vec4 true true true true)))
      simp only [hbt] at halt
      omega
    -- Now split on whether any of the 4 edges incident to 4 is true, or any of the 4 cross edges is true!
    cases c04 : h (pairVec 5 0 4) <;> cases c14 : h (pairVec 5 1 4) <;>
      cases c24 : h (pairVec 5 2 4) <;> cases c34 : h (pairVec 5 3 4)
    all_goals
      (rw [c04, c14, c24, c34] at hS2_le1; simp only [hbf, hbt] at hS2_le1)
      (have b02 := hbi (h (pairVec 5 0 2)); have b03 := hbi (h (pairVec 5 0 3))
       have b12 := hbi (h (pairVec 5 1 2)); have b13 := hbi (h (pairVec 5 1 3)))
      (try omega)
    · -- All 4 edges incident to 4 are false: either 0 cross edges (S2=2) or 1 cross edge (Case A)
      by_cases hsum0 : boolToInt (h (pairVec 5 0 2)) + boolToInt (h (pairVec 5 0 3)) +
          boolToInt (h (pairVec 5 1 2)) + boolToInt (h (pairVec 5 1 3)) = 0
      · have f02 : h (pairVec 5 0 2) = false := by cases hv : h (pairVec 5 0 2) with | false => rfl | true => rw [hv] at hsum0; simp only [hbt] at hsum0; omega
        have f03 : h (pairVec 5 0 3) = false := by cases hv : h (pairVec 5 0 3) with | false => rfl | true => rw [hv] at hsum0; simp only [hbt] at hsum0; omega
        have f12 : h (pairVec 5 1 2) = false := by cases hv : h (pairVec 5 1 2) with | false => rfl | true => rw [hv] at hsum0; simp only [hbt] at hsum0; omega
        have f13 : h (pairVec 5 1 3) = false := by cases hv : h (pairVec 5 1 3) with | false => rfl | true => rw [hv] at hsum0; simp only [hbt] at hsum0; omega
        have t024 := ht_ind 0 2 4 (by decide) (by decide) (by decide) f02 c04 c24
        have t034 := ht_ind 0 3 4 (by decide) (by decide) (by decide) f03 c04 c34
        have t124 := ht_ind 1 2 4 (by decide) (by decide) (by decide) f12 c14 c24
        have t134 := ht_ind 1 3 4 (by decide) (by decide) (by decide) f13 c14 c34
        rw [c04, c14, c24, c34, f02, f03, f12, f13, t024, t034, t124, t134] at hida
        have bt1 := hbi (h (tripleVec 5 0 1 2)); have bt2 := hbi (h (tripleVec 5 0 1 3))
        have bt3 := hbi (h (tripleVec 5 0 2 3)); have bt4 := hbi (h (tripleVec 5 1 2 3))
        simp only [hbf, hbt] at hida; omega
      · exact hcaseA c04 c14 c24 c34 (by omega)
    · -- c34 = true, all other 7 edges false -> Case B with x=3, y=2
      have f02 : h (pairVec 5 0 2) = false := by cases hv : h (pairVec 5 0 2) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      have f12 : h (pairVec 5 1 2) = false := by cases hv : h (pairVec 5 1 2) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      exact hcaseB_23 3 2 (Or.inr ⟨rfl, rfl⟩) c34 c24 c04 c14 f02 f12
    · -- c24 = true, all other 7 edges false -> Case B with x=2, y=3
      have f03 : h (pairVec 5 0 3) = false := by cases hv : h (pairVec 5 0 3) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      have f13 : h (pairVec 5 1 3) = false := by cases hv : h (pairVec 5 1 3) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      exact hcaseB_23 2 3 (Or.inl ⟨rfl, rfl⟩) c24 c34 c04 c14 f03 f13
    · -- c14 = true, all other 7 edges false -> Case B with x=1, y=0
      have f02 : h (pairVec 5 0 2) = false := by cases hv : h (pairVec 5 0 2) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      have f03 : h (pairVec 5 0 3) = false := by cases hv : h (pairVec 5 0 3) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      exact hcaseB_01 1 0 (Or.inr ⟨rfl, rfl⟩) c14 c04 c24 c34 f02 f03
    · -- c04 = true, all other 7 edges false -> Case B with x=0, y=1
      have f12 : h (pairVec 5 1 2) = false := by cases hv : h (pairVec 5 1 2) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      have f13 : h (pairVec 5 1 3) = false := by cases hv : h (pairVec 5 1 3) with | false => rfl | true => rw [hv] at hS2_le1; simp only [hbt] at hS2_le1; omega
      exact hcaseB_01 0 1 (Or.inl ⟨rfl, rfl⟩) c04 c14 c24 c34 f12 f13
  -- Finally, combine via graph dichotomy on the 10 edges of Fin 5!
  have hno_disj : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      ¬(g (pairVec 5 a b) = true ∧ g (pairVec 5 c d) = true) := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde ⟨h1, h2⟩
    rcases hreindex a b c d e hab hac had hae hbc hbd hbe hcd hce hde with ⟨g', hg', hg'0, hg'1, hg'no, hg'disj, hg'pair⟩
    exact hcanon_disj hg' hg'0 hg'1 hg'no hg'disj (by rw [hg'pair 0 1]; exact h1) (by rw [hg'pair 2 3]; exact h2)
  have hno_indep4 : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      g (pairVec 5 a b) = false -> g (pairVec 5 a c) = false -> g (pairVec 5 a d) = false ->
      g (pairVec 5 b c) = false -> g (pairVec 5 b d) = false -> g (pairVec 5 c d) = false -> False := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde fab fac fad fbc fbd fcd
    rcases hreindex a b c d e hab hac had hae hbc hbd hbe hcd hce hde with ⟨g', hg', hg'0, hg'1, hg'no, _, hg'pair⟩
    exact hcanon_indep4 hg' hg'0 hg'1 hg'no
      (by rw [hg'pair 0 1]; exact fab) (by rw [hg'pair 0 2]; exact fac) (by rw [hg'pair 0 3]; exact fad)
      (by rw [hg'pair 1 2]; exact fbc) (by rw [hg'pair 1 3]; exact fbd) (by rw [hg'pair 2 3]; exact fcd)
  have hno_tri : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      g (pairVec 5 a b) = true -> g (pairVec 5 a c) = true -> g (pairVec 5 b c) = true -> False := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde eab eac ebc
    rcases hreindex a b c d e hab hac had hae hbc hbd hbe hcd hce hde with ⟨g', hg', hg'0, hg'1, hg'no, _, hg'pair⟩
    have hkill : ∀ u v x y z : Fin 5,
        u ≠ v -> u ≠ x -> u ≠ y -> u ≠ z -> v ≠ x -> v ≠ y -> v ≠ z -> x ≠ y -> x ≠ z -> y ≠ z ->
        g (pairVec 5 u v) = true -> g (pairVec 5 x y) = false := by
      intro u v x y z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 huv
      cases hv : g (pairVec 5 x y) with
      | false => rfl
      | true => exact absurd ⟨huv, hv⟩ (hno_disj u v x y z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    exact hcanon_tri hg' hg'0 hg'1 hg'no
      (by rw [hg'pair 0 1]; exact eab) (by rw [hg'pair 0 2]; exact eac) (by rw [hg'pair 1 2]; exact ebc)
      (by rw [hg'pair 0 3]; exact hkill b c a d e hbc (Ne.symm hab) hbd hbe (Ne.symm hac) hcd hce had hae hde ebc)
      (by rw [hg'pair 0 4]; exact hkill b c a e d hbc (Ne.symm hab) hbe hbd (Ne.symm hac) hce hcd hae had (Ne.symm hde) ebc)
      (by rw [hg'pair 1 3]; exact hkill a c b d e hac hab had hae (Ne.symm hbc) hcd hce hbd hbe hde eac)
      (by rw [hg'pair 1 4]; exact hkill a c b e d hac hab hae had (Ne.symm hbc) hce hcd hbe hbd (Ne.symm hde) eac)
      (by rw [hg'pair 2 3]; exact hkill a b c d e hab hac had hae hbc hbd hbe hcd hce hde eab)
      (by rw [hg'pair 2 4]; exact hkill a b c e d hab hac hae had hbc hbe hbd hce hcd (Ne.symm hde) eab)
      (by rw [hg'pair 3 4]; exact hkill a b d e c hab had hae hac hbd hbe hbc hde (Ne.symm hcd) (Ne.symm hce) eab)
  -- Graph dichotomy: if any edge {a,b} exists, then either there's a triangle or 4 independent vertices!
  -- If NO edge exists at all, {0,1,2,3} is independent!
  have hedge_contra : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      g (pairVec 5 a b) = true -> False := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde eab
    -- By hno_disj with {a,b}, all 3 edges in {c,d,e} are false!
    have fcd : g (pairVec 5 c d) = false := by cases hv : g (pairVec 5 c d) with | false => rfl | true => exact absurd ⟨eab, hv⟩ (hno_disj a b c d e hab hac had hae hbc hbd hbe hcd hce hde)
    have fce : g (pairVec 5 c e) = false := by cases hv : g (pairVec 5 c e) with | false => rfl | true => exact absurd ⟨eab, hv⟩ (hno_disj a b c e d hab hac hae had hbc hbe hbd hce hcd (Ne.symm hde))
    have fde : g (pairVec 5 d e) = false := by cases hv : g (pairVec 5 d e) with | false => rfl | true => exact absurd ⟨eab, hv⟩ (hno_disj a b d e c hab had hae hac hbd hbe hbc hde (Ne.symm hcd) (Ne.symm hce))
    -- Now check edges between {a,b} and {c,d,e}:
    -- If b has no edges to {c,d,e}, then {b,c,d,e} is independent!
    -- If a has no edges to {c,d,e}, then {a,c,d,e} is independent!
    -- Otherwise a has an edge to x ∈ {c,d,e} and b has an edge to y ∈ {c,d,e}:
    --   if x = y -> triangle {a,b,x}!
    --   if x ≠ y -> disjoint edges {a,x} and {b,y}!
    cases hbc_v : g (pairVec 5 b c)
    · cases hbd_v : g (pairVec 5 b d)
      · cases hbe_v : g (pairVec 5 b e)
        · exact hno_indep4 b c d e a hbc hbd hbe (Ne.symm hab) hcd hce (Ne.symm hac) hde (Ne.symm had) (Ne.symm hae) hbc_v hbd_v hbe_v fcd fce fde
        · -- b-e is true: so a-c, a-d are false (disjoint from b-e), and a-e is false (triangle a-b-e)!
          have fac : g (pairVec 5 a c) = false := by cases hv : g (pairVec 5 a c) with | false => rfl | true => exact absurd ⟨hv, hbe_v⟩ (hno_disj a c b e d hac hab hae had (Ne.symm hbc) hce hcd hbe hbd (Ne.symm hde))
          have fad : g (pairVec 5 a d) = false := by cases hv : g (pairVec 5 a d) with | false => rfl | true => exact absurd ⟨hv, hbe_v⟩ (hno_disj a d b e c had hab hae hac (Ne.symm hbd) hde (Ne.symm hcd) hbe hbc (Ne.symm hce))
          have fae : g (pairVec 5 a e) = false := by cases hv : g (pairVec 5 a e) with | false => rfl | true => exact False.elim (hno_tri a b e c d hab hae hac had hbe hbc hbd (Ne.symm hce) (Ne.symm hde) hcd eab hv hbe_v)
          exact hno_indep4 a c d e b hac had hae hab hcd hce (Ne.symm hbc) hde (Ne.symm hbd) (Ne.symm hbe) fac fad fae fcd fce fde
      · -- b-d is true
        have fac : g (pairVec 5 a c) = false := by cases hv : g (pairVec 5 a c) with | false => rfl | true => exact absurd ⟨hv, hbd_v⟩ (hno_disj a c b d e hac hab had hae (Ne.symm hbc) hcd hce hbd hbe hde)
        have fae : g (pairVec 5 a e) = false := by cases hv : g (pairVec 5 a e) with | false => rfl | true => exact absurd ⟨hv, hbd_v⟩ (hno_disj a e b d c hae hab had hac (Ne.symm hbe) (Ne.symm hde) (Ne.symm hce) hbd hbc (Ne.symm hcd))
        have fad : g (pairVec 5 a d) = false := by cases hv : g (pairVec 5 a d) with | false => rfl | true => exact False.elim (hno_tri a b d c e hab had hac hae hbd hbc hbe (Ne.symm hcd) hde hce eab hv hbd_v)
        exact hno_indep4 a c d e b hac had hae hab hcd hce (Ne.symm hbc) hde (Ne.symm hbd) (Ne.symm hbe) fac fad fae fcd fce fde
    · -- b-c is true
      have fad : g (pairVec 5 a d) = false := by cases hv : g (pairVec 5 a d) with | false => rfl | true => exact absurd ⟨hv, hbc_v⟩ (hno_disj a d b c e had hab hac hae (Ne.symm hbd) (Ne.symm hcd) hde hbc hbe hce)
      have fae : g (pairVec 5 a e) = false := by cases hv : g (pairVec 5 a e) with | false => rfl | true => exact absurd ⟨hv, hbc_v⟩ (hno_disj a e b c d hae hab hac had (Ne.symm hbe) (Ne.symm hce) (Ne.symm hde) hbc hbd hcd)
      have fac : g (pairVec 5 a c) = false := by cases hv : g (pairVec 5 a c) with | false => rfl | true => exact False.elim (hno_tri a b c d e hab hac had hae hbc hbd hbe hcd hce hde eab hv hbc_v)
      exact hno_indep4 a c d e b hac had hae hab hcd hce (Ne.symm hbc) hde (Ne.symm hbd) (Ne.symm hbe) fac fad fae fcd fce fde
  -- Now every single edge in {0,1,2,3} must be false -> hno_indep4 on (0,1,2,3,4)!
  have f01 : g (pairVec 5 0 1) = false := by cases hv : g (pairVec 5 0 1) with | false => rfl | true => exact False.elim (hedge_contra 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  have f02 : g (pairVec 5 0 2) = false := by cases hv : g (pairVec 5 0 2) with | false => rfl | true => exact False.elim (hedge_contra 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  have f03 : g (pairVec 5 0 3) = false := by cases hv : g (pairVec 5 0 3) with | false => rfl | true => exact False.elim (hedge_contra 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  have f12 : g (pairVec 5 1 2) = false := by cases hv : g (pairVec 5 1 2) with | false => rfl | true => exact False.elim (hedge_contra 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  have f13 : g (pairVec 5 1 3) = false := by cases hv : g (pairVec 5 1 3) with | false => rfl | true => exact False.elim (hedge_contra 1 3 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  have f23 : g (pairVec 5 2 3) = false := by cases hv : g (pairVec 5 2 3) with | false => rfl | true => exact False.elim (hedge_contra 2 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv)
  exact hno_indep4 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f01 f02 f03 f12 f13 f23

/-- Canonical `|S| = 4, |U| = 5` theorem on `Fin 9`: impossible to have no all-zero triple in `{4,5,6,7,8}`. -/
theorem deg3_n9_case_S4_U5_canonical {f : (Fin 9 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f)
    (hf0 : f (fun _ => false) = false)
    (hs0 : f (unitVec 9 0) = true) (hs1 : f (unitVec 9 1) = true)
    (hs2 : f (unitVec 9 2) = true) (hs3 : f (unitVec 9 3) = true)
    (hu4 : f (unitVec 9 4) = false) (hu5 : f (unitVec 9 5) = false)
    (hu6 : f (unitVec 9 6) = false) (hu7 : f (unitVec 9 7) = false) (hu8 : f (unitVec 9 8) = false)
    (hno : ∀ a b c : Fin 9, a.val ≥ 4 -> b.val ≥ 4 -> c.val ≥ 4 ->
      a ≠ b -> a ≠ c -> b ≠ c ->
      f (pairVec 9 a b) = true ∨ f (pairVec 9 a c) = true ∨
      f (pairVec 9 b c) = true ∨ f (tripleVec 9 a b c) = true) :
    False := by
  let phi : Fin 9 -> SubstVal 5 := fun k =>
    if hlt : k.val < 4 then SubstVal.constFalse else SubstVal.var ⟨k.val - 4, by omega⟩
  let g : (Fin 5 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
  have hg_deg : BoolHasDegLe 3 g := hasDegLe_subst phi hf
  let lift : Fin 5 -> Fin 9 := fun i => ⟨i.val + 4, by omega⟩
  have hlift_inj : Function.Injective lift := fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [lift] at this; omega)
  have hphi_0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
    funext k; dsimp only [phi]; split <;> rfl
  have hg0 : g (fun _ => false) = false := by dsimp only [g]; rw [hphi_0]; exact hf0
  have hphi_unit : ∀ i : Fin 5, (fun k => evalSubstVal (phi k) (unitVec 5 i)) = unitVec 9 (lift i) := by
    intro i; funext k; dsimp only [phi, unitVec, lift]
    by_cases hlt : k.val < 4
    · have hne : k ≠ ⟨i.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, hne, evalSubstVal]
    · simp only [hlt, ↓reduceDIte, evalSubstVal, unitVec, decide_eq_decide, Fin.ext_iff]; omega
  have hg1 : ∀ i : Fin 5, g (unitVec 5 i) = false := by
    intro i; dsimp only [g]; rw [hphi_unit]
    match i with | ⟨0,_⟩ => exact hu4 | ⟨1,_⟩ => exact hu5 | ⟨2,_⟩ => exact hu6 | ⟨3,_⟩ => exact hu7 | ⟨4,_⟩ => exact hu8
  have hphi_pair : ∀ i j : Fin 5, (fun k => evalSubstVal (phi k) (pairVec 5 i j)) = pairVec 9 (lift i) (lift j) := by
    intro i j; funext k; dsimp only [phi, pairVec, lift]
    by_cases hlt : k.val < 4
    · have h1 : k ≠ ⟨i.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : k ≠ ⟨j.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, h1, h2, evalSubstVal]
    · simp only [hlt, ↓reduceDIte, evalSubstVal, pairVec]
      have eq1 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = i) = decide (k = ⟨i.val + 4, by omega⟩) := by
        simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq2 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = j) = decide (k = ⟨j.val + 4, by omega⟩) := by
        simp only [decide_eq_decide, Fin.ext_iff]; omega
      rw [eq1, eq2]
  have hphi_triple : ∀ i j l : Fin 5, (fun k => evalSubstVal (phi k) (tripleVec 5 i j l)) = tripleVec 9 (lift i) (lift j) (lift l) := by
    intro i j l; funext k; dsimp only [phi, tripleVec, lift]
    by_cases hlt : k.val < 4
    · have h1 : k ≠ ⟨i.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : k ≠ ⟨j.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : k ≠ ⟨l.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, h1, h2, h3, evalSubstVal]
    · simp only [hlt, ↓reduceDIte, evalSubstVal, tripleVec]
      have eq1 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = i) = decide (k = ⟨i.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq2 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = j) = decide (k = ⟨j.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq3 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = l) = decide (k = ⟨l.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      rw [eq1, eq2, eq3]
  have hphi_quad : ∀ a b c d : Fin 5,
      (fun k => evalSubstVal (phi k) (fun x => decide (x = a) || decide (x = b) || decide (x = c) || decide (x = d))) =
      (fun k => decide (k = lift a) || decide (k = lift b) || decide (k = lift c) || decide (k = lift d)) := by
    intro a b c d; funext k; dsimp only [phi, lift]
    by_cases hlt : k.val < 4
    · have h1 : k ≠ ⟨a.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : k ≠ ⟨b.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : k ≠ ⟨c.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h4 : k ≠ ⟨d.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, h1, h2, h3, h4, evalSubstVal]
    · simp only [hlt, ↓reduceDIte, evalSubstVal]
      have eq1 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = a) = decide (k = ⟨a.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq2 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = b) = decide (k = ⟨b.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq3 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = c) = decide (k = ⟨c.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      have eq4 : decide ((⟨k.val - 4, by omega⟩ : Fin 5) = d) = decide (k = ⟨d.val + 4, by omega⟩) := by simp only [decide_eq_decide, Fin.ext_iff]; omega
      rw [eq1, eq2, eq3, eq4]
  have hphi_all : ∀ a b c d e : Fin 5,
      a ≠ b -> a ≠ c -> a ≠ d -> a ≠ e -> b ≠ c -> b ≠ d -> b ≠ e -> c ≠ d -> c ≠ e -> d ≠ e ->
      (fun k => evalSubstVal (phi k) (fun _ => true)) =
      (fun k => decide (k = lift a) || decide (k = lift b) || decide (k = lift c) || decide (k = lift d) || decide (k = lift e)) := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    funext k; dsimp only [phi, lift]
    by_cases hlt : k.val < 4
    · have h1 : k ≠ ⟨a.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : k ≠ ⟨b.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h3 : k ≠ ⟨c.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h4 : k ≠ ⟨d.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h5 : k ≠ ⟨e.val + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, h1, h2, h3, h4, h5, evalSubstVal]
    · simp only [hlt, ↓reduceDIte, evalSubstVal]
      have hk_mem : k.val - 4 = a.val ∨ k.val - 4 = b.val ∨ k.val - 4 = c.val ∨ k.val - 4 = d.val ∨ k.val - 4 = e.val := by
        have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
        have had' : a.val ≠ d.val := fun h => had (Fin.ext h)
        have hae' : a.val ≠ e.val := fun h => hae (Fin.ext h)
        have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        have hbd' : b.val ≠ d.val := fun h => hbd (Fin.ext h)
        have hbe' : b.val ≠ e.val := fun h => hbe (Fin.ext h)
        have hcd' : c.val ≠ d.val := fun h => hcd (Fin.ext h)
        have hce' : c.val ≠ e.val := fun h => hce (Fin.ext h)
        have hde' : d.val ≠ e.val := fun h => hde (Fin.ext h)
        omega
      rcases hk_mem with h | h | h | h | h
      · have : k = ⟨a.val + 4, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
      · have : k = ⟨b.val + 4, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
      · have : k = ⟨c.val + 4, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
      · have : k = ⟨d.val + 4, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
      · have : k = ⟨e.val + 4, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
  exact deg3_u5_with_disj_forces_impossible hg_deg hg0 hg1
    (fun a b c hab hac hbc => by
      dsimp only [g]; rw [hphi_pair, hphi_pair, hphi_pair, hphi_triple]
      exact hno (lift a) (lift b) (lift c) (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega)
        (fun h => hab (hlift_inj h)) (fun h => hac (hlift_inj h)) (fun h => hbc (hlift_inj h)))
    (fun a b c d e hab hac had hae hbc hbd hbe hcd hce hde h1 h2 => by
      dsimp only [g] at h1 h2 ⊢; rw [hphi_pair] at h1 h2
      rw [hphi_triple, hphi_triple, hphi_quad, hphi_all a b c d e hab hac had hae hbc hbd hbe hcd hce hde]
      exact deg3_n9_S4_U5_disj_forces hf hf0 hs0 hs1 hs2 hs3 (lift a) (lift b) (lift c) (lift d) (lift e)
        (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega) (by dsimp [lift]; omega)
        (fun h => hab (hlift_inj h)) (fun h => hac (hlift_inj h)) (fun h => had (hlift_inj h)) (fun h => hae (hlift_inj h))
        (fun h => hbc (hlift_inj h)) (fun h => hbd (hlift_inj h)) (fun h => hbe (hlift_inj h))
        (fun h => hcd (hlift_inj h)) (fun h => hce (hlift_inj h)) (fun h => hde (hlift_inj h)) h1 h2)

/-! ### Section 5: Main Certificate Theorem on `Fin 9` (`C(f) <= 6`) -/

/-- Exact `n = 9` certificate bound at `0^9` (`f(0^9) = false`):
    for every `f : (Fin 9 -> Bool) -> Bool` of real degree `<= 3` with `f(0^9) = false`,
    there exists a certificate `S : List (Fin 9)` of length `<= 6` certifying `f` at `0^9`. -/
theorem deg3_cert_le_6_n9_zero (f : (Fin 9 -> Bool) -> Bool)
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false) :
    ∃ S : List (Fin 9), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  by_cases hex : ∃ a b c : Fin 9, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      f (unitVec 9 a) = false ∧ f (unitVec 9 b) = false ∧ f (unitVec 9 c) = false ∧
      f (pairVec 9 a b) = false ∧ f (pairVec 9 a c) = false ∧ f (pairVec 9 b c) = false ∧
      f (tripleVec 9 a b c) = false
  · rcases hex with ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hab0, hac0, hbc0, habc0⟩
    exact cert_le_6_of_zero_triple hf0 hab hac hbc ha hb hc hab0 hac0 hbc0 habc0
  · have hno_zero_triple : ∀ a b c : Fin 9, a ≠ b -> a ≠ c -> b ≠ c ->
        f (unitVec 9 a) = false -> f (unitVec 9 b) = false -> f (unitVec 9 c) = false ->
        f (pairVec 9 a b) = true ∨ f (pairVec 9 a c) = true ∨
        f (pairVec 9 b c) = true ∨ f (tripleVec 9 a b c) = true := by
      intro a b c hab hac hbc ha hb hc
      cases h1 : f (pairVec 9 a b) with
      | true => exact Or.inl rfl
      | false =>
        cases h2 : f (pairVec 9 a c) with
        | true => exact Or.inr (Or.inl rfl)
        | false =>
          cases h3 : f (pairVec 9 b c) with
          | true => exact Or.inr (Or.inr (Or.inl rfl))
          | false =>
            cases h4 : f (tripleVec 9 a b c) with
            | true => exact Or.inr (Or.inr (Or.inr rfl))
            | false =>
              exact False.elim (hex ⟨a, b, c, hab, hac, hbc, ha, hb, hc, h1, h2, h3, h4⟩)
    let sensList : List (Fin 9) := (List.finRange 9).filter (fun k => f (unitVec 9 k))
    let insensList : List (Fin 9) := (List.finRange 9).filter (fun k => !(f (unitVec 9 k)))
    have hnodup_all : (List.finRange 9).Nodup := List.nodup_finRange 9
    have hnodup_s : sensList.Nodup := nodup_filter _ (List.finRange 9) hnodup_all
    have hnodup_u : insensList.Nodup := nodup_filter _ (List.finRange 9) hnodup_all
    have hlen_sum : sensList.length + insensList.length = 9 := by
      have h := filter_compl_length (fun k => f (unitVec 9 k)) (List.finRange 9)
      simp only [List.length_finRange] at h
      exact h
    have hmem_s : ∀ k ∈ sensList, f (unitVec 9 k) = true := by
      intro k hk
      exact (List.mem_filter.mp hk).2
    have hmem_u : ∀ k ∈ insensList, f (unitVec 9 k) = false := by
      intro k hk
      have h := (List.mem_filter.mp hk).2
      cases hv : f (unitVec 9 k) with
      | false => rfl
      | true => simp [hv] at h
    have hflip_zero : ∀ k : Fin 9, flipBit (fun _ : Fin 9 => false) k = unitVec 9 k := by
      intro k; funext j; simp only [flipBit, unitVec]
      by_cases hj : j = k <;> simp [hj]
    by_cases hs7 : 7 ≤ sensList.length
    · exfalso
      let idx : Fin 7 -> Fin 9 := fun j => sensList[j.val]'(by omega)
      have hinj : Function.Injective idx := fun i j hij =>
        Fin.ext (nodup_getElem_inj sensList hnodup_s (by omega) (by omega) hij)
      have hsens : SensitiveCoords f (fun _ => false) idx := by
        intro j
        rw [hflip_zero, hf0]
        have hm := hmem_s (idx j) (List.getElem_mem (by omega))
        rw [hm]; decide
      exact deg3_no_sensitivity_7 (fun _ => false) idx hf hinj hsens
    · by_cases hs6 : sensList.length = 6
      · let idx : Fin 6 -> Fin 9 := fun j => sensList[j.val]'(by omega)
        have hinj : Function.Injective idx := fun i j hij =>
          Fin.ext (nodup_getElem_inj sensList hnodup_s (by omega) (by omega) hij)
        have hsens : SensitiveCoords f (fun _ => false) idx := by
          intro j
          rw [hflip_zero, hf0]
          have hm := hmem_s (idx j) (List.getElem_mem (by omega))
          rw [hm]; decide
        exact deg3_sensitivity6_cert_le_6 (fun _ => false) idx hf hinj hsens (fun _ => false)
      · exfalso
        by_cases hu6 : 6 ≤ insensList.length
        · -- |U| >= 6 -> restrict to 6 insensitive coordinates and apply deg3_u6_k3_impossible!
          let u : Fin 6 -> Fin 9 := fun j => insensList[j.val]'(by omega)
          have hu_inj : Function.Injective u := fun i j hij =>
            Fin.ext (nodup_getElem_inj insensList hnodup_u (by omega) (by omega) hij)
          have hu_false : ∀ j : Fin 6, f (unitVec 9 (u j)) = false := fun j =>
            hmem_u (u j) (List.getElem_mem (by omega))
          let phi : Fin 9 -> SubstVal 6 := fun k =>
            match (List.finRange 6).find? (fun i => decide (u i = k)) with
            | some i => SubstVal.var i
            | none => SubstVal.constFalse
          let g : (Fin 6 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
          have hg_deg : BoolHasDegLe 3 g := hasDegLe_subst phi hf
          have hphi_0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
            funext k; dsimp only [phi]; cases (List.finRange 6).find? (fun i => decide (u i = k)) <;> rfl
          have hg0 : g (fun _ => false) = false := by dsimp only [g]; rw [hphi_0]; exact hf0
          have hphi_unit : ∀ j : Fin 6, (fun k => evalSubstVal (phi k) (unitVec 6 j)) = unitVec 9 (u j) := by
            intro j; funext k; dsimp only [phi]
            cases hfu : (List.finRange 6).find? (fun i => decide (u i = k)) with
            | some i0 =>
              have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
              simp only [evalSubstVal, unitVec]
              by_cases hval : i0 = j
              · rw [hval] at hi0 ⊢; simp [hi0]
              · have hne : k ≠ u j := fun h => hval (hu_inj (hi0.trans h))
                simp [hval, hne]
            | none =>
              have hne : k ≠ u j := fun h => by
                have := List.find?_eq_none.mp hfu j (List.mem_finRange j); simp [h] at this
              simp [evalSubstVal, unitVec, hne]
          have hg1 : ∀ j : Fin 6, g (unitVec 6 j) = false := fun j => by
            dsimp only [g]; rw [hphi_unit]; exact hu_false j
          have hphi_pair : ∀ a b : Fin 6,
              (fun k => evalSubstVal (phi k) (pairVec 6 a b)) = pairVec 9 (u a) (u b) := by
            intro a b; funext k; dsimp only [phi]
            cases hfu : (List.finRange 6).find? (fun i => decide (u i = k)) with
            | some i0 =>
              have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
              simp only [evalSubstVal, pairVec]
              by_cases h1 : i0 = a
              · rw [h1] at hi0 ⊢; simp [hi0]
              · by_cases h2 : i0 = b
                · rw [h2] at hi0 ⊢; simp [hi0]
                · have hne1 : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                  have hne2 : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                  simp [h1, h2, hne1, hne2]
            | none =>
              have hne1 : k ≠ u a := fun h => by
                have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
              have hne2 : k ≠ u b := fun h => by
                have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
              simp [evalSubstVal, pairVec, hne1, hne2]
          have hphi_triple : ∀ a b c : Fin 6,
              (fun k => evalSubstVal (phi k) (tripleVec 6 a b c)) = tripleVec 9 (u a) (u b) (u c) := by
            intro a b c; funext k; dsimp only [phi]
            cases hfu : (List.finRange 6).find? (fun i => decide (u i = k)) with
            | some i0 =>
              have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
              simp only [evalSubstVal, tripleVec]
              by_cases h1 : i0 = a
              · rw [h1] at hi0 ⊢; simp [hi0]
              · by_cases h2 : i0 = b
                · rw [h2] at hi0 ⊢; simp [hi0]
                · by_cases h3 : i0 = c
                  · rw [h3] at hi0 ⊢; simp [hi0]
                  · have hne1 : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                    have hne2 : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                    have hne3 : k ≠ u c := fun h => h3 (hu_inj (hi0.trans h))
                    simp [h1, h2, h3, hne1, hne2, hne3]
            | none =>
              have hne1 : k ≠ u a := fun h => by
                have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
              have hne2 : k ≠ u b := fun h => by
                have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
              have hne3 : k ≠ u c := fun h => by
                have := List.find?_eq_none.mp hfu c (List.mem_finRange c); simp [h] at this
              simp [evalSubstVal, tripleVec, hne1, hne2, hne3]
          have hg_no : ∀ a b c : Fin 6, a ≠ b -> a ≠ c -> b ≠ c ->
              g (pairVec 6 a b) = true ∨ g (pairVec 6 a c) = true ∨
              g (pairVec 6 b c) = true ∨ g (tripleVec 6 a b c) = true := by
            intro a b c hab hac hbc
            dsimp only [g]; rw [hphi_pair, hphi_pair, hphi_pair, hphi_triple]
            exact hno_zero_triple (u a) (u b) (u c)
              (fun h => hab (hu_inj h)) (fun h => hac (hu_inj h)) (fun h => hbc (hu_inj h))
              (hu_false a) (hu_false b) (hu_false c)
          exact deg3_u6_k3_impossible hg_deg hg0 hg1 hg_no
        · by_cases hs5 : sensList.length = 5
          · -- |S| = 5, |U| = 4 -> permute S to 0..4 and U to 5..8, apply deg3_n9_case_S5_U4_canonical
            have hu4 : insensList.length = 4 := by omega
            let s : Fin 5 -> Fin 9 := fun j => sensList[j.val]'(by omega)
            let u : Fin 4 -> Fin 9 := fun j => insensList[j.val]'(by omega)
            have hs_inj : Function.Injective s := fun i j hij =>
              Fin.ext (nodup_getElem_inj sensList hnodup_s (by omega) (by omega) hij)
            have hu_inj : Function.Injective u := fun i j hij =>
              Fin.ext (nodup_getElem_inj insensList hnodup_u (by omega) (by omega) hij)
            have hs_true : ∀ j : Fin 5, f (unitVec 9 (s j)) = true := fun j =>
              hmem_s (s j) (List.getElem_mem (by omega))
            have hu_false : ∀ j : Fin 4, f (unitVec 9 (u j)) = false := fun j =>
              hmem_u (u j) (List.getElem_mem (by omega))
            have hdisj_su : ∀ (i : Fin 5) (j : Fin 4), s i ≠ u j := fun i j h => by
              have h1 := hs_true i; rw [h, hu_false j] at h1; exact Bool.noConfusion h1
            let phi : Fin 9 -> SubstVal 9 := fun k =>
              match (List.finRange 5).find? (fun i => decide (s i = k)) with
              | some i => SubstVal.var ⟨i.val, by omega⟩
              | none =>
                match (List.finRange 4).find? (fun j => decide (u j = k)) with
                | some j => SubstVal.var ⟨5 + j.val, by omega⟩
                | none => SubstVal.constFalse
            let F : (Fin 9 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
            have hF_deg : BoolHasDegLe 3 F := hasDegLe_subst phi hf
            have hF0 : F (fun _ => false) = false := by
              have h0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
                funext k; dsimp only [phi]
                cases (List.finRange 5).find? (fun i => decide (s i = k)) with
                | some _ => rfl
                | none => cases (List.finRange 4).find? (fun j => decide (u j = k)) <;> rfl
              dsimp only [F]; rw [h0]; exact hf0
            have hF_S : ∀ j : Fin 5, F (unitVec 9 ⟨j.val, by omega⟩) = true := by
              intro j
              have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨j.val, by omega⟩)) = unitVec 9 (s j) := by
                funext k; simp only [phi]
                cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
                | some i0 =>
                  have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                  simp only [evalSubstVal, unitVec]
                  by_cases hval : i0 = j
                  · rw [hval] at hi0 ⊢; simp [hi0]
                  · have hne1 : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h =>
                      hval (Fin.ext (congrArg (fun z : Fin 9 => z.val) h))
                    have hne2 : k ≠ s j := fun h => hval (hs_inj (hi0.trans h))
                    simp [hne1, hne2]
                | none =>
                  have hnk : k ≠ s j := fun h => by
                    have := List.find?_eq_none.mp hfs j (List.mem_finRange j); simp [h] at this
                  cases hfu : (List.finRange 4).find? (fun i => decide (u i = k)) with
                  | some i0 =>
                    have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
                      have hv : 5 + i0.val = j.val := congrArg (fun z : Fin 9 => z.val) h; omega
                    simp [evalSubstVal, unitVec, hne1, hnk]
                  | none => simp [evalSubstVal, unitVec, hnk]
              dsimp only [F]; rw [heq]; exact hs_true j
            have hF_U : ∀ j : Fin 4, F (unitVec 9 ⟨5 + j.val, by omega⟩) = false := by
              intro j
              have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨5 + j.val, by omega⟩)) = unitVec 9 (u j) := by
                funext k; simp only [phi]
                cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
                | some i0 =>
                  have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                  have hne1 : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + j.val, by omega⟩ := fun h => by
                    have hv : i0.val = 5 + j.val := congrArg (fun z : Fin 9 => z.val) h; omega
                  have hne2 : k ≠ u j := fun h => hdisj_su i0 j (hi0.trans h)
                  simp [evalSubstVal, unitVec, hne1, hne2]
                | none =>
                  cases hfu : (List.finRange 4).find? (fun i => decide (u i = k)) with
                  | some i0 =>
                    have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                    simp only [evalSubstVal, unitVec]
                    by_cases hval : i0 = j
                    · rw [hval] at hi0 ⊢; simp [hi0]
                    · have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + j.val, by omega⟩ := fun h => by
                        have hv : 5 + i0.val = 5 + j.val := congrArg (fun z : Fin 9 => z.val) h
                        exact hval (Fin.ext (by omega))
                      have hne2 : k ≠ u j := fun h => hval (hu_inj (hi0.trans h))
                      simp [hne1, hne2]
                  | none =>
                    have hne2 : k ≠ u j := fun h => by
                      have := List.find?_eq_none.mp hfu j (List.mem_finRange j); simp [h] at this
                    simp [evalSubstVal, unitVec, hne2]
              dsimp only [F]; rw [heq]; exact hu_false j
            have hF_pairU : ∀ a b : Fin 4,
                F (pairVec 9 ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩) = f (pairVec 9 (u a) (u b)) := by
              intro a b; dsimp only [F]; congr 1; funext k; simp only [phi]
              cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
              | some i0 =>
                have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                have hne_a : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + a.val, by omega⟩ := fun h => by
                  have hv : i0.val = 5 + a.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_b : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + b.val, by omega⟩ := fun h => by
                  have hv : i0.val = 5 + b.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hka : k ≠ u a := fun h => hdisj_su i0 a (hi0.trans h)
                have hkb : k ≠ u b := fun h => hdisj_su i0 b (hi0.trans h)
                simp [evalSubstVal, pairVec, hne_a, hne_b, hka, hkb]
              | none =>
                cases hfu : (List.finRange 4).find? (fun i => decide (u i = k)) with
                | some i0 =>
                  have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                  simp only [evalSubstVal, pairVec]
                  by_cases h1 : i0 = a
                  · rw [h1] at hi0 ⊢; simp [hi0]
                  · by_cases h2 : i0 = b
                    · rw [h2] at hi0 ⊢; simp [hi0]
                    · have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + a.val, by omega⟩ := fun h => by
                        have hv : 5 + i0.val = 5 + a.val := congrArg (fun z : Fin 9 => z.val) h
                        exact h1 (Fin.ext (by omega))
                      have hne2 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + b.val, by omega⟩ := fun h => by
                        have hv : 5 + i0.val = 5 + b.val := congrArg (fun z : Fin 9 => z.val) h
                        exact h2 (Fin.ext (by omega))
                      have hka : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                      have hkb : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                      simp [hne1, hne2, hka, hkb]
                | none =>
                  have hka : k ≠ u a := fun h => by
                    have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
                  have hkb : k ≠ u b := fun h => by
                    have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
                  simp [evalSubstVal, pairVec, hka, hkb]
            have hF_tripleU : ∀ a b c : Fin 4,
                F (tripleVec 9 ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩ ⟨5 + c.val, by omega⟩) =
                f (tripleVec 9 (u a) (u b) (u c)) := by
              intro a b c; dsimp only [F]; congr 1; funext k; simp only [phi]
              cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
              | some i0 =>
                have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                have hne_a : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + a.val, by omega⟩ := fun h => by
                  have hv : i0.val = 5 + a.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_b : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + b.val, by omega⟩ := fun h => by
                  have hv : i0.val = 5 + b.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_c : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + c.val, by omega⟩ := fun h => by
                  have hv : i0.val = 5 + c.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hka : k ≠ u a := fun h => hdisj_su i0 a (hi0.trans h)
                have hkb : k ≠ u b := fun h => hdisj_su i0 b (hi0.trans h)
                have hkc : k ≠ u c := fun h => hdisj_su i0 c (hi0.trans h)
                simp [evalSubstVal, tripleVec, hne_a, hne_b, hne_c, hka, hkb, hkc]
              | none =>
                cases hfu : (List.finRange 4).find? (fun i => decide (u i = k)) with
                | some i0 =>
                  have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                  simp only [evalSubstVal, tripleVec]
                  by_cases h1 : i0 = a
                  · rw [h1] at hi0 ⊢; simp [hi0]
                  · by_cases h2 : i0 = b
                    · rw [h2] at hi0 ⊢; simp [hi0]
                    · by_cases h3 : i0 = c
                      · rw [h3] at hi0 ⊢; simp [hi0]
                      · have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + a.val, by omega⟩ := fun h => by
                          have hv : 5 + i0.val = 5 + a.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h1 (Fin.ext (by omega))
                        have hne2 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + b.val, by omega⟩ := fun h => by
                          have hv : 5 + i0.val = 5 + b.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h2 (Fin.ext (by omega))
                        have hne3 : (⟨5 + i0.val, by omega⟩ : Fin 9) ≠ ⟨5 + c.val, by omega⟩ := fun h => by
                          have hv : 5 + i0.val = 5 + c.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h3 (Fin.ext (by omega))
                        have hka : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                        have hkb : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                        have hkc : k ≠ u c := fun h => h3 (hu_inj (hi0.trans h))
                        simp [hne1, hne2, hne3, hka, hkb, hkc]
                | none =>
                  have hka : k ≠ u a := fun h => by
                    have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
                  have hkb : k ≠ u b := fun h => by
                    have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
                  have hkc : k ≠ u c := fun h => by
                    have := List.find?_eq_none.mp hfu c (List.mem_finRange c); simp [h] at this
                  simp [evalSubstVal, tripleVec, hka, hkb, hkc]
            have hF_no : ∀ a b c : Fin 9, a.val ≥ 5 -> b.val ≥ 5 -> c.val ≥ 5 ->
                a ≠ b -> a ≠ c -> b ≠ c ->
                F (pairVec 9 a b) = true ∨ F (pairVec 9 a c) = true ∨
                F (pairVec 9 b c) = true ∨ F (tripleVec 9 a b c) = true := by
              intro a b c ha hb hc hab hac hbc
              let a' : Fin 4 := ⟨a.val - 5, by omega⟩
              let b' : Fin 4 := ⟨b.val - 5, by omega⟩
              let c' : Fin 4 := ⟨c.val - 5, by omega⟩
              have ha_eq : a = ⟨5 + a'.val, by omega⟩ := Fin.ext (by dsimp [a']; omega)
              have hb_eq : b = ⟨5 + b'.val, by omega⟩ := Fin.ext (by dsimp [b']; omega)
              have hc_eq : c = ⟨5 + c'.val, by omega⟩ := Fin.ext (by dsimp [c']; omega)
              have hab' : a' ≠ b' := fun h => hab (by rw [ha_eq, hb_eq]; exact Fin.ext (by simp [h]))
              have hac' : a' ≠ c' := fun h => hac (by rw [ha_eq, hc_eq]; exact Fin.ext (by simp [h]))
              have hbc' : b' ≠ c' := fun h => hbc (by rw [hb_eq, hc_eq]; exact Fin.ext (by simp [h]))
              rw [ha_eq, hb_eq, hc_eq, hF_pairU, hF_pairU, hF_pairU, hF_tripleU]
              exact hno_zero_triple (u a') (u b') (u c')
                (fun h => hab' (hu_inj h)) (fun h => hac' (hu_inj h)) (fun h => hbc' (hu_inj h))
                (hu_false a') (hu_false b') (hu_false c')
            exact deg3_n9_case_S5_U4_canonical hF_deg hF0
              (hF_S 0) (hF_S 1) (hF_S 2) (hF_S 3) (hF_S 4)
              (hF_U 0) (hF_U 1) (hF_U 2) (hF_U 3) hF_no
          · -- Remaining case: |S| = 4, |U| = 5 -> permute S to 0..3 and U to 4..8, apply deg3_n9_case_S4_U5_canonical
            have hs4 : sensList.length = 4 := by omega
            have hu5 : insensList.length = 5 := by omega
            let s : Fin 4 -> Fin 9 := fun j => sensList[j.val]'(by omega)
            let u : Fin 5 -> Fin 9 := fun j => insensList[j.val]'(by omega)
            have hs_inj : Function.Injective s := fun i j hij =>
              Fin.ext (nodup_getElem_inj sensList hnodup_s (by omega) (by omega) hij)
            have hu_inj : Function.Injective u := fun i j hij =>
              Fin.ext (nodup_getElem_inj insensList hnodup_u (by omega) (by omega) hij)
            have hs_true : ∀ j : Fin 4, f (unitVec 9 (s j)) = true := fun j =>
              hmem_s (s j) (List.getElem_mem (by omega))
            have hu_false : ∀ j : Fin 5, f (unitVec 9 (u j)) = false := fun j =>
              hmem_u (u j) (List.getElem_mem (by omega))
            have hdisj_su : ∀ (i : Fin 4) (j : Fin 5), s i ≠ u j := fun i j h => by
              have h1 := hs_true i; rw [h, hu_false j] at h1; exact Bool.noConfusion h1
            let phi : Fin 9 -> SubstVal 9 := fun k =>
              match (List.finRange 4).find? (fun i => decide (s i = k)) with
              | some i => SubstVal.var ⟨i.val, by omega⟩
              | none =>
                match (List.finRange 5).find? (fun j => decide (u j = k)) with
                | some j => SubstVal.var ⟨4 + j.val, by omega⟩
                | none => SubstVal.constFalse
            let F : (Fin 9 -> Bool) -> Bool := fun y => f (fun k => evalSubstVal (phi k) y)
            have hF_deg : BoolHasDegLe 3 F := hasDegLe_subst phi hf
            have hF0 : F (fun _ => false) = false := by
              have h0 : (fun k => evalSubstVal (phi k) (fun _ => false)) = (fun _ => false) := by
                funext k; dsimp only [phi]
                cases (List.finRange 4).find? (fun i => decide (s i = k)) with
                | some _ => rfl
                | none => cases (List.finRange 5).find? (fun j => decide (u j = k)) <;> rfl
              dsimp only [F]; rw [h0]; exact hf0
            have hF_S : ∀ j : Fin 4, F (unitVec 9 ⟨j.val, by omega⟩) = true := by
              intro j
              have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨j.val, by omega⟩)) = unitVec 9 (s j) := by
                funext k; simp only [phi]
                cases hfs : (List.finRange 4).find? (fun i => decide (s i = k)) with
                | some i0 =>
                  have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                  simp only [evalSubstVal, unitVec]
                  by_cases hval : i0 = j
                  · rw [hval] at hi0 ⊢; simp [hi0]
                  · have hne1 : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h =>
                      hval (Fin.ext (congrArg (fun z : Fin 9 => z.val) h))
                    have hne2 : k ≠ s j := fun h => hval (hs_inj (hi0.trans h))
                    simp [hne1, hne2]
                | none =>
                  have hnk : k ≠ s j := fun h => by
                    have := List.find?_eq_none.mp hfs j (List.mem_finRange j); simp [h] at this
                  cases hfu : (List.finRange 5).find? (fun i => decide (u i = k)) with
                  | some i0 =>
                    have hne1 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h => by
                      have hv : 4 + i0.val = j.val := congrArg (fun z : Fin 9 => z.val) h; omega
                    simp [evalSubstVal, unitVec, hne1, hnk]
                  | none => simp [evalSubstVal, unitVec, hnk]
              dsimp only [F]; rw [heq]; exact hs_true j
            have hF_U : ∀ j : Fin 5, F (unitVec 9 ⟨4 + j.val, by omega⟩) = false := by
              intro j
              have heq : (fun k => evalSubstVal (phi k) (unitVec 9 ⟨4 + j.val, by omega⟩)) = unitVec 9 (u j) := by
                funext k; simp only [phi]
                cases hfs : (List.finRange 4).find? (fun i => decide (s i = k)) with
                | some i0 =>
                  have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                  have hne1 : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + j.val, by omega⟩ := fun h => by
                    have hv : i0.val = 4 + j.val := congrArg (fun z : Fin 9 => z.val) h; omega
                  have hne2 : k ≠ u j := fun h => hdisj_su i0 j (hi0.trans h)
                  simp [evalSubstVal, unitVec, hne1, hne2]
                | none =>
                  cases hfu : (List.finRange 5).find? (fun i => decide (u i = k)) with
                  | some i0 =>
                    have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                    simp only [evalSubstVal, unitVec]
                    by_cases hval : i0 = j
                    · rw [hval] at hi0 ⊢; simp [hi0]
                    · have hne1 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + j.val, by omega⟩ := fun h => by
                        have hv : 4 + i0.val = 4 + j.val := congrArg (fun z : Fin 9 => z.val) h
                        exact hval (Fin.ext (by omega))
                      have hne2 : k ≠ u j := fun h => hval (hu_inj (hi0.trans h))
                      simp [hne1, hne2]
                  | none =>
                    have hne2 : k ≠ u j := fun h => by
                      have := List.find?_eq_none.mp hfu j (List.mem_finRange j); simp [h] at this
                    simp [evalSubstVal, unitVec, hne2]
              dsimp only [F]; rw [heq]; exact hu_false j
            have hF_pairU : ∀ a b : Fin 5,
                F (pairVec 9 ⟨4 + a.val, by omega⟩ ⟨4 + b.val, by omega⟩) = f (pairVec 9 (u a) (u b)) := by
              intro a b; dsimp only [F]; congr 1; funext k; simp only [phi]
              cases hfs : (List.finRange 4).find? (fun i => decide (s i = k)) with
              | some i0 =>
                have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                have hne_a : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + a.val, by omega⟩ := fun h => by
                  have hv : i0.val = 4 + a.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_b : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + b.val, by omega⟩ := fun h => by
                  have hv : i0.val = 4 + b.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hka : k ≠ u a := fun h => hdisj_su i0 a (hi0.trans h)
                have hkb : k ≠ u b := fun h => hdisj_su i0 b (hi0.trans h)
                simp [evalSubstVal, pairVec, hne_a, hne_b, hka, hkb]
              | none =>
                cases hfu : (List.finRange 5).find? (fun i => decide (u i = k)) with
                | some i0 =>
                  have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                  simp only [evalSubstVal, pairVec]
                  by_cases h1 : i0 = a
                  · rw [h1] at hi0 ⊢; simp [hi0]
                  · by_cases h2 : i0 = b
                    · rw [h2] at hi0 ⊢; simp [hi0]
                    · have hne1 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + a.val, by omega⟩ := fun h => by
                        have hv : 4 + i0.val = 4 + a.val := congrArg (fun z : Fin 9 => z.val) h
                        exact h1 (Fin.ext (by omega))
                      have hne2 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + b.val, by omega⟩ := fun h => by
                        have hv : 4 + i0.val = 4 + b.val := congrArg (fun z : Fin 9 => z.val) h
                        exact h2 (Fin.ext (by omega))
                      have hka : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                      have hkb : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                      simp [hne1, hne2, hka, hkb]
                | none =>
                  have hka : k ≠ u a := fun h => by
                    have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
                  have hkb : k ≠ u b := fun h => by
                    have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
                  simp [evalSubstVal, pairVec, hka, hkb]
            have hF_tripleU : ∀ a b c : Fin 5,
                F (tripleVec 9 ⟨4 + a.val, by omega⟩ ⟨4 + b.val, by omega⟩ ⟨4 + c.val, by omega⟩) =
                f (tripleVec 9 (u a) (u b) (u c)) := by
              intro a b c; dsimp only [F]; congr 1; funext k; simp only [phi]
              cases hfs : (List.finRange 4).find? (fun i => decide (s i = k)) with
              | some i0 =>
                have hi0 : s i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
                have hne_a : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + a.val, by omega⟩ := fun h => by
                  have hv : i0.val = 4 + a.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_b : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + b.val, by omega⟩ := fun h => by
                  have hv : i0.val = 4 + b.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hne_c : (⟨i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + c.val, by omega⟩ := fun h => by
                  have hv : i0.val = 4 + c.val := congrArg (fun z : Fin 9 => z.val) h; omega
                have hka : k ≠ u a := fun h => hdisj_su i0 a (hi0.trans h)
                have hkb : k ≠ u b := fun h => hdisj_su i0 b (hi0.trans h)
                have hkc : k ≠ u c := fun h => hdisj_su i0 c (hi0.trans h)
                simp [evalSubstVal, tripleVec, hne_a, hne_b, hne_c, hka, hkb, hkc]
              | none =>
                cases hfu : (List.finRange 5).find? (fun i => decide (u i = k)) with
                | some i0 =>
                  have hi0 : u i0 = k := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                  simp only [evalSubstVal, tripleVec]
                  by_cases h1 : i0 = a
                  · rw [h1] at hi0 ⊢; simp [hi0]
                  · by_cases h2 : i0 = b
                    · rw [h2] at hi0 ⊢; simp [hi0]
                    · by_cases h3 : i0 = c
                      · rw [h3] at hi0 ⊢; simp [hi0]
                      · have hne1 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + a.val, by omega⟩ := fun h => by
                          have hv : 4 + i0.val = 4 + a.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h1 (Fin.ext (by omega))
                        have hne2 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + b.val, by omega⟩ := fun h => by
                          have hv : 4 + i0.val = 4 + b.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h2 (Fin.ext (by omega))
                        have hne3 : (⟨4 + i0.val, by omega⟩ : Fin 9) ≠ ⟨4 + c.val, by omega⟩ := fun h => by
                          have hv : 4 + i0.val = 4 + c.val := congrArg (fun z : Fin 9 => z.val) h
                          exact h3 (Fin.ext (by omega))
                        have hka : k ≠ u a := fun h => h1 (hu_inj (hi0.trans h))
                        have hkb : k ≠ u b := fun h => h2 (hu_inj (hi0.trans h))
                        have hkc : k ≠ u c := fun h => h3 (hu_inj (hi0.trans h))
                        simp [hne1, hne2, hne3, hka, hkb, hkc]
                | none =>
                  have hka : k ≠ u a := fun h => by
                    have := List.find?_eq_none.mp hfu a (List.mem_finRange a); simp [h] at this
                  have hkb : k ≠ u b := fun h => by
                    have := List.find?_eq_none.mp hfu b (List.mem_finRange b); simp [h] at this
                  have hkc : k ≠ u c := fun h => by
                    have := List.find?_eq_none.mp hfu c (List.mem_finRange c); simp [h] at this
                  simp [evalSubstVal, tripleVec, hka, hkb, hkc]
            have hF_no : ∀ a b c : Fin 9, a.val ≥ 4 -> b.val ≥ 4 -> c.val ≥ 4 ->
                a ≠ b -> a ≠ c -> b ≠ c ->
                F (pairVec 9 a b) = true ∨ F (pairVec 9 a c) = true ∨
                F (pairVec 9 b c) = true ∨ F (tripleVec 9 a b c) = true := by
              intro a b c ha hb hc hab hac hbc
              let a' : Fin 5 := ⟨a.val - 4, by omega⟩
              let b' : Fin 5 := ⟨b.val - 4, by omega⟩
              let c' : Fin 5 := ⟨c.val - 4, by omega⟩
              have ha_eq : a = ⟨4 + a'.val, by omega⟩ := Fin.ext (by dsimp [a']; omega)
              have hb_eq : b = ⟨4 + b'.val, by omega⟩ := Fin.ext (by dsimp [b']; omega)
              have hc_eq : c = ⟨4 + c'.val, by omega⟩ := Fin.ext (by dsimp [c']; omega)
              have hab' : a' ≠ b' := fun h => hab (by rw [ha_eq, hb_eq]; exact Fin.ext (by simp [h]))
              have hac' : a' ≠ c' := fun h => hac (by rw [ha_eq, hc_eq]; exact Fin.ext (by simp [h]))
              have hbc' : b' ≠ c' := fun h => hbc (by rw [hb_eq, hc_eq]; exact Fin.ext (by simp [h]))
              rw [ha_eq, hb_eq, hc_eq, hF_pairU, hF_pairU, hF_pairU, hF_tripleU]
              exact hno_zero_triple (u a') (u b') (u c')
                (fun h => hab' (hu_inj h)) (fun h => hac' (hu_inj h)) (fun h => hbc' (hu_inj h))
                (hu_false a') (hu_false b') (hu_false c')
            exact deg3_n9_case_S4_U5_canonical hF_deg hF0
              (hF_S 0) (hF_S 1) (hF_S 2) (hF_S 3)
              (hF_U 0) (hF_U 1) (hF_U 2) (hF_U 3) (hF_U 4) hF_no

/-- Main Theorem (Exact `n = 9` Certificate Bound — Zero Search!):
    For EVERY Boolean function `f : (Fin 9 -> Bool) -> Bool` of real multilinear degree `<= 3`
    and EVERY input `x0 : Fin 9 -> Bool`, there exists a certificate `S : List (Fin 9)` of
    length `<= 6` certifying `f` at `x0` (hence `C(f) <= 6` on `n = 9`). -/
theorem deg3_cert_le_6_n9 (f : (Fin 9 -> Bool) -> Bool)
    (hf : BoolHasDegLe 3 f) (x0 : Fin 9 -> Bool) :
    ∃ S : List (Fin 9), S.length <= 6 ∧ IsCertificate f x0 S := by
  let f' : (Fin 9 -> Bool) -> Bool := fun z => xor (f (fun k => xor (x0 k) (z k))) (f x0)
  have hf'_deg : BoolHasDegLe 3 f' := boolHasDegLe_recenter x0 hf
  have hf'_0 : f' (fun _ => false) = false := by
    simp [f']
  rcases deg3_cert_le_6_n9_zero f' hf'_deg hf'_0 with ⟨S, hlen, hcert⟩
  refine ⟨S, hlen, ?_⟩
  intro y hy
  let z : Fin 9 -> Bool := fun k => xor (x0 k) (y k)
  have hz : ∀ i ∈ S, z i = false := by
    intro i hi
    dsimp only [z]
    rw [hy i hi]
    cases x0 i <;> rfl
  have hfz : f' z = f' (fun _ => false) := hcert z hz
  have hinv : (fun k => xor (x0 k) (z k)) = y := by
    funext k; dsimp only [z]; cases x0 k <;> cases y k <;> rfl
  simp only [f', hinv, hf'_0] at hfz
  cases hfy : f y <;> cases hfx : f x0 <;> simp_all

/-! ### Section 6: Decision Tree / Certificate Bridge & Tight `s <= 5` Witness (`C = 6`, `D >= 6`) -/

/-- Any decision tree `t` computing `f` produces a certificate `t.pathVars x` at `x`
    of length `<= t.depth`. Hence `D(f) >= C(f)`. -/
theorem DTree.pathVars_isCertificate {N : Nat} (t : DTree N) (x : Fin N -> Bool) :
    IsCertificate (DTree.eval t) x (DTree.pathVars t x) := by
  induction t with
  | leaf b =>
    intro y _; rfl
  | branch v t0 t1 ih0 ih1 =>
    intro y hy
    have hv_mem : v ∈ DTree.pathVars (DTree.branch v t0 t1) x := by
      simp [DTree.pathVars]
    have hyv : y v = x v := hy v hv_mem
    simp only [DTree.eval, hyv]
    cases hx : x v with
    | false =>
      apply ih0
      intro i hi
      apply hy
      simp [DTree.pathVars, hx, hi]
    | true =>
      apply ih1
      intro i hi
      apply hy
      simp [DTree.pathVars, hx, hi]

/-- Explicit 31-monomial degree-3 multilinear polynomial on `Fin 7` achieving
    `s(f) <= 5` everywhere, `C(f, 0^7) = 6`, and `D(f) >= 6`. -/
def witnessPoly7 : List (Monomial 7) :=
  [ (1, [0]), (1, [1]), (-1, [0, 1]), (1, [2]), (-1, [0, 2]), (-1, [1, 2]),
    (1, [3]), (-1, [0, 3]), (-1, [1, 3]), (-1, [2, 3]), (1, [0, 2, 3]), (1, [1, 2, 3]),
    (1, [4]), (-1, [0, 4]), (-1, [1, 4]), (1, [0, 1, 4]), (-1, [2, 4]), (1, [0, 2, 4]),
    (-1, [3, 4]), (1, [1, 3, 4]), (-1, [2, 5]), (1, [1, 2, 5]), (1, [2, 4, 5]),
    (-1, [0, 6]), (1, [0, 1, 6]), (-1, [3, 6]), (1, [0, 3, 6]), (1, [3, 4, 6]),
    (1, [5, 6]), (-1, [1, 5, 6]), (-1, [4, 5, 6]) ]

def fWitness7 (x : Fin 7 -> Bool) : Bool :=
  decide (evalPoly witnessPoly7 x = 1)

def vec7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 7 -> Bool :=
  fun i => match i with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
    | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6

theorem eq_vec7 (x : Fin 7 -> Bool) :
    x = vec7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl

theorem fWitness7_deg_le_3 : BoolHasDegLe 3 fWitness7 := by
  refine ⟨witnessPoly7, ?_, ?_⟩
  · intro m hm
    simp only [witnessPoly7, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x
    rw [eq_vec7 x]
    have hcheck : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
        evalPoly witnessPoly7 (vec7 b0 b1 b2 b3 b4 b5 b6) =
        boolToInt (fWitness7 (vec7 b0 b1 b2 b3 b4 b5 b6)) := by
      decide
    exact hcheck (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

theorem fWitness7_sens_le_5 (x : Fin 7 -> Bool) :
    ((List.finRange 7).filter (fun i => decide (fWitness7 (flipBit x i) ≠ fWitness7 x))).length <= 5 := by
  rw [eq_vec7 x]
  have hcheck : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      ((List.finRange 7).filter (fun i =>
        decide (fWitness7 (flipBit (vec7 b0 b1 b2 b3 b4 b5 b6) i) ≠
                fWitness7 (vec7 b0 b1 b2 b3 b4 b5 b6)))).length <= 5 := by
    decide
  exact hcheck (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

/-- Lift of `fWitness7` to `Fin 9` (coordinates `7, 8` are irrelevant). -/
def fWitness9 (x : Fin 9 -> Bool) : Bool :=
  fWitness7 (fun i => x ⟨i.val, by omega⟩)

theorem fWitness9_deg_le_3 : BoolHasDegLe 3 fWitness9 := by
  let phi : Fin 7 -> SubstVal 9 := fun i => SubstVal.var ⟨i.val, by omega⟩
  have hsub := hasDegLe_subst phi fWitness7_deg_le_3
  exact hasDegLe_congr hsub (fun x => rfl)

theorem fWitness9_sens_le_5 (x : Fin 9 -> Bool) :
    ((List.finRange 9).filter (fun i => decide (fWitness9 (flipBit x i) ≠ fWitness9 x))).length <= 5 := by
  let x7 : Fin 7 -> Bool := fun i => x ⟨i.val, by omega⟩
  have h7 := fWitness7_sens_le_5 x7
  have hmap : ((List.finRange 9).filter (fun i => decide (fWitness9 (flipBit x i) ≠ fWitness9 x))) =
      ((List.finRange 7).filter (fun i => decide (fWitness7 (flipBit x7 i) ≠ fWitness7 x7))).map
        (fun i => (⟨i.val, by omega⟩ : Fin 9)) := by
    have h78 : ∀ k : Fin 9, k.val ≥ 7 -> fWitness9 (flipBit x k) = fWitness9 x := by
      intro k hk
      dsimp only [fWitness9]
      congr 1; funext i
      have hne : (⟨i.val, by omega⟩ : Fin 9) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [flipBit, hne]
    have hlt : ∀ i : Fin 7, fWitness9 (flipBit x ⟨i.val, by omega⟩) = fWitness7 (flipBit x7 i) := by
      intro i; dsimp only [fWitness9]; congr 1; funext j
      simp only [flipBit, x7]
      by_cases h : j = i
      · subst h; simp
      · have hne : (⟨j.val, by omega⟩ : Fin 9) ≠ ⟨i.val, by omega⟩ := fun heq =>
          h (Fin.ext (congrArg (Fin.val : Fin 9 -> Nat) heq))
        simp [h, hne]
    have hfilter_map : ∀ (L : List (Fin 7)) (p : Fin 7 -> Bool) (q : Fin 9 -> Bool),
        (∀ i : Fin 7, q ⟨i.val, by omega⟩ = p i) ->
        (L.map (fun i => (⟨i.val, by omega⟩ : Fin 9))).filter q =
          (L.filter p).map (fun i => (⟨i.val, by omega⟩ : Fin 9)) := by
      intro L p q hpq
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, hpq a]
        cases p a <;> simp [ih]
    have hfr9 : List.finRange 9 =
        (List.finRange 7).map (fun i => (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 9)) ++ [7, 8] := by decide
    rw [hfr9, List.filter_append, hfilter_map]
    · have h78_nil : ([7, 8] : List (Fin 9)).filter
          (fun i => decide (fWitness9 (flipBit x i) ≠ fWitness9 x)) = [] := by
        simp [List.filter, h78 7 (by decide), h78 8 (by decide)]
      rw [h78_nil, List.append_nil]
    · intro i
      rw [hlt i]
      rfl
  rw [hmap, List.length_map]
  exact h7

/-- Helper: if `S` contains `a0, a1, a2, a3, a4, a5` pairwise distinct, then `S.length >= 6`. -/
theorem length_ge_6_of_six_mem {α : Type} [DecidableEq α] {S : List α}
    {a0 a1 a2 a3 a4 a5 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5)
    (m0 : a0 ∈ S) (m1 : a1 ∈ S) (m2 : a2 ∈ S) (m3 : a3 ∈ S) (m4 : a4 ∈ S) (m5 : a5 ∈ S) :
    6 ≤ S.length := by
  have hsub : ∀ {L1 L2 : List α}, L1.Nodup -> (∀ x ∈ L1, x ∈ L2) -> L1.length ≤ L2.length := by
    intro L1
    induction L1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro L2 hnd hsub_x
      have hmem : x ∈ L2 := hsub_x x (List.mem_cons_self ..)
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hsub_erase : ∀ y ∈ xs, y ∈ L2.erase x := by
        intro y hy
        have hyx : y ≠ x := fun h => hx_not (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr (hsub_x y (List.mem_cons_of_mem x hy))
      have hle := ih hnd_xs hsub_erase
      have hlen_erase : (L2.erase x).length + 1 = L2.length := by
        rw [List.length_erase_of_mem hmem]
        have hpos : 0 < L2.length := List.length_pos_of_mem hmem
        omega
      simp only [List.length_cons]
      omega
  have hnd6 : ([a0, a1, a2, a3, a4, a5] : List α).Nodup := by
    simp [List.nodup_cons, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hmem6 : ∀ x ∈ ([a0, a1, a2, a3, a4, a5] : List α), x ∈ S := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact hsub hnd6 hmem6

/-- Tight lower bound on `Fin 9` under `s(f) <= 5`:
    `fWitness9` has `deg <= 3`, `s(fWitness9, x) <= 5` for every `x`,
    every certificate at `0^9` has length `>= 6` (hence `C(fWitness9) = 6`),
    and every decision tree computing `fWitness9` has depth `>= 6` (hence `D(fWitness9) >= 6`). -/
theorem deg3_witness_s5_c6_d6_n9 :
    BoolHasDegLe 3 fWitness9 ∧
    (∀ x : Fin 9 -> Bool,
      ((List.finRange 9).filter (fun i => decide (fWitness9 (flipBit x i) ≠ fWitness9 x))).length <= 5) ∧
    (∀ S : List (Fin 9), IsCertificate fWitness9 (fun _ => false) S -> 6 <= S.length) ∧
    (∀ t : DTree 9, (∀ x, DTree.eval t x = fWitness9 x) -> 6 <= t.depth) := by
  have hcert6 : ∀ S : List (Fin 9), IsCertificate fWitness9 (fun _ => false) S -> 6 <= S.length := by
    intro S hcert
    have hf0 : fWitness9 (fun _ => false) = false := by decide
    have hmem_unit : ∀ i : Fin 9, fWitness9 (unitVec 9 i) = true -> i ∈ S := by
      intro i hi
      by_cases hm : i ∈ S
      · exact hm
      · exfalso
        have hagree : ∀ j ∈ S, unitVec 9 i j = false := by
          intro j hj
          have hji : j ≠ i := fun h => hm (h ▸ hj)
          simp [unitVec, hji]
        have heq := hcert (unitVec 9 i) hagree
        rw [hi, hf0] at heq
        exact Bool.noConfusion heq
    have m0 : (0 : Fin 9) ∈ S := hmem_unit 0 (by decide)
    have m1 : (1 : Fin 9) ∈ S := hmem_unit 1 (by decide)
    have m2 : (2 : Fin 9) ∈ S := hmem_unit 2 (by decide)
    have m3 : (3 : Fin 9) ∈ S := hmem_unit 3 (by decide)
    have m4 : (4 : Fin 9) ∈ S := hmem_unit 4 (by decide)
    have m56 : (5 : Fin 9) ∈ S ∨ (6 : Fin 9) ∈ S := by
      by_cases h5 : (5 : Fin 9) ∈ S
      · exact Or.inl h5
      · by_cases h6 : (6 : Fin 9) ∈ S
        · exact Or.inr h6
        · exfalso
          have hagree : ∀ j ∈ S, pairVec 9 5 6 j = false := by
            intro j hj
            have hj5 : j ≠ 5 := fun h => h5 (h ▸ hj)
            have hj6 : j ≠ 6 := fun h => h6 (h ▸ hj)
            simp [pairVec, hj5, hj6]
          have heq := hcert (pairVec 9 5 6) hagree
          have h56 : fWitness9 (pairVec 9 5 6) = true := by decide
          rw [h56, hf0] at heq
          exact Bool.noConfusion heq
    rcases m56 with m5 | m6
    · exact length_ge_6_of_six_mem (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) m0 m1 m2 m3 m4 m5
    · exact length_ge_6_of_six_mem (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) m0 m1 m2 m3 m4 m6
  refine ⟨fWitness9_deg_le_3, fWitness9_sens_le_5, hcert6, ?_⟩
  intro t ht
  have hcert_t : IsCertificate fWitness9 (fun _ => false) (t.pathVars (fun _ => false)) := by
    intro y hy
    rw [← ht y, ← ht (fun _ => false)]
    exact DTree.pathVars_isCertificate t (fun _ => false) y hy
  have h1 := hcert6 _ hcert_t
  have h2 := DTree.pathVars_length_le_depth t (fun _ => false)
  omega
