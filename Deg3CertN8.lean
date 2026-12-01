/-
  Exact n = 8 Certificate Complexity Bound C(f) <= 6 for Real Degree <= 3 Boolean Functions (Pure Lean 4, zero Mathlib):
  Exact n = 8 Certificate Complexity Bound (Zero Search):
  For EVERY Boolean function f : (Fin 8 -> Bool) -> Bool of real multilinear
  degree <= 3 and EVERY input x0 : Fin 8 -> Bool, there exists a certificate
  S : List (Fin 8) of length <= 6 certifying f at x0 (hence C(f) <= 6).

  Proof combines Theorem B (Sensitivity-6 Isolation) with exact pure-integer
  4-variable cubic alternating level-sum identities (S0 - S1 + S2 - S3 + S4 = 0)
  on |U| >= 4 and on the 3 pair-collapses of |S| = 5, |U| = 3.

  Zero sorry, zero admit, zero custom axioms, zero native_decide.
-/

/-! ## Section 1: Boolean Helpers & Exact Multilinear Polynomial Degree -/

/-- Standard embedding of `Bool` into `Int` (`false ↦ 0`, `true ↦ 1`). -/
def boolToInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Flip bit `j` of input `x : Fin N -> Bool`. -/
def flipBit {N : Nat} (x : Fin N -> Bool) (j : Fin N) : Fin N -> Bool :=
  fun k => if k = j then !(x k) else x k

/-- Unit vector `e_j` in `{0,1}^N`. -/
def unitVec (N : Nat) (j : Fin N) : Fin N -> Bool :=
  fun k => decide (k = j)

/-- Pair vector `e_i ∨ e_j` in `{0,1}^N`. -/
def pairVec (N : Nat) (i j : Fin N) : Fin N -> Bool :=
  fun k => decide (k = i) || decide (k = j)

/-- Append a final bit `b` to `x : Fin n -> Bool` to form `Fin (n + 1) -> Bool`. -/
def snocVec {n : Nat} (x : Fin n -> Bool) (b : Bool) : Fin (n + 1) -> Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

/-- Drop the last coordinate of `x : Fin (n + 1) -> Bool`. -/
def initVec {n : Nat} (x : Fin (n + 1) -> Bool) : Fin n -> Bool :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem snocVec_initVec {n : Nat} (x : Fin (n + 1) -> Bool) :
    snocVec (initVec x) (x ⟨n, Nat.lt_succ_self n⟩) = x := by
  funext i
  simp only [snocVec, initVec]
  split
  · rfl
  · rename_i h
    have hilt := i.isLt
    have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
    rw [heq]

theorem snocVec_last {n : Nat} (x : Fin n -> Bool) (b : Bool) :
    snocVec x b ⟨n, Nat.lt_succ_self n⟩ = b := by
  simp [snocVec]

theorem snocVec_cast {n : Nat} (x : Fin n -> Bool) (b : Bool) (i : Fin n) :
    snocVec x b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = x i := by
  simp [snocVec, i.isLt]

/-- A monomial over `N` Boolean variables: `(coeff, variable_list)`.
    Evaluating on `x : Fin N -> Bool` gives `coeff * ∏_{i ∈ vars} x_i`.
    Because `x_i^2 = x_i` on `{0,1}`, repeated variables only reduce or
    preserve multilinear degree, and by Möbius inversion every real multilinear
    polynomial agreeing with an integer-valued function on `{0,1}^N` has
    exact integer coefficients. -/
abbrev Monomial (N : Nat) := Int × List (Fin N)

def evalMonomial {N : Nat} (m : Monomial N) (x : Fin N -> Bool) : Int :=
  if m.2.all x then m.1 else 0

def evalPoly {N : Nat} : List (Monomial N) -> (Fin N -> Bool) -> Int
  | [], _ => 0
  | m :: ms, x => evalMonomial m x + evalPoly ms x

/-- Real multilinear polynomial degree `<= d` for an integer-valued function on `{0,1}^N`. -/
def HasDegLe {N : Nat} (d : Nat) (g : (Fin N -> Bool) -> Int) : Prop :=
  ∃ p : List (Monomial N), (∀ m ∈ p, m.2.length <= d) ∧ (∀ x, evalPoly p x = g x)

/-- Real multilinear polynomial degree `<= d` for a Boolean function `f : {0,1}^N -> {0,1}`. -/
def BoolHasDegLe {N : Nat} (d : Nat) (f : (Fin N -> Bool) -> Bool) : Prop :=
  HasDegLe d (fun x => boolToInt (f x))

theorem evalPoly_append {N : Nat} (p q : List (Monomial N)) (x : Fin N -> Bool) :
    evalPoly (p ++ q) x = evalPoly p x + evalPoly q x := by
  induction p with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp [evalPoly, ih]
    omega

theorem evalPoly_scale {N : Nat} (c : Int) (p : List (Monomial N)) (x : Fin N -> Bool) :
    evalPoly (p.map (fun m => (c * m.1, m.2))) x = c * evalPoly p x := by
  induction p with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [List.map_cons, evalPoly, ih]
    unfold evalMonomial
    cases m.2.all x <;> simp [Int.mul_add]

theorem hasDegLe_congr {N d : Nat} {g1 g2 : (Fin N -> Bool) -> Int}
    (h : HasDegLe d g1) (heq : ∀ x, g1 x = g2 x) : HasDegLe d g2 := by
  rcases h with ⟨p, hdeg, heval⟩
  exact ⟨p, hdeg, fun x => by rw [heval x, heq x]⟩

theorem hasDegLe_const {N d : Nat} (c : Int) : HasDegLe d (fun _ : Fin N -> Bool => c) := by
  refine ⟨[(c, [])], ?_, ?_⟩
  · intro m hm
    simp at hm
    subst hm
    simp
  · intro x
    simp [evalPoly, evalMonomial]

theorem hasDegLe_add {N d : Nat} {g1 g2 : (Fin N -> Bool) -> Int}
    (h1 : HasDegLe d g1) (h2 : HasDegLe d g2) : HasDegLe d (fun x => g1 x + g2 x) := by
  rcases h1 with ⟨p1, hd1, he1⟩
  rcases h2 with ⟨p2, hd2, he2⟩
  refine ⟨p1 ++ p2, ?_, ?_⟩
  · intro m hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h => exact hd1 m h
    | inr h => exact hd2 m h
  · intro x
    rw [evalPoly_append, he1 x, he2 x]

theorem hasDegLe_smul {N d : Nat} (c : Int) {g : (Fin N -> Bool) -> Int}
    (h : HasDegLe d g) : HasDegLe d (fun x => c * g x) := by
  rcases h with ⟨p, hd, he⟩
  refine ⟨p.map (fun m => (c * m.1, m.2)), ?_, ?_⟩
  · intro m hm
    rw [List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩
    exact hd m' hm'
  · intro x
    rw [evalPoly_scale, he x]

theorem hasDegLe_xor_const {N d : Nat} (b : Bool) {f : (Fin N -> Bool) -> Bool}
    (h : BoolHasDegLe d f) : BoolHasDegLe d (fun x => xor (f x) b) := by
  cases b with
  | false =>
    exact hasDegLe_congr h (fun x => by dsimp only; cases f x <;> rfl)
  | true =>
    have h1 : HasDegLe d (fun x => (1 : Int) + (-1 : Int) * boolToInt (f x)) :=
      hasDegLe_add (hasDegLe_const 1) (hasDegLe_smul (-1) h)
    exact hasDegLe_congr h1 (fun x => by dsimp only; cases f x <;> rfl)

/-! ## Section 2: Boolean Substitutions & Discrete Derivative -/

/-- Each original variable can be substituted by `false`, `true`, `y_j`, or `!y_j`. -/
inductive SubstVal (M : Nat) where
  | constFalse : SubstVal M
  | constTrue : SubstVal M
  | var (j : Fin M) : SubstVal M
  | negVar (j : Fin M) : SubstVal M

def evalSubstVal {M : Nat} (v : SubstVal M) (y : Fin M -> Bool) : Bool :=
  match v with
  | .constFalse => false
  | .constTrue => true
  | .var j => y j
  | .negVar j => !(y j)

def substAtom {M : Nat} (v : SubstVal M) (p : List (Monomial M)) : List (Monomial M) :=
  match v with
  | .constFalse => []
  | .constTrue => p
  | .var j => p.map (fun m => (m.1, j :: m.2))
  | .negVar j => p ++ p.map (fun m => (-m.1, j :: m.2))

theorem evalPoly_map_cons {M : Nat} (j : Fin M) (p : List (Monomial M)) (y : Fin M -> Bool) :
    evalPoly (p.map (fun m => (m.1, j :: m.2))) y =
      if y j then evalPoly p y else 0 := by
  induction p with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [List.map_cons, evalPoly, ih]
    unfold evalMonomial
    cases hy : y j <;> simp [List.all_cons, hy]

theorem evalPoly_map_neg_cons {M : Nat} (j : Fin M) (p : List (Monomial M)) (y : Fin M -> Bool) :
    evalPoly (p.map (fun m => (-m.1, j :: m.2))) y =
      if y j then -(evalPoly p y) else 0 := by
  induction p with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [List.map_cons, evalPoly, ih]
    unfold evalMonomial
    cases hy : y j
    · simp [List.all_cons, hy]
    · cases hm : m.2.all y <;> simp [List.all_cons, hy, hm] <;> omega

theorem evalPoly_substAtom {M : Nat} (v : SubstVal M) (p : List (Monomial M)) (y : Fin M -> Bool) :
    evalPoly (substAtom v p) y = if evalSubstVal v y then evalPoly p y else 0 := by
  cases v with
  | constFalse => simp [substAtom, evalSubstVal, evalPoly]
  | constTrue => simp [substAtom, evalSubstVal]
  | var j =>
    rw [substAtom, evalSubstVal, evalPoly_map_cons]
  | negVar j =>
    simp only [substAtom, evalSubstVal, evalPoly_append, evalPoly_map_neg_cons]
    by_cases hy : y j = true <;> simp [hy] <;> omega

theorem substAtom_deg {M d : Nat} (v : SubstVal M) (p : List (Monomial M))
    (hp : ∀ m ∈ p, m.2.length <= d) :
    ∀ m ∈ substAtom v p, m.2.length <= d + 1 := by
  cases v with
  | constFalse =>
    intro m hm; simp [substAtom] at hm
  | constTrue =>
    intro m hm
    have := hp m hm
    omega
  | var j =>
    intro m hm
    simp only [substAtom, List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩
    have := hp m' hm'
    simp; omega
  | negVar j =>
    intro m hm
    simp only [substAtom, List.mem_append, List.mem_map] at hm
    cases hm with
    | inl h => have := hp m h; omega
    | inr h =>
      rcases h with ⟨m', hm', rfl⟩
      have := hp m' hm'
      simp; omega

def substVarList {N M : Nat} (phi : Fin N -> SubstVal M) (c : Int) :
    List (Fin N) -> List (Monomial M)
  | [] => [(c, [])]
  | k :: ks => substAtom (phi k) (substVarList phi c ks)

theorem evalPoly_substVarList {N M : Nat} (phi : Fin N -> SubstVal M) (c : Int)
    (L : List (Fin N)) (y : Fin M -> Bool) :
    evalPoly (substVarList phi c L) y =
      evalMonomial (c, L) (fun k => evalSubstVal (phi k) y) := by
  induction L with
  | nil => simp [substVarList, evalPoly, evalMonomial]
  | cons k ks ih =>
    simp only [substVarList, evalPoly_substAtom, ih, evalMonomial, List.all_cons]
    by_cases hv : evalSubstVal (phi k) y = true <;> simp [hv]

theorem substVarList_deg {N M : Nat} (phi : Fin N -> SubstVal M) (c : Int) (L : List (Fin N)) :
    ∀ m ∈ substVarList phi c L, m.2.length <= L.length := by
  induction L with
  | nil =>
    intro m hm
    simp [substVarList] at hm
    rcases hm with rfl
    simp
  | cons k ks ih =>
    simp only [substVarList, List.length_cons]
    exact substAtom_deg (phi k) (substVarList phi c ks) ih

def substPoly {N M : Nat} (phi : Fin N -> SubstVal M) : List (Monomial N) -> List (Monomial M)
  | [] => []
  | m :: ms => substVarList phi m.1 m.2 ++ substPoly phi ms

theorem evalPoly_substPoly {N M : Nat} (phi : Fin N -> SubstVal M)
    (p : List (Monomial N)) (y : Fin M -> Bool) :
    evalPoly (substPoly phi p) y = evalPoly p (fun k => evalSubstVal (phi k) y) := by
  induction p with
  | nil => simp [substPoly, evalPoly]
  | cons m ms ih =>
    simp [substPoly, evalPoly_append, evalPoly_substVarList, ih, evalPoly]

theorem substPoly_deg {N M d : Nat} (phi : Fin N -> SubstVal M)
    (p : List (Monomial N)) (hp : ∀ m ∈ p, m.2.length <= d) :
    ∀ m ∈ substPoly phi p, m.2.length <= d := by
  induction p with
  | nil => intro m hm; simp [substPoly] at hm
  | cons m' ms ih =>
    intro m hm
    simp only [substPoly, List.mem_append] at hm
    cases hm with
    | inl h =>
      have h1 := substVarList_deg phi m'.1 m'.2 m h
      have h2 := hp m' (by simp)
      omega
    | inr h =>
      exact ih (fun x hx => hp x (by simp [hx])) m h

/-- General Boolean Substitution Theorem: any coordinate substitution `x_k := 0 | 1 | y_j | !y_j`
    preserves `HasDegLe d`. -/
theorem hasDegLe_subst {N M d : Nat} (phi : Fin N -> SubstVal M)
    {g : (Fin N -> Bool) -> Int} (hg : HasDegLe d g) :
    HasDegLe d (fun y => g (fun k => evalSubstVal (phi k) y)) := by
  rcases hg with ⟨p, hd, he⟩
  exact ⟨substPoly phi p, substPoly_deg phi p hd, fun y => by rw [evalPoly_substPoly, he]⟩

/-- Recentering around an arbitrary input `x0` and normalizing `f x0 ↦ false` preserves `BoolHasDegLe d`. -/
theorem boolHasDegLe_recenter {N d : Nat} {f : (Fin N -> Bool) -> Bool} (x0 : Fin N -> Bool)
    (hf : BoolHasDegLe d f) :
    BoolHasDegLe d (fun y => xor (f (fun k => xor (x0 k) (y k))) (f x0)) := by
  let phi : Fin N -> SubstVal N := fun k => if x0 k then .negVar k else .var k
  have hsub : BoolHasDegLe d (fun y => f (fun k => evalSubstVal (phi k) y)) :=
    hasDegLe_subst phi hf
  have hcongr : BoolHasDegLe d (fun y => f (fun k => xor (x0 k) (y k))) :=
    hasDegLe_congr hsub (fun y => by
      apply congrArg boolToInt
      apply congrArg f
      funext k
      simp only [phi]
      cases hx : x0 k <;> cases hy : y k <;> simp [hx, hy, evalSubstVal])
  exact hasDegLe_xor_const (f x0) hcongr

/-- Filter out the last coordinate `n` from a monomial on `Fin (n + 1)` to get the discrete derivative. -/
def dropLastVars {n : Nat} : List (Fin (n + 1)) -> List (Fin n)
  | [] => []
  | i :: is =>
    if h : i.val < n then ⟨i.val, h⟩ :: dropLastVars is
    else dropLastVars is

theorem dropLastVars_length_lt {n : Nat} (L : List (Fin (n + 1)))
    (hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ L) :
    (dropLastVars L).length < L.length := by
  induction L with
  | nil => simp at hmem
  | cons i is ih =>
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      subst heq
      have hlt : ¬ (n < n) := Nat.lt_irrefl n
      simp only [dropLastVars, hlt, ↓reduceDIte, List.length_cons]
      have hle : ∀ M : List (Fin (n + 1)), (dropLastVars M).length <= M.length := by
        intro M
        induction M with
        | nil => simp [dropLastVars]
        | cons a as iha =>
          simp only [dropLastVars, List.length_cons]
          split
          · simp only [List.length_cons]; omega
          · omega
      have := hle is
      omega
    | inr htail =>
      have hrec := ih htail
      simp only [dropLastVars, List.length_cons]
      split
      · simp only [List.length_cons]; omega
      · omega

theorem dropLastVars_all_snoc {n : Nat} (L : List (Fin (n + 1))) (x : Fin n -> Bool) :
    L.all (snocVec x true) = (dropLastVars L).all x := by
  induction L with
  | nil => simp [dropLastVars]
  | cons i is ih =>
    simp only [List.all_cons, dropLastVars, ih, snocVec]
    split
    · rfl
    · simp

theorem all_snoc_false_of_mem_last {n : Nat} (L : List (Fin (n + 1))) (x : Fin n -> Bool)
    (hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ L) :
    L.all (snocVec x false) = false := by
  induction L with
  | nil => simp at hmem
  | cons i is ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.all_cons]
    cases hmem with
    | inl heq =>
      subst heq
      simp [snocVec]
    | inr htail =>
      rw [ih htail, Bool.and_false]

theorem all_snoc_eq_of_not_mem_last {n : Nat} (L : List (Fin (n + 1))) (x : Fin n -> Bool)
    (hnot : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉ L) :
    L.all (snocVec x true) = L.all (snocVec x false) := by
  induction L with
  | nil => simp
  | cons i is ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hlt : i.val < n := by
      have hi := i.isLt
      have hne : i.val ≠ n := fun h => hnot.1 (Fin.ext (Eq.symm h))
      omega
    simp only [List.all_cons, snocVec, hlt, ↓reduceDIte, ih hnot.2]

def diffLastPoly {n : Nat} : List (Monomial (n + 1)) -> List (Monomial n)
  | [] => []
  | m :: ms =>
    if m.2.contains ⟨n, Nat.lt_succ_self n⟩ then
      (m.1, dropLastVars m.2) :: diffLastPoly ms
    else
      diffLastPoly ms

theorem evalPoly_diffLastPoly {n : Nat} (p : List (Monomial (n + 1))) (x : Fin n -> Bool) :
    evalPoly (diffLastPoly p) x = evalPoly p (snocVec x true) - evalPoly p (snocVec x false) := by
  induction p with
  | nil => simp [diffLastPoly, evalPoly]
  | cons m ms ih =>
    simp only [diffLastPoly, evalPoly]
    by_cases hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ m.2
    · have hcont : m.2.contains ⟨n, Nat.lt_succ_self n⟩ = true := by
        rw [List.contains_iff_exists_mem_beq]
        exact ⟨⟨n, Nat.lt_succ_self n⟩, hmem, beq_self_eq_true _⟩
      simp only [hcont, ↓reduceIte, evalPoly, ih, evalMonomial]
      rw [dropLastVars_all_snoc, all_snoc_false_of_mem_last m.2 x hmem]
      simp
      omega
    · have hcont : m.2.contains ⟨n, Nat.lt_succ_self n⟩ = false := by
        cases hc : m.2.contains ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · rw [List.contains_iff_exists_mem_beq] at hc
          rcases hc with ⟨a, ha, hab⟩
          have : a = ⟨n, Nat.lt_succ_self n⟩ := (beq_iff_eq.mp hab).symm
          subst this
          exact absurd ha hmem
      simp only [hcont, Bool.false_eq_true, ↓reduceIte, ih, evalMonomial]
      rw [all_snoc_eq_of_not_mem_last m.2 x hmem]
      omega

theorem diffLastPoly_deg {n d : Nat} (p : List (Monomial (n + 1)))
    (hp : ∀ m ∈ p, m.2.length <= d + 1) :
    ∀ m ∈ diffLastPoly p, m.2.length <= d := by
  induction p with
  | nil => intro m hm; simp [diffLastPoly] at hm
  | cons m' ms ih =>
    intro m hm
    simp only [diffLastPoly] at hm
    split at hm
    · rename_i hcont
      simp only [List.mem_cons] at hm
      cases hm with
      | inl heq =>
        subst heq
        rw [List.contains_iff_exists_mem_beq] at hcont
        rcases hcont with ⟨a, ha, hab⟩
        have : a = ⟨n, Nat.lt_succ_self n⟩ := (beq_iff_eq.mp hab).symm
        subst this
        have hlt := dropLastVars_length_lt m'.2 ha
        have hle := hp m' (by simp)
        dsimp only
        omega
      | inr htail =>
        exact ih (fun x hx => hp x (by simp [hx])) m htail
    · exact ih (fun x hx => hp x (by simp [hx])) m hm

/-- Discrete derivative along the last variable drops degree by 1. -/
theorem hasDegLe_diff_last {n d : Nat} {f : (Fin (n + 1) -> Bool) -> Int}
    (hf : HasDegLe (d + 1) f) :
    HasDegLe d (fun x => f (snocVec x true) - f (snocVec x false)) := by
  rcases hf with ⟨p, hd, he⟩
  refine ⟨diffLastPoly p, diffLastPoly_deg p hd, fun x => ?_⟩
  rw [evalPoly_diffLastPoly, he, he]

/-! ## Section 3: Exact Recursive Level-Sum Framework & Binomial Formula -/

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

/-- Hamming weight of `x : Fin n -> Bool`. -/
def weight : (n : Nat) -> (Fin n -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 then 1 else 0) + weight n (fun i => x i.succ)

theorem weight_le (n : Nat) (x : Fin n -> Bool) : weight n x <= n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight]
    have := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

/-- Prepend bit `b` to `x : Fin n -> Bool` to form `Fin (n + 1) -> Bool`. -/
def consVec {n : Nat} (b : Bool) (x : Fin n -> Bool) : Fin (n + 1) -> Bool :=
  Fin.cases b x

/-- Exact sum of `g x` over all `x : Fin n -> Bool` of Hamming weight `k`. -/
def sumLevel : (n : Nat) -> Nat -> ((Fin n -> Bool) -> Int) -> Int
  | 0, 0, g => g (fun i => Fin.elim0 i)
  | 0, _ + 1, _ => 0
  | n + 1, 0, g => sumLevel n 0 (fun x => g (consVec false x))
  | n + 1, k + 1, g =>
      sumLevel n (k + 1) (fun x => g (consVec false x)) +
      sumLevel n k (fun x => g (consVec true x))

theorem sumLevel_congr (n k : Nat) {g1 g2 : (Fin n -> Bool) -> Int}
    (h : ∀ x, g1 x = g2 x) : sumLevel n k g1 = sumLevel n k g2 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact h _
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact ih 0 (fun x => h (consVec false x))
    | succ k =>
      simp only [sumLevel]
      rw [ih (k + 1) (fun x => h (consVec false x)), ih k (fun x => h (consVec true x))]

theorem sumLevel_zero (n k : Nat) : sumLevel n k (fun _ => 0) = 0 := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k => simp [sumLevel, ih]

theorem sumLevel_add (n k : Nat) (g1 g2 : (Fin n -> Bool) -> Int) :
    sumLevel n k (fun x => g1 x + g2 x) = sumLevel n k g1 + sumLevel n k g2 := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLevel]
  | succ n ih =>
    cases k with
    | zero => exact ih 0 _ _
    | succ k =>
      simp only [sumLevel]
      rw [ih (k + 1), ih k]
      omega

theorem sumLevel_smul (n k : Nat) (c : Int) (g : (Fin n -> Bool) -> Int) :
    sumLevel n k (fun x => c * g x) = c * sumLevel n k g := by
  induction n generalizing k with
  | zero => cases k <;> simp [sumLevel]
  | succ n ih =>
    cases k with
    | zero => exact ih 0 _
    | succ k =>
      simp only [sumLevel]
      rw [ih (k + 1), ih k, Int.mul_add]

theorem sumLevel_const_one (n k : Nat) :
    sumLevel n k (fun _ => 1) = (binom n k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [sumLevel, binom]
      rw [ih 0]; simp [binom]
    | succ k =>
      simp only [sumLevel, binom]
      rw [ih (k + 1), ih k]
      omega

theorem weight_cons_false {n : Nat} (x : Fin n -> Bool) :
    weight (n + 1) (consVec false x) = weight n x := by
  simp [weight, consVec]

theorem weight_cons_true {n : Nat} (x : Fin n -> Bool) :
    weight (n + 1) (consVec true x) = weight n x + 1 := by
  simp only [weight, consVec, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
  exact Nat.add_comm 1 (weight n x)

theorem weight_eq_zero_imp {n : Nat} (u : Fin n -> Bool) (hw : weight n u = 0) :
    u = fun _ => false := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [weight] at hw
    have hu0 : u 0 = false := by
      cases h : u 0
      · rfl
      · simp [h] at hw
    have htail : (fun i : Fin n => u i.succ) = fun _ => false :=
      ih (fun i => u i.succ) (by simp [hu0] at hw; exact hw)
    funext i
    cases i using Fin.cases with
    | zero => exact hu0
    | succ j => exact congrFun htail j

theorem fin_cons_eta {n : Nat} (x : Fin (n + 1) -> Bool) :
    consVec (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem sumLevel_nonneg (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (h : ∀ x, weight n x = k -> 0 <= g x) : 0 <= sumLevel n k g := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact h _ rfl
    | succ k => simp [sumLevel]
  | succ n ih =>
    cases k with
    | zero =>
      exact ih 0 _ (fun x hx => h (consVec false x) (by rw [weight_cons_false, hx]))
    | succ k =>
      simp only [sumLevel]
      have h1 := ih (k + 1) _ (fun x hx => h (consVec false x) (by rw [weight_cons_false, hx]))
      have h2 := ih k _ (fun x hx => h (consVec true x) (by rw [weight_cons_true, hx]))
      omega

theorem sumLevel_nonpos (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (h : ∀ x, weight n x = k -> g x <= 0) : sumLevel n k g <= 0 := by
  have h1 := sumLevel_nonneg n k (fun x => (-1) * g x) (fun x hx => by have := h x hx; omega)
  rw [sumLevel_smul] at h1
  omega

theorem sumLevel_le_binom (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (h : ∀ x, weight n x = k -> g x <= 1) : sumLevel n k g <= (binom n k : Int) := by
  have h1 := sumLevel_nonneg n k (fun x => (1 : Int) + (-1 : Int) * g x)
    (fun x hx => by have := h x hx; omega)
  rw [sumLevel_add, sumLevel_const_one, sumLevel_smul] at h1
  omega

theorem eq_zero_of_sumLevel_zero_nonneg (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (hnn : ∀ x, weight n x = k -> 0 <= g x) (hsum : sumLevel n k g = 0) :
    ∀ x, weight n x = k -> g x = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      intro x _
      have heq : x = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      rw [heq]; exact hsum
    | succ k =>
      intro x hx; simp [weight] at hx
  | succ n ih =>
    cases k with
    | zero =>
      intro x hx
      have hx0 : x 0 = false := by
        simp only [weight] at hx
        cases h0 : x 0 <;> simp [h0] at hx <;> rfl
      have htail : weight n (fun i => x i.succ) = 0 := by
        simp only [weight, hx0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hx
        exact hx
      have hres := ih 0 (fun y => g (consVec false y))
        (fun y hy => hnn (consVec false y) (by rw [weight_cons_false, hy]))
        hsum (fun i => x i.succ) htail
      have heta : consVec false (fun i => x i.succ) = x := by
        rw [← hx0]; exact fin_cons_eta x
      rw [heta] at hres
      exact hres
    | succ k =>
      simp only [sumLevel] at hsum
      have hnn0 : ∀ y, weight n y = k + 1 -> 0 <= g (consVec false y) :=
        fun y hy => hnn (consVec false y) (by rw [weight_cons_false, hy])
      have hnn1 : ∀ y, weight n y = k -> 0 <= g (consVec true y) :=
        fun y hy => hnn (consVec true y) (by rw [weight_cons_true, hy])
      have hs0 := sumLevel_nonneg n (k + 1) _ hnn0
      have hs1 := sumLevel_nonneg n k _ hnn1
      have hz0 : sumLevel n (k + 1) (fun y => g (consVec false y)) = 0 := by omega
      have hz1 : sumLevel n k (fun y => g (consVec true y)) = 0 := by omega
      intro x hx
      cases h0 : x 0 with
      | false =>
        have htail : weight n (fun i => x i.succ) = k + 1 := by
          simp only [weight, h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hx; exact hx
        have hres := ih (k + 1) _ hnn0 hz0 (fun i => x i.succ) htail
        have heta : consVec false (fun i => x i.succ) = x := by rw [← h0]; exact fin_cons_eta x
        rw [heta] at hres; exact hres
      | true =>
        have htail : weight n (fun i => x i.succ) = k := by
          simp only [weight, h0, ↓reduceIte] at hx; omega
        have hres := ih k _ hnn1 hz1 (fun i => x i.succ) htail
        have heta : consVec true (fun i => x i.succ) = x := by rw [← h0]; exact fin_cons_eta x
        rw [heta] at hres; exact hres

theorem eq_zero_of_sumLevel_zero_nonpos (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (hnp : ∀ x, weight n x = k -> g x <= 0) (hsum : sumLevel n k g = 0) :
    ∀ x, weight n x = k -> g x = 0 := by
  have h := eq_zero_of_sumLevel_zero_nonneg n k (fun x => (-1) * g x)
    (fun x hx => by have := hnp x hx; omega)
    (by rw [sumLevel_smul, hsum]; rfl)
  intro x hx
  have := h x hx
  omega

theorem eq_one_of_sumLevel_eq_binom (n k : Nat) (g : (Fin n -> Bool) -> Int)
    (hle : ∀ x, weight n x = k -> g x <= 1) (hsum : sumLevel n k g = (binom n k : Int)) :
    ∀ x, weight n x = k -> g x = 1 := by
  have h := eq_zero_of_sumLevel_zero_nonneg n k (fun x => (1 : Int) + (-1 : Int) * g x)
    (fun x hx => by have := hle x hx; omega)
    (by rw [sumLevel_add, sumLevel_const_one, sumLevel_smul, hsum]; omega)
  intro x hx
  have := h x hx
  omega

theorem sumLevel_zero_eq_eval (n : Nat) (g : (Fin n -> Bool) -> Int) :
    sumLevel n 0 g = g (fun _ => false) := by
  induction n with
  | zero =>
    simp only [sumLevel]
    congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumLevel]
    rw [ih]
    congr 1; funext i
    cases i using Fin.cases <;> rfl

theorem sumLevel_one_eq_of_eq (n : Nat) (g : (Fin n -> Bool) -> Int) (v : Int)
    (h : ∀ i : Fin n, g (unitVec n i) = v) :
    sumLevel n 1 g = (n : Int) * v := by
  induction n with
  | zero => simp [sumLevel]
  | succ n ih =>
    simp only [sumLevel]
    have h1 := ih (fun x => g (consVec false x)) (fun i => by
      have hi := h i.succ
      have heq : consVec false (unitVec n i) = unitVec (n + 1) i.succ := by
        funext k
        cases k using Fin.cases with
        | zero =>
          have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          simp [consVec, unitVec, hne]
        | succ k' =>
          by_cases hk : k' = i
          · subst hk; simp [consVec, unitVec]
          · have hs : k'.succ ≠ i.succ := fun h' => hk (Fin.succ_inj.mp h')
            simp [consVec, unitVec, hk, hs]
      rw [heq]; exact hi)
    have h2 : sumLevel n 0 (fun x => g (consVec true x)) = v := by
      rw [sumLevel_zero_eq_eval]
      have heq : consVec true (fun _ : Fin n => false) = unitVec (n + 1) 0 := by
        funext k
        cases k using Fin.cases with
        | zero => simp [consVec, unitVec]
        | succ k' => simp [consVec, unitVec, Fin.succ_ne_zero]
      rw [heq]; exact h 0
    rw [h1, h2, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- Bitmask containment `m ⊆ x`. -/
def maskSub : (n : Nat) -> (Fin n -> Bool) -> (Fin n -> Bool) -> Bool
  | 0, _, _ => true
  | n + 1, m, x => (!m 0 || x 0) && maskSub n (fun i => m i.succ) (fun i => x i.succ)

def evalMask (n : Nat) (m x : Fin n -> Bool) : Int :=
  if maskSub n m x then 1 else 0

theorem maskSub_iff (n : Nat) (m x : Fin n -> Bool) :
    maskSub n m x = true ↔ ∀ i : Fin n, m i = true -> x i = true := by
  induction n with
  | zero =>
    simp only [maskSub, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [maskSub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h0, htail⟩ i hi
      cases i using Fin.cases with
      | zero =>
        cases h0 with
        | inl hf => rw [hf] at hi; contradiction
        | inr ht => exact ht
      | succ j => exact (ih _ _).mp htail j hi
    · intro h
      constructor
      · cases hm0 : m 0
        · exact Or.inl rfl
        · exact Or.inr (h 0 hm0)
      · exact (ih _ _).mpr (fun j hj => h j.succ hj)

/-- Exact Universal Level-Sum Formula for ANY monomial mask `m` on `n` variables! -/
theorem sumLevel_evalMask (n k : Nat) (m : Fin n -> Bool) :
    sumLevel n k (evalMask n m) =
      if k < weight n m then 0 else (binom (n - weight n m) (k - weight n m) : Int) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [sumLevel, evalMask, maskSub, weight, binom]
    | succ k => simp [sumLevel, weight, binom]
  | succ n ih =>
    let m' : Fin n -> Bool := fun i => m i.succ
    have hwle : weight n m' <= n := weight_le n m'
    cases hm0 : m 0 with
    | true =>
      have hw : weight (n + 1) m = weight n m' + 1 := by
        simp [weight, hm0, m']; omega
      cases k with
      | zero =>
        simp only [sumLevel, hw]
        have hzero : sumLevel n 0 (fun x => evalMask (n + 1) m (consVec false x)) = 0 := by
          rw [sumLevel_congr n 0 (g2 := fun _ => 0)]
          · exact sumLevel_zero n 0
          · intro x; simp [evalMask, maskSub, consVec, hm0]
        rw [hzero]
        have hlt : 0 < weight n m' + 1 := Nat.succ_pos _
        simp [hlt]
      | succ k =>
        simp only [sumLevel, hw]
        have hzero : sumLevel n (k + 1) (fun x => evalMask (n + 1) m (consVec false x)) = 0 := by
          rw [sumLevel_congr n (k + 1) (g2 := fun _ => 0)]
          · exact sumLevel_zero n (k + 1)
          · intro x; simp [evalMask, maskSub, consVec, hm0]
        have htrue : sumLevel n k (fun x => evalMask (n + 1) m (consVec true x)) =
            sumLevel n k (evalMask n m') := by
          apply sumLevel_congr
          intro x; simp [evalMask, maskSub, consVec, hm0, m']
        rw [hzero, htrue, ih k m', Int.zero_add]
        have hsub1 : (n + 1) - (weight n m' + 1) = n - weight n m' := by omega
        have hsub2 : (k + 1) - (weight n m' + 1) = k - weight n m' := by omega
        rw [hsub1, hsub2]
        by_cases hlt : k < weight n m'
        · have hlt' : k + 1 < weight n m' + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (k + 1 < weight n m' + 1) := by omega
          simp [hlt, hlt']
    | false =>
      have hw : weight (n + 1) m = weight n m' := by
        simp [weight, hm0, m']
      have hf : ∀ j, sumLevel n j (fun x => evalMask (n + 1) m (consVec false x)) =
          sumLevel n j (evalMask n m') := by
        intro j; apply sumLevel_congr; intro x; simp [evalMask, maskSub, consVec, hm0, m']
      have ht : ∀ j, sumLevel n j (fun x => evalMask (n + 1) m (consVec true x)) =
          sumLevel n j (evalMask n m') := by
        intro j; apply sumLevel_congr; intro x; simp [evalMask, maskSub, consVec, hm0, m']
      cases k with
      | zero =>
        simp only [sumLevel, hw, hf 0, ih 0 m']
        by_cases hlt : 0 < weight n m'
        · simp [hlt]
        · simp [hlt, binom]
      | succ k =>
        simp only [sumLevel, hw, hf (k + 1), ht k, ih (k + 1) m', ih k m']
        by_cases h1 : k + 1 < weight n m'
        · have h2 : k < weight n m' := by omega
          simp [h1, h2]
        · by_cases h2 : k < weight n m'
          · have heq : k + 1 - weight n m' = 0 := by omega
            simp [h1, h2, heq, binom]
          · simp only [h1, h2, ↓reduceIte]
            have ha : n + 1 - weight n m' = (n - weight n m') + 1 := by omega
            have hb : k + 1 - weight n m' = (k - weight n m') + 1 := by omega
            rw [ha, hb, binom]
            omega

def listToMask (n : Nat) (L : List (Fin n)) : Fin n -> Bool :=
  fun i => L.any (fun j => decide (j = i))

theorem listToMask_eq_true (n : Nat) (L : List (Fin n)) (i : Fin n) :
    listToMask n L i = true ↔ i ∈ L := by
  simp only [listToMask, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hi; exact ⟨i, hi, rfl⟩

theorem evalMonomial_eq_smul_evalMask {n : Nat} (m : Monomial n) (x : Fin n -> Bool) :
    evalMonomial m x = m.1 * evalMask n (listToMask n m.2) x := by
  unfold evalMonomial evalMask
  have hiff : m.2.all x = true ↔ maskSub n (listToMask n m.2) x = true := by
    rw [List.all_eq_true, maskSub_iff]
    constructor
    · intro h i hi
      exact h i ((listToMask_eq_true n m.2 i).mp hi)
    · intro h i hi
      exact h i ((listToMask_eq_true n m.2 i).mpr hi)
  cases h1 : m.2.all x <;> cases h2 : maskSub n (listToMask n m.2) x
  · simp
  · exfalso; have := hiff.mpr h2; rw [h1] at this; contradiction
  · exfalso; have := hiff.mp h1; rw [h2] at this; contradiction
  · simp

theorem weight_or_unit_le (n : Nat) (a : Fin n) (m : Fin n -> Bool) :
    weight n (fun i => decide (a = i) || m i) <= weight n m + 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [weight]
    cases a using Fin.cases with
    | zero =>
      have htail : (fun i : Fin n => decide ((0 : Fin (n + 1)) = i.succ) || m i.succ) =
          (fun i : Fin n => m i.succ) := by
        funext i
        have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        simp [hne]
      rw [htail]
      cases hm0 : m 0 <;> simp [hm0] <;> omega
    | succ a' =>
      have h0 : decide (a'.succ = (0 : Fin (n + 1))) = false := by
        simp [Fin.succ_ne_zero]
      have htail : (fun i : Fin n => decide (a'.succ = i.succ) || m i.succ) =
          (fun i : Fin n => decide (a' = i) || m i.succ) := by
        funext i
        by_cases h : a' = i
        · subst h; simp
        · have hs : a'.succ ≠ i.succ := fun h' => h (Fin.succ_inj.mp h')
          simp [h, hs]
      simp only [h0, Bool.false_or, htail]
      have hrec := ih a' (fun i => m i.succ)
      cases hm0 : m 0 <;> simp [hm0] <;> omega

theorem weight_listToMask_le (n : Nat) (L : List (Fin n)) :
    weight n (listToMask n L) <= L.length := by
  induction L with
  | nil =>
    have hz : weight n (fun _ : Fin n => false) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [weight, ih]
    have hlist : listToMask n [] = fun _ => false := by funext i; rfl
    rw [hlist, hz]
    exact Nat.zero_le _
  | cons a rest ih =>
    have hlist : listToMask n (a :: rest) = fun i => decide (a = i) || listToMask n rest i := by
      funext i; rfl
    rw [hlist, List.length_cons]
    have h1 := weight_or_unit_le n a (listToMask n rest)
    omega

/-- Linear combination of level sums `∑ (a, k) ∈ coeffs, a * sumLevel n k g`. -/
def evalLevelLinComb (n : Nat) (coeffs : List (Int × Nat)) (g : (Fin n -> Bool) -> Int) : Int :=
  match coeffs with
  | [] => 0
  | (a, k) :: rest => a * sumLevel n k g + evalLevelLinComb n rest g

/-- Value of `evalLevelLinComb` on any monomial of weight `w`. -/
def evalLevelLinCombAtWeight (n : Nat) (coeffs : List (Int × Nat)) (w : Nat) : Int :=
  match coeffs with
  | [] => 0
  | (a, k) :: rest =>
      a * (if k < w then 0 else (binom (n - w) (k - w) : Int)) +
      evalLevelLinCombAtWeight n rest w

theorem evalLevelLinComb_congr (n : Nat) (coeffs : List (Int × Nat))
    {g1 g2 : (Fin n -> Bool) -> Int} (h : ∀ x, g1 x = g2 x) :
    evalLevelLinComb n coeffs g1 = evalLevelLinComb n coeffs g2 := by
  induction coeffs with
  | nil => rfl
  | cons p rest ih =>
    simp only [evalLevelLinComb]
    rw [sumLevel_congr n p.2 h, ih]

theorem evalLevelLinComb_zero (n : Nat) (coeffs : List (Int × Nat)) :
    evalLevelLinComb n coeffs (fun _ => 0) = 0 := by
  induction coeffs with
  | nil => rfl
  | cons p rest ih => simp [evalLevelLinComb, sumLevel_zero, ih]

theorem evalLevelLinComb_add (n : Nat) (coeffs : List (Int × Nat))
    (g1 g2 : (Fin n -> Bool) -> Int) :
    evalLevelLinComb n coeffs (fun x => g1 x + g2 x) =
      evalLevelLinComb n coeffs g1 + evalLevelLinComb n coeffs g2 := by
  induction coeffs with
  | nil => simp [evalLevelLinComb]
  | cons p rest ih =>
    simp only [evalLevelLinComb, sumLevel_add, ih, Int.mul_add]
    omega

theorem evalLevelLinComb_smul (n : Nat) (coeffs : List (Int × Nat)) (c : Int)
    (g : (Fin n -> Bool) -> Int) :
    evalLevelLinComb n coeffs (fun x => c * g x) = c * evalLevelLinComb n coeffs g := by
  induction coeffs with
  | nil => simp [evalLevelLinComb]
  | cons p rest ih =>
    simp only [evalLevelLinComb, sumLevel_smul, ih, Int.mul_add]
    have hmul : p.1 * (c * sumLevel n p.2 g) = c * (p.1 * sumLevel n p.2 g) := by
      rw [← Int.mul_assoc, Int.mul_comm p.1 c, Int.mul_assoc]
    rw [hmul]

theorem evalLevelLinComb_evalMask (n : Nat) (coeffs : List (Int × Nat)) (m : Fin n -> Bool) :
    evalLevelLinComb n coeffs (evalMask n m) = evalLevelLinCombAtWeight n coeffs (weight n m) := by
  induction coeffs with
  | nil => rfl
  | cons p rest ih =>
    simp only [evalLevelLinComb, evalLevelLinCombAtWeight, sumLevel_evalMask, ih]

/-- Universal Level-Sum Identity Metatheorem:
    If a linear combination of level sums vanishes for all monomial weights `w <= d`,
    then it vanishes identically for EVERY function `g` with `HasDegLe d g`. -/
theorem sumLevel_lincomb_zero (n d : Nat) (coeffs : List (Int × Nat))
    (hcheck : ∀ w : Nat, w <= d -> evalLevelLinCombAtWeight n coeffs w = 0)
    {g : (Fin n -> Bool) -> Int} (hg : HasDegLe d g) :
    evalLevelLinComb n coeffs g = 0 := by
  rcases hg with ⟨p, hd, he⟩
  rw [← evalLevelLinComb_congr n coeffs he]
  clear he g
  induction p with
  | nil => exact evalLevelLinComb_zero n coeffs
  | cons m ms ih =>
    have hms : evalLevelLinComb n coeffs (evalPoly ms) = 0 :=
      ih (fun x hx => hd x (by simp [hx]))
    have hadd : evalLevelLinComb n coeffs (evalPoly (m :: ms)) =
        evalLevelLinComb n coeffs (evalMonomial m) + evalLevelLinComb n coeffs (evalPoly ms) :=
      evalLevelLinComb_add n coeffs (evalMonomial m) (evalPoly ms)
    rw [hadd, hms, Int.add_zero]
    rw [evalLevelLinComb_congr n coeffs (evalMonomial_eq_smul_evalMask m)]
    rw [evalLevelLinComb_smul, evalLevelLinComb_evalMask]
    have hw : weight n (listToMask n m.2) <= d :=
      Nat.le_trans (weight_listToMask_le n m.2) (hd m (by simp))
    rw [hcheck _ hw]
    simp

/-! ## Section 4: Exact Möbius Inversion for Degree <= 2 -/

def sumList {α : Type} (L : List α) (f : α -> Int) : Int :=
  match L with
  | [] => 0
  | a :: as => f a + sumList as f

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [sumList, ih]

theorem sumList_add {α : Type} (L : List α) (f1 f2 : α -> Int) :
    sumList L (fun a => f1 a + f2 a) = sumList L f1 + sumList L f2 := by
  induction L with
  | nil => simp [sumList]
  | cons _ _ ih => simp only [sumList, ih]; omega

theorem sumList_congr {α : Type} (L : List α) {f1 f2 : α -> Int} (h : ∀ a ∈ L, f1 a = f2 a) :
    sumList L f1 = sumList L f2 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem sumList_eq_zero_of_all_zero {α : Type} (L : List α) (f : α -> Int)
    (h : ∀ a ∈ L, f a = 0) : sumList L f = 0 := by
  rw [sumList_congr L h, sumList_zero]

theorem sumList_ite_eq {α : Type} [DecidableEq α] (L : List α) (a : α) (v : Int)
    (hmem : a ∈ L) (hnodup : L.Nodup) :
    sumList L (fun x => if x = a then v else 0) = v := by
  induction L with
  | nil => simp at hmem
  | cons b bs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [sumList]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have hrest : sumList bs (fun x => if x = b then v else 0) = 0 :=
        sumList_eq_zero_of_all_zero bs _ (fun x hx => by
          have hne : x ≠ b := fun h => hnodup.1 (h ▸ hx)
          simp [hne])
      rw [hrest, Int.add_zero]
    · simp only [hba, ↓reduceIte, Int.zero_add]
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq => exact absurd heq.symm hba
      | inr htail => exact ih htail hnodup.2

/-- Exact Möbius reconstruction of a degree <= 2 polynomial from its values on weights `<= 2`. -/
def mobius2 {n : Nat} (h : (Fin n -> Bool) -> Int) (x : Fin n -> Bool) : Int :=
  let h0 := h (fun _ => false)
  let t1 := sumList (List.finRange n) (fun i =>
    if x i then h (unitVec n i) - h0 else 0)
  let t2 := sumList (List.finRange n) (fun i =>
    sumList (List.finRange n) (fun j =>
      if i.val < j.val && x i && x j then
        h (pairVec n i j) - h (unitVec n i) - h (unitVec n j) + h0
      else 0))
  h0 + t1 + t2

theorem mobius2_zero {n : Nat} (x : Fin n -> Bool) :
    mobius2 (fun _ : Fin n -> Bool => (0 : Int)) x = 0 := by
  simp only [mobius2]
  have h1 : sumList (List.finRange n) (fun i => if x i then (0 : Int) - 0 else 0) = 0 :=
    sumList_eq_zero_of_all_zero _ _ (fun i _ => by cases x i <;> rfl)
  have h2 : sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val && x i && x j then (0 : Int) - 0 - 0 + 0 else 0)) = 0 :=
    sumList_eq_zero_of_all_zero _ _ (fun i _ =>
      sumList_eq_zero_of_all_zero _ _ (fun j _ => by split <;> rfl))
  rw [h1, h2]
  rfl

theorem mobius2_add {n : Nat} (h1 h2 : (Fin n -> Bool) -> Int) (x : Fin n -> Bool) :
    mobius2 (fun y => h1 y + h2 y) x = mobius2 h1 x + mobius2 h2 x := by
  simp only [mobius2]
  have ht1 : sumList (List.finRange n) (fun i =>
      if x i then (h1 (unitVec n i) + h2 (unitVec n i)) - (h1 (fun _ => false) + h2 (fun _ => false)) else 0) =
      sumList (List.finRange n) (fun i => if x i then h1 (unitVec n i) - h1 (fun _ => false) else 0) +
      sumList (List.finRange n) (fun i => if x i then h2 (unitVec n i) - h2 (fun _ => false) else 0) := by
    rw [← sumList_add]
    apply sumList_congr
    intro i _; cases x i <;> simp <;> omega
  have ht2 : sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val && x i && x j then
          (h1 (pairVec n i j) + h2 (pairVec n i j)) - (h1 (unitVec n i) + h2 (unitVec n i)) -
          (h1 (unitVec n j) + h2 (unitVec n j)) + (h1 (fun _ => false) + h2 (fun _ => false))
        else 0)) =
      sumList (List.finRange n) (fun i =>
        sumList (List.finRange n) (fun j =>
          if i.val < j.val && x i && x j then
            h1 (pairVec n i j) - h1 (unitVec n i) - h1 (unitVec n j) + h1 (fun _ => false)
          else 0)) +
      sumList (List.finRange n) (fun i =>
        sumList (List.finRange n) (fun j =>
          if i.val < j.val && x i && x j then
            h2 (pairVec n i j) - h2 (unitVec n i) - h2 (unitVec n j) + h2 (fun _ => false)
          else 0)) := by
    rw [← sumList_add]
    apply sumList_congr
    intro i _
    rw [← sumList_add]
    apply sumList_congr
    intro j _
    split <;> omega
  rw [ht1, ht2]
  omega

theorem mobius2_congr {n : Nat} {h1 h2 : (Fin n -> Bool) -> Int}
    (heq : ∀ y, h1 y = h2 y) (x : Fin n -> Bool) :
    mobius2 h1 x = mobius2 h2 x := by
  simp only [mobius2, heq]

theorem mobius2_evalMonomial_deg1 {n : Nat} (c : Int) (a : Fin n) (x : Fin n -> Bool) :
    mobius2 (evalMonomial (c, [a])) x = evalMonomial (c, [a]) x := by
  simp only [mobius2, evalMonomial, List.all_cons, List.all_nil, Bool.and_true]
  have ht1 : sumList (List.finRange n) (fun i =>
      if x i then (if unitVec n i a = true then c else 0) - 0 else 0) =
      if x a then c else 0 := by
    have hcongr : sumList (List.finRange n) (fun i =>
        if x i then (if unitVec n i a = true then c else 0) - 0 else 0) =
        sumList (List.finRange n) (fun i => if i = a then (if x a then c else 0) else 0) := by
      apply sumList_congr
      intro i _
      by_cases hia : i = a
      · subst hia; simp [unitVec]
      · have hne : a ≠ i := Ne.symm hia
        simp [unitVec, hia, hne]
    rw [hcongr]
    exact sumList_ite_eq (List.finRange n) a _ (List.mem_finRange a) (List.nodup_finRange n)
  have ht2 : sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val && x i && x j then
          (if pairVec n i j a = true then c else 0) -
          (if unitVec n i a = true then c else 0) -
          (if unitVec n j a = true then c else 0) + 0
        else 0)) = 0 := by
    apply sumList_eq_zero_of_all_zero
    intro i _
    apply sumList_eq_zero_of_all_zero
    intro j _
    by_cases hcond : (i.val < j.val && x i && x j) = true
    · simp only [hcond, ↓reduceIte]
      have hij : i ≠ j := fun h => by
        subst h
        simp at hcond
      by_cases hai : a = i
      · subst hai
        have haj : a ≠ j := hij
        simp [pairVec, unitVec, haj]
      · by_cases haj : a = j
        · subst haj
          simp [pairVec, unitVec, hai]
        · simp [pairVec, unitVec, hai, haj]
    · simp [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ht1, ht2]
  omega

theorem mobius2_evalMonomial_deg2_lt {n : Nat} (c : Int) (a b : Fin n) (hab : a.val < b.val)
    (x : Fin n -> Bool) :
    mobius2 (evalMonomial (c, [a, b])) x = evalMonomial (c, [a, b]) x := by
  have hne : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hab
  simp only [mobius2, evalMonomial, List.all_cons, List.all_nil, Bool.and_true]
  have ht1 : sumList (List.finRange n) (fun i =>
      if x i then (if (unitVec n i a && unitVec n i b) = true then c else 0) - 0 else 0) = 0 := by
    apply sumList_eq_zero_of_all_zero
    intro i _
    by_cases hai : a = i
    · subst hai; simp [unitVec, Ne.symm hne]
    · simp [unitVec, hai]
  have ht2 : sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val && x i && x j then
          (if (pairVec n i j a && pairVec n i j b) = true then c else 0) -
          (if (unitVec n i a && unitVec n i b) = true then c else 0) -
          (if (unitVec n j a && unitVec n j b) = true then c else 0) + 0
        else 0)) = if (x a && x b) = true then c else 0 := by
    have houter : sumList (List.finRange n) (fun i =>
        sumList (List.finRange n) (fun j =>
          if i.val < j.val && x i && x j then
            (if (pairVec n i j a && pairVec n i j b) = true then c else 0) -
            (if (unitVec n i a && unitVec n i b) = true then c else 0) -
            (if (unitVec n j a && unitVec n j b) = true then c else 0) + 0
          else 0)) =
        sumList (List.finRange n) (fun i =>
          if i = a then (if (x a && x b) = true then c else 0) else 0) := by
      apply sumList_congr
      intro i _
      by_cases hia : i = a
      · rw [hia]
        simp only [↓reduceIte]
        have hinner : sumList (List.finRange n) (fun j =>
            if a.val < j.val && x a && x j then
              (if (pairVec n a j a && pairVec n a j b) = true then c else 0) -
              (if (unitVec n a a && unitVec n a b) = true then c else 0) -
              (if (unitVec n j a && unitVec n j b) = true then c else 0) + 0
            else 0) =
            sumList (List.finRange n) (fun j =>
              if j = b then (if (x a && x b) = true then c else 0) else 0) := by
          apply sumList_congr
          intro j _
          by_cases hjb : j = b
          · rw [hjb]
            simp only [↓reduceIte, hab, decide_true, Bool.true_and, pairVec, unitVec,
              hne, Ne.symm hne, decide_false, Bool.or_false, Bool.false_or, Bool.and_true,
              Bool.and_false, Bool.false_and]
            cases hxa : x a <;> cases hxb : x b <;> simp [hxa, hxb]
          · simp only [hjb, ↓reduceIte]
            split
            · simp [pairVec, unitVec, hne, Ne.symm hne, hjb, Ne.symm hjb]
            · rfl
        rw [hinner]
        exact sumList_ite_eq (List.finRange n) b _ (List.mem_finRange b) (List.nodup_finRange n)
      · simp only [hia, ↓reduceIte]
        apply sumList_eq_zero_of_all_zero
        intro j _
        by_cases hcond : (i.val < j.val && x i && x j) = true
        · simp only [hcond, ↓reduceIte]
          have hlt : i.val < j.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.1.1
          have hpair : (pairVec n i j a && pairVec n i j b) = false := by
            simp only [pairVec, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
            by_cases haj : a = j
            · subst haj
              right
              have hbi : b ≠ i := fun h => by subst h; omega
              have hbj : b ≠ a := Ne.symm hne
              exact ⟨hbi, hbj⟩
            · left
              exact ⟨Ne.symm hia, haj⟩
          have hu1 : (unitVec n i a && unitVec n i b) = false := by
            simp [unitVec, Ne.symm hia]
          have hu2 : (unitVec n j a && unitVec n j b) = false := by
            by_cases haj : a = j
            · subst haj; simp [unitVec, Ne.symm hne]
            · simp [unitVec, haj]
          rw [hpair, hu1, hu2]
          simp
        · simp [hcond]
    rw [houter]
    exact sumList_ite_eq (List.finRange n) a _ (List.mem_finRange a) (List.nodup_finRange n)
  simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [ht1, ht2]
  omega

theorem mobius2_evalMonomial {n : Nat} (m : Monomial n) (hm : m.2.length <= 2) (x : Fin n -> Bool) :
    mobius2 (evalMonomial m) x = evalMonomial m x := by
  rcases m with ⟨c, L⟩
  match L with
  | [] =>
    simp only [mobius2, evalMonomial, List.all_nil, ↓reduceIte]
    have ht1 : sumList (List.finRange n) (fun i => if x i then c - c else 0) = 0 :=
      sumList_eq_zero_of_all_zero _ _ (fun i _ => by cases x i <;> simp)
    have ht2 : sumList (List.finRange n) (fun i =>
        sumList (List.finRange n) (fun j =>
          if i.val < j.val && x i && x j then c - c - c + c else 0)) = 0 :=
      sumList_eq_zero_of_all_zero _ _ (fun i _ =>
        sumList_eq_zero_of_all_zero _ _ (fun j _ => by split <;> omega))
    rw [ht1, ht2]
    omega
  | [a] => exact mobius2_evalMonomial_deg1 c a x
  | [a, b] =>
    by_cases hab : a = b
    · subst hab
      have hcongr : ∀ y, evalMonomial (c, [a, a]) y = evalMonomial (c, [a]) y := by
        intro y; simp [evalMonomial, List.all_cons]
      rw [mobius2_congr hcongr, hcongr]
      exact mobius2_evalMonomial_deg1 c a x
    · by_cases hlt : a.val < b.val
      · exact mobius2_evalMonomial_deg2_lt c a b hlt x
      · have hgt : b.val < a.val := by
          have : a.val ≠ b.val := fun h => hab (Fin.ext h)
          omega
        have hcongr : ∀ y, evalMonomial (c, [a, b]) y = evalMonomial (c, [b, a]) y := by
          intro y; simp [evalMonomial, List.all_cons, Bool.and_comm]
        rw [mobius2_congr hcongr, hcongr]
        exact mobius2_evalMonomial_deg2_lt c b a hgt x
  | _ :: _ :: _ :: _ =>
    simp at hm

theorem mobius2_eq_self {n : Nat} {h : (Fin n -> Bool) -> Int} (hh : HasDegLe 2 h)
    (x : Fin n -> Bool) : mobius2 h x = h x := by
  rcases hh with ⟨p, hd, he⟩
  rw [← mobius2_congr he, ← he x]
  clear he h
  induction p with
  | nil =>
    change mobius2 (fun _ => 0) x = 0
    exact mobius2_zero x
  | cons m ms ih =>
    have hadd : mobius2 (evalPoly (m :: ms)) x =
        mobius2 (evalMonomial m) x + mobius2 (evalPoly ms) x :=
      mobius2_add (evalMonomial m) (evalPoly ms) x
    rw [hadd, mobius2_evalMonomial m (hd m (by simp)) x, ih (fun m' hm' => hd m' (by simp [hm']))]
    rfl

theorem weight_zero_vec (n : Nat) : weight n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weight, ih]

theorem weight_unitVec (n : Nat) (j : Fin n) : weight n (unitVec n j) = 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [weight, unitVec, ↓reduceIte]
      have htail : (fun i : Fin n => decide (i.succ = (0 : Fin (n + 1)))) = fun _ => false := by
        funext i; simp [Fin.succ_ne_zero]
      rw [htail, weight_zero_vec]
      simp
    | succ j' =>
      simp only [weight, unitVec]
      have h0 : decide ((0 : Fin (n + 1)) = j'.succ) = false := by
        have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp [hne]
      have htail : (fun i : Fin n => decide (i.succ = j'.succ)) = unitVec n j' := by
        funext i
        by_cases h : i = j'
        · subst h; simp [unitVec]
        · have hs : i.succ ≠ j'.succ := fun h' => h (Fin.succ_inj.mp h')
          simp [unitVec, h, hs]
      simp only [h0, htail, ih j']
      simp

theorem weight_pairVec_le (n : Nat) (i j : Fin n) : weight n (pairVec n i j) <= 2 := by
  have h1 : pairVec n i j = fun k => decide (i = k) || unitVec n j k := by
    funext k
    simp only [pairVec, unitVec]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := Ne.symm hki
      simp [hki, hik]
  rw [h1]
  have hle := weight_or_unit_le n i (unitVec n j)
  rw [weight_unitVec] at hle
  exact hle

/-- Möbius Vanishing Theorem for Degree <= 2:
    If `HasDegLe 2 h` and `h x = 0` on all inputs of weight `<= 2`, then `h ≡ 0`. -/
theorem hasDegLe_two_eq_zero_of_weight_le_two {n : Nat} {h : (Fin n -> Bool) -> Int}
    (hh : HasDegLe 2 h) (hvan : ∀ x, weight n x <= 2 -> h x = 0) :
    ∀ x, h x = 0 := by
  intro x
  rw [← mobius2_eq_self hh x]
  simp only [mobius2]
  have h0 : h (fun _ => false) = 0 := hvan _ (by rw [weight_zero_vec]; omega)
  have ht1 : sumList (List.finRange n) (fun i => if x i then h (unitVec n i) - h (fun _ => false) else 0) = 0 :=
    sumList_eq_zero_of_all_zero _ _ (fun i _ => by
      have hi : h (unitVec n i) = 0 := hvan _ (by rw [weight_unitVec]; omega)
      cases hxi : x i <;> simp [hxi, hi, h0])
  have ht2 : sumList (List.finRange n) (fun i =>
      sumList (List.finRange n) (fun j =>
        if i.val < j.val && x i && x j then
          h (pairVec n i j) - h (unitVec n i) - h (unitVec n j) + h (fun _ => false)
        else 0)) = 0 :=
    sumList_eq_zero_of_all_zero _ _ (fun i _ =>
      sumList_eq_zero_of_all_zero _ _ (fun j _ => by
        have hij : h (pairVec n i j) = 0 := hvan _ (weight_pairVec_le n i j)
        have hi : h (unitVec n i) = 0 := hvan _ (by rw [weight_unitVec]; omega)
        have hj : h (unitVec n j) = 0 := hvan _ (by rw [weight_unitVec]; omega)
        split <;> simp [hij, hi, hj, h0]))
  rw [ht1, ht2, h0]
  rfl

/-! ## Section 5: Theorem A (Block-Collapse Equality) and `B_3 <= 6` -/

/-- Pairwise disjointness of `b` blocks over `Fin N`. -/
def DisjointBlocks {N b : Nat} (B : Fin b -> Fin N -> Bool) : Prop :=
  ∀ i j : Fin b, ∀ k : Fin N, B i k = true -> B j k = true -> i = j

/-- Flip all coordinates belonging to block `S`. -/
def flipBlock {N : Nat} (x : Fin N -> Bool) (S : Fin N -> Bool) : Fin N -> Bool :=
  fun k => xor (x k) (S k)

/-- Combined mask `⋁_{j : Fin b} (y j ∧ B j k)`. -/
def blockMask {N b : Nat} (B : Fin b -> Fin N -> Bool) (y : Fin b -> Bool) (k : Fin N) : Bool :=
  (List.finRange b).any (fun j => y j && B j k)

/-- Collapse `b` blocks around base input `x0`. -/
def collapseBlocks {N b : Nat} (x0 : Fin N -> Bool) (B : Fin b -> Fin N -> Bool)
    (y : Fin b -> Bool) : Fin N -> Bool :=
  fun k => xor (x0 k) (blockMask B y k)

/-- Every block `B j` is sensitive for `f` at `x0`. -/
def SensitiveBlocks {N b : Nat} (f : (Fin N -> Bool) -> Bool) (x0 : Fin N -> Bool)
    (B : Fin b -> Fin N -> Bool) : Prop :=
  ∀ j : Fin b, f (flipBlock x0 (B j)) ≠ f x0

/-- Every coordinate `idx j` is sensitive for `f` at `x0`. -/
def SensitiveCoords {N b : Nat} (f : (Fin N -> Bool) -> Bool) (x0 : Fin N -> Bool)
    (idx : Fin b -> Fin N) : Prop :=
  ∀ j : Fin b, f (flipBit x0 (idx j)) ≠ f x0

/-- Induced collapsed `b`-variable Boolean function normalized so `g 0^b = false`. -/
def blockCollapsedFn {N b : Nat} (f : (Fin N -> Bool) -> Bool) (x0 : Fin N -> Bool)
    (B : Fin b -> Fin N -> Bool) (y : Fin b -> Bool) : Bool :=
  xor (f (collapseBlocks x0 B y)) (f x0)

theorem blockMask_zero {N b : Nat} (B : Fin b -> Fin N -> Bool) (k : Fin N) :
    blockMask B (fun _ => false) k = false := by
  simp [blockMask]

theorem blockMask_unit {N b : Nat} (B : Fin b -> Fin N -> Bool) (j : Fin b) (k : Fin N) :
    blockMask B (unitVec b j) k = B j k := by
  simp only [blockMask, unitVec]
  cases hB : B j k with
  | true =>
    rw [List.any_eq_true]
    exact ⟨j, List.mem_finRange j, by simp [hB]⟩
  | false =>
    cases h : (List.finRange b).any (fun i => decide (i = j) && B i k)
    · rfl
    · rw [List.any_eq_true] at h
      rcases h with ⟨i, _, hi⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with ⟨rfl, hBi⟩
      rw [hB] at hBi; contradiction

theorem blockMask_eq_find {N b : Nat} (B : Fin b -> Fin N -> Bool) (hdisj : DisjointBlocks B)
    (y : Fin b -> Bool) (k : Fin N) :
    blockMask B y k =
      match (List.finRange b).find? (fun j => B j k) with
      | none => false
      | some j0 => y j0 := by
  cases hfind : (List.finRange b).find? (fun j => B j k) with
  | none =>
    cases h : blockMask B y k
    · rfl
    · unfold blockMask at h
      rw [List.any_eq_true] at h
      rcases h with ⟨j, hj, hcond⟩
      simp only [Bool.and_eq_true] at hcond
      have hnone := List.find?_eq_none.mp hfind j hj
      rw [hcond.2] at hnone; contradiction
  | some j0 =>
    dsimp only
    have hj0 : B j0 k = true := List.find?_some (p := fun j => B j k) hfind
    cases hy : y j0 with
    | true =>
      unfold blockMask
      rw [List.any_eq_true]
      exact ⟨j0, List.mem_finRange j0, by simp [hy, hj0]⟩
    | false =>
      cases h : blockMask B y k
      · rfl
      · unfold blockMask at h
        rw [List.any_eq_true] at h
        rcases h with ⟨j, _, hcond⟩
        simp only [Bool.and_eq_true] at hcond
        have heq : j = j0 := hdisj j j0 k hcond.2 hj0
        subst heq
        rw [hy] at hcond
        exact absurd hcond.1 (by decide)

/-- Theorem A (Core): Collapsing `b` pairwise disjoint sensitive blocks of a degree <= d
    Boolean function produces a `b`-variable Boolean function of degree <= d with
    sensitivity `b` at `0^b`. -/
theorem block_collapse_preserves_deg {N b d : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (B : Fin b -> Fin N -> Bool)
    (hf : BoolHasDegLe d f) (hdisj : DisjointBlocks B) :
    BoolHasDegLe d (blockCollapsedFn f x0 B) := by
  let phi : Fin N -> SubstVal b := fun k =>
    match (List.finRange b).find? (fun j => B j k) with
    | none => if x0 k then .constTrue else .constFalse
    | some j0 => if x0 k then .negVar j0 else .var j0
  have hsub : BoolHasDegLe d (fun y => f (fun k => evalSubstVal (phi k) y)) :=
    hasDegLe_subst phi hf
  have hcongr : BoolHasDegLe d (fun y => f (collapseBlocks x0 B y)) :=
    hasDegLe_congr hsub (fun y => by
      apply congrArg boolToInt
      apply congrArg f
      funext k
      simp only [collapseBlocks, phi, blockMask_eq_find B hdisj y k]
      cases (List.finRange b).find? (fun j => B j k) with
      | none => cases x0 k <;> simp [evalSubstVal]
      | some j0 => cases x0 k <;> cases y j0 <;> simp [evalSubstVal])
  exact hasDegLe_xor_const (f x0) hcongr

theorem blockCollapsedFn_zero {N b : Nat} (f : (Fin N -> Bool) -> Bool)
    (x0 : Fin N -> Bool) (B : Fin b -> Fin N -> Bool) :
    blockCollapsedFn f x0 B (fun _ => false) = false := by
  have heq : collapseBlocks x0 B (fun _ => false) = x0 := by
    funext k; simp [collapseBlocks, blockMask_zero]
  simp [blockCollapsedFn, heq]

theorem blockCollapsedFn_unit_eq_true {N b : Nat} {f : (Fin N -> Bool) -> Bool}
    {x0 : Fin N -> Bool} {B : Fin b -> Fin N -> Bool}
    (hsens : SensitiveBlocks f x0 B) (j : Fin b) :
    blockCollapsedFn f x0 B (unitVec b j) = true := by
  have heq : collapseBlocks x0 B (unitVec b j) = flipBlock x0 (B j) := by
    funext k; simp [collapseBlocks, flipBlock, blockMask_unit]
  simp only [blockCollapsedFn, heq]
  have hne := hsens j
  cases h1 : f (flipBlock x0 (B j)) <;> cases h2 : f x0 <;> simp_all

/-- Theorem A (Block-Collapse Equality):
    For EVERY degree `d` and threshold `b`, attaining block sensitivity >= b
    is exactly equivalent to attaining sensitivity >= b among degree <= d Boolean functions. -/
theorem block_sensitivity_eq_sensitivity_max (d b : Nat) :
    (∃ (N : Nat) (f : (Fin N -> Bool) -> Bool) (x0 : Fin N -> Bool) (B : Fin b -> Fin N -> Bool),
      BoolHasDegLe d f ∧ DisjointBlocks B ∧ SensitiveBlocks f x0 B) ↔
    (∃ (M : Nat) (g : (Fin M -> Bool) -> Bool) (y0 : Fin M -> Bool) (idx : Fin b -> Fin M),
      BoolHasDegLe d g ∧ Function.Injective idx ∧ SensitiveCoords g y0 idx) := by
  constructor
  · rintro ⟨N, f, x0, B, hf, hdisj, hsens⟩
    refine ⟨b, blockCollapsedFn f x0 B, fun _ => false, id,
      block_collapse_preserves_deg x0 B hf hdisj, Function.injective_id, ?_⟩
    intro j
    have hflip : flipBit (fun _ : Fin b => false) j = unitVec b j := by
      funext k
      by_cases hkj : k = j
      · rw [hkj]; simp [flipBit, unitVec]
      · simp [flipBit, unitVec, hkj]
    dsimp only [id]
    rw [hflip, blockCollapsedFn_unit_eq_true hsens j, blockCollapsedFn_zero]
    decide
  · rintro ⟨M, g, y0, idx, hg, hinj, hsens⟩
    let B : Fin b -> Fin M -> Bool := fun j k => decide (idx j = k)
    refine ⟨M, g, y0, B, hg, ?_, ?_⟩
    · intro i j k hi hj
      simp only [B, decide_eq_true_eq] at hi hj
      exact hinj (hi.trans hj.symm)
    · intro j
      have hflip : flipBlock y0 (B j) = flipBit y0 (idx j) := by
        funext k
        simp only [flipBlock, flipBit, B]
        by_cases hkj : k = idx j
        · rw [hkj]; cases y0 (idx j) <;> simp
        · have hne : idx j ≠ k := Ne.symm hkj
          simp [hkj, hne]
      rw [hflip]
      exact hsens j

/-- Exact 7-variable cubic level-sum identity: `10*S0 - 4*S1 + S2 - S6 + 4*S7 = 0`. -/
theorem deg3_level_id_7 {g : (Fin 7 -> Bool) -> Int} (hg : HasDegLe 3 g) :
    10 * sumLevel 7 0 g - 4 * sumLevel 7 1 g + sumLevel 7 2 g - sumLevel 7 6 g +
    4 * sumLevel 7 7 g = 0 := by
  have h := sumLevel_lincomb_zero 7 3 [(10, 0), (-4, 1), (1, 2), (-1, 6), (4, 7)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hg
  simp only [evalLevelLinComb] at h
  omega

/-- Core `B_3 <= 6` theorem: no degree <= 3 Boolean function on 7 variables satisfies
    `g 0^7 = false` and `g e_i = true` for all `i : Fin 7`. -/
theorem deg3_no_sensitivity_7_core {g : (Fin 7 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g) (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ i : Fin 7, g (unitVec 7 i) = true) : False := by
  let G : (Fin 7 -> Bool) -> Int := fun x => boolToInt (g x)
  have hid := deg3_level_id_7 hg
  have hS0 : sumLevel 7 0 G = 0 := by
    rw [sumLevel_zero_eq_eval]; simp [G, hg0, boolToInt]
  have hS1 : sumLevel 7 1 G = 7 := by
    have h := sumLevel_one_eq_of_eq 7 G 1 (fun i => by simp [G, hg1 i, boolToInt])
    omega
  have hS2 : sumLevel 7 2 G <= 21 := by
    have h := sumLevel_le_binom 7 2 G (fun x _ => by dsimp only [G]; cases g x <;> simp [boolToInt])
    exact h
  have hS6 : 0 <= sumLevel 7 6 G :=
    sumLevel_nonneg 7 6 G (fun x _ => by dsimp only [G]; cases g x <;> simp [boolToInt])
  have hS7 : sumLevel 7 7 G <= 1 := by
    have h := sumLevel_le_binom 7 7 G (fun x _ => by dsimp only [G]; cases g x <;> simp [boolToInt])
    exact h
  change 10 * sumLevel 7 0 G - 4 * sumLevel 7 1 G + sumLevel 7 2 G - sumLevel 7 6 G +
    4 * sumLevel 7 7 G = 0 at hid
  omega

/-- For ALL `N : Nat`, no degree <= 3 Boolean function has sensitivity >= 7. -/
theorem deg3_no_sensitivity_7 {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (idx : Fin 7 -> Fin N)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hsens : SensitiveCoords f x0 idx) : False := by
  let B : Fin 7 -> Fin N -> Bool := fun j k => decide (idx j = k)
  have hdisj : DisjointBlocks B := by
    intro i j k hi hj
    simp only [B, decide_eq_true_eq] at hi hj
    exact hinj (hi.trans hj.symm)
  have hsb : SensitiveBlocks f x0 B := by
    intro j
    have hflip : flipBlock x0 (B j) = flipBit x0 (idx j) := by
      funext k
      simp only [flipBlock, flipBit, B]
      by_cases hkj : k = idx j
      · rw [hkj]; cases x0 (idx j) <;> simp
      · have hne : idx j ≠ k := Ne.symm hkj
        simp [hkj, hne]
    rw [hflip]; exact hsens j
  exact deg3_no_sensitivity_7_core
    (block_collapse_preserves_deg x0 B hf hdisj)
    (blockCollapsedFn_zero f x0 B)
    (blockCollapsedFn_unit_eq_true hsb)

/-- For ALL `N : Nat`, no degree <= 3 Boolean function has block sensitivity >= 7. -/
theorem deg3_no_block_sensitivity_7 {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (B : Fin 7 -> Fin N -> Bool)
    (hf : BoolHasDegLe 3 f) (hdisj : DisjointBlocks B)
    (hsens : SensitiveBlocks f x0 B) : False :=
  deg3_no_sensitivity_7_core
    (block_collapse_preserves_deg x0 B hf hdisj)
    (blockCollapsedFn_zero f x0 B)
    (blockCollapsedFn_unit_eq_true hsens)

/-! ## Section 6: Theorem B (Sensitivity-6 Isolation for ALL `N : Nat`) -/

/-- First 6-variable cubic level-sum identity: `15*S0 - 8*S1 + 3*S2 - S4 + 3*S6 = 0`. -/
theorem deg3_level_id_6a {g : (Fin 6 -> Bool) -> Int} (hg : HasDegLe 3 g) :
    15 * sumLevel 6 0 g - 8 * sumLevel 6 1 g + 3 * sumLevel 6 2 g -
    sumLevel 6 4 g + 3 * sumLevel 6 6 g = 0 := by
  have h := sumLevel_lincomb_zero 6 3 [(15, 0), (-8, 1), (3, 2), (-1, 4), (3, 6)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hg
  simp only [evalLevelLinComb] at h
  omega

/-- Second 6-variable cubic level-sum identity: `9*S0 - 5*S1 + 2*S2 - S4 + S5 = 0`. -/
theorem deg3_level_id_6b {g : (Fin 6 -> Bool) -> Int} (hg : HasDegLe 3 g) :
    9 * sumLevel 6 0 g - 5 * sumLevel 6 1 g + 2 * sumLevel 6 2 g -
    sumLevel 6 4 g + sumLevel 6 5 g = 0 := by
  have h := sumLevel_lincomb_zero 6 3 [(9, 0), (-5, 1), (2, 2), (-1, 4), (1, 5)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    hg
  simp only [evalLevelLinComb] at h
  omega

/-- First 6-variable quadratic level-sum identity: `5*T0 - T2 + T4 - 5*T6 = 0`. -/
theorem deg2_level_id_6a {h : (Fin 6 -> Bool) -> Int} (hh : HasDegLe 2 h) :
    5 * sumLevel 6 0 h - sumLevel 6 2 h + sumLevel 6 4 h - 5 * sumLevel 6 6 h = 0 := by
  have hid := sumLevel_lincomb_zero 6 2 [(5, 0), (-1, 2), (1, 4), (-5, 6)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega)
    hh
  simp only [evalLevelLinComb] at hid
  omega

/-- Second 6-variable quadratic level-sum identity: `-45*T0 + 20*T1 - 6*T2 + T4 = 0`. -/
theorem deg2_level_id_6b {h : (Fin 6 -> Bool) -> Int} (hh : HasDegLe 2 h) :
    -45 * sumLevel 6 0 h + 20 * sumLevel 6 1 h - 6 * sumLevel 6 2 h + sumLevel 6 4 h = 0 := by
  have hid := sumLevel_lincomb_zero 6 2 [(-45, 0), (20, 1), (-6, 2), (1, 4)]
    (fun w hw => by
      match w with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega)
    hh
  simp only [evalLevelLinComb] at hid
  omega

/-- Theorem B, Step 1 (`n = 7` Core):
    If `g : (Fin 7 -> Bool) -> Bool` has real degree <= 3, `g 0^7 = false`, and
    `g e_0 = ... = g e_5 = true`, then coordinate 6 is completely irrelevant in `g`. -/
theorem deg3_isolation_n7 {g : (Fin 7 -> Bool) -> Bool}
    (hg : BoolHasDegLe 3 g) (hg0 : g (fun _ => false) = false)
    (hg1 : ∀ j : Fin 6, g (unitVec 7 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true) :
    ∀ u : Fin 6 -> Bool, g (snocVec u true) = g (snocVec u false) := by
  -- First prove g (e_6) = false by B_3 <= 6
  have hge6 : g (unitVec 7 ⟨6, by decide⟩) = false := by
    cases h6 : g (unitVec 7 ⟨6, by decide⟩) with
    | false => rfl
    | true =>
      exfalso
      apply deg3_no_sensitivity_7_core hg hg0
      intro i
      by_cases hlt : i.val < 6
      · exact hg1 ⟨i.val, hlt⟩
      · have hi := i.isLt
        have heq : i = ⟨6, by decide⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact h6
  -- Define f0(u) = g(u, 0) (deg <= 3) and h(u) = g(u, 1) - g(u, 0) (deg <= 2)
  let f0 : (Fin 6 -> Bool) -> Int := fun u => boolToInt (g (snocVec u false))
  let h : (Fin 6 -> Bool) -> Int := fun u => boolToInt (g (snocVec u true)) - f0 u
  have hf0_deg : HasDegLe 3 f0 := by
    let phi : Fin 7 -> SubstVal 6 := fun i =>
      if hi : i.val < 6 then .var ⟨i.val, hi⟩ else .constFalse
    have hsub := hasDegLe_subst phi hg
    exact hasDegLe_congr hsub (fun u => by
      apply congrArg boolToInt
      apply congrArg g
      funext i; simp only [phi, snocVec]
      split <;> rfl)
  have hh_deg : HasDegLe 2 h := hasDegLe_diff_last hg
  -- Exact level sums of f0
  have hf0_0 : f0 (fun _ => false) = 0 := by
    have heq : snocVec (fun _ : Fin 6 => false) false = fun _ => false := by
      funext i; simp only [snocVec]; split <;> rfl
    simp [f0, heq, hg0, boolToInt]
  have hf0_1 : ∀ j : Fin 6, f0 (unitVec 6 j) = 1 := by
    intro j
    have heq : snocVec (unitVec 6 j) false = unitVec 7 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
      funext i
      simp only [snocVec, unitVec]
      split
      · rename_i hi
        by_cases hval : i.val = j.val
        · have h1 : (⟨i.val, hi⟩ : Fin 6) = j := Fin.ext hval
          have h2 : i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hval
          simp [h1, h2]
        · have h1 : (⟨i.val, hi⟩ : Fin 6) ≠ j := fun h => hval (congrArg Fin.val h)
          have h2 : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => hval (congrArg Fin.val h)
          simp [h1, h2]
      · rename_i hi
        have hne : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => by
          have : i.val = j.val := congrArg Fin.val h
          omega
        simp [hne]
    simp [f0, heq, hg1 j, boolToInt]
  have hS0 : sumLevel 6 0 f0 = 0 := by rw [sumLevel_zero_eq_eval]; exact hf0_0
  have hS1 : sumLevel 6 1 f0 = 6 := by
    have := sumLevel_one_eq_of_eq 6 f0 1 hf0_1; omega
  have hS2_le : sumLevel 6 2 f0 <= 15 :=
    sumLevel_le_binom 6 2 f0 (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt])
  have hS4_ge : 0 <= sumLevel 6 4 f0 :=
    sumLevel_nonneg 6 4 f0 (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt])
  have hS6_le : sumLevel 6 6 f0 <= 1 :=
    sumLevel_le_binom 6 6 f0 (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt])
  have hid1 := deg3_level_id_6a hf0_deg
  have hS2 : sumLevel 6 2 f0 = 15 := by omega
  have hS4 : sumLevel 6 4 f0 = 0 := by omega
  have hS6 : sumLevel 6 6 f0 = 1 := by omega
  -- Pointwise values of f0 on weights 1, 2, 4, 6
  have hf0_w1 : ∀ u, weight 6 u = 1 -> f0 u = 1 :=
    eq_one_of_sumLevel_eq_binom 6 1 f0
      (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt]) hS1
  have hf0_w2 : ∀ u, weight 6 u = 2 -> f0 u = 1 :=
    eq_one_of_sumLevel_eq_binom 6 2 f0
      (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt]) hS2
  have hf0_w4 : ∀ u, weight 6 u = 4 -> f0 u = 0 :=
    eq_zero_of_sumLevel_zero_nonneg 6 4 f0
      (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt]) hS4
  have hf0_w6 : ∀ u, weight 6 u = 6 -> f0 u = 1 :=
    eq_one_of_sumLevel_eq_binom 6 6 f0
      (fun u _ => by dsimp only [f0]; cases g (snocVec u false) <;> simp [boolToInt]) hS6
  -- Sign constraints on h(u) = g(u, 1) - f0(u)
  have hh_0 : h (fun _ => false) = 0 := by
    have heq1 : snocVec (fun _ : Fin 6 => false) true = unitVec 7 ⟨6, by decide⟩ := by
      funext i; simp only [snocVec, unitVec]
      split
      · rename_i hi
        have hne : i ≠ ⟨6, by decide⟩ := fun h => by
          have hv : i.val = (⟨6, by decide⟩ : Fin 7).val := congrArg Fin.val h
          dsimp at hv; omega
        simp; exact hne
      · rename_i hi
        have hilt := i.isLt
        have heq : i = ⟨6, by decide⟩ := Fin.ext (by dsimp; omega)
        simp [heq]
    simp only [h, heq1, hge6, hf0_0, boolToInt]; rfl
  have hh_w1_np : ∀ u, weight 6 u = 1 -> h u <= 0 := by
    intro u hu; dsimp only [h]; rw [hf0_w1 u hu]
    cases g (snocVec u true) <;> simp [boolToInt]
  have hh_w2_np : ∀ u, weight 6 u = 2 -> h u <= 0 := by
    intro u hu; dsimp only [h]; rw [hf0_w2 u hu]
    cases g (snocVec u true) <;> simp [boolToInt]
  have hh_w4_nn : ∀ u, weight 6 u = 4 -> 0 <= h u := by
    intro u hu; dsimp only [h]; rw [hf0_w4 u hu]
    cases g (snocVec u true) <;> simp [boolToInt]
  have hh_w6_np : ∀ u, weight 6 u = 6 -> h u <= 0 := by
    intro u hu; dsimp only [h]; rw [hf0_w6 u hu]
    cases g (snocVec u true) <;> simp [boolToInt]
  -- Apply quadratic identities to h
  have hT0 : sumLevel 6 0 h = 0 := by rw [sumLevel_zero_eq_eval]; exact hh_0
  have hT2_np : sumLevel 6 2 h <= 0 := sumLevel_nonpos 6 2 h hh_w2_np
  have hT4_nn : 0 <= sumLevel 6 4 h := sumLevel_nonneg 6 4 h hh_w4_nn
  have hT6_np : sumLevel 6 6 h <= 0 := sumLevel_nonpos 6 6 h hh_w6_np
  have hq1 := deg2_level_id_6a hh_deg
  have hT2 : sumLevel 6 2 h = 0 := by omega
  have hT4 : sumLevel 6 4 h = 0 := by omega
  have hq2 := deg2_level_id_6b hh_deg
  have hT1 : sumLevel 6 1 h = 0 := by omega
  -- Extract h(u) = 0 on all weights <= 2
  have hh_w1 : ∀ u, weight 6 u = 1 -> h u = 0 :=
    eq_zero_of_sumLevel_zero_nonpos 6 1 h hh_w1_np hT1
  have hh_w2 : ∀ u, weight 6 u = 2 -> h u = 0 :=
    eq_zero_of_sumLevel_zero_nonpos 6 2 h hh_w2_np hT2
  have hh_w0 : ∀ u, weight 6 u = 0 -> h u = 0 := by
    intro u hu
    rw [weight_eq_zero_imp u hu]
    exact hh_0
  have hh_le2 : ∀ u, weight 6 u <= 2 -> h u = 0 := by
    intro u hu
    match hw : weight 6 u with
    | 0 => exact hh_w0 u hw
    | 1 => exact hh_w1 u hw
    | 2 => exact hh_w2 u hw
    | _ + 3 => omega
  -- By Möbius vanishing for degree <= 2, h ≡ 0
  have hh_all : ∀ u, h u = 0 := hasDegLe_two_eq_zero_of_weight_le_two hh_deg hh_le2
  intro u
  have hu := hh_all u
  simp only [h, f0] at hu
  cases h1 : g (snocVec u true) <;> cases h2 : g (snocVec u false) <;> simp_all [boolToInt]

/-- Restrict an `N`-bit input `x` to the 6 coordinates in `range idx`, zeroing all others. -/
def restrictTo6 {N : Nat} (idx : Fin 6 -> Fin N) (x : Fin N -> Bool) : Fin N -> Bool :=
  fun k =>
    match (List.finRange 6).find? (fun j => decide (idx j = k)) with
    | none => false
    | some j => x (idx j)

/-- Theorem B (All-`N` Core — Normalized at `0^N`):
    If `f : (Fin N -> Bool) -> Bool` has real degree <= 3, `f 0^N = false`, and
    `f e_{idx j} = true` for 6 distinct coordinates `idx : Fin 6 -> Fin N`,
    then `f x = f (restrictTo6 idx x)` for EVERY `x : Fin N -> Bool`. -/
theorem deg3_sensitivity6_restrict_zero {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (idx : Fin 6 -> Fin N)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hf0 : f (fun _ => false) = false)
    (hf1 : ∀ j : Fin 6, f (unitVec N (idx j)) = true)
    (x : Fin N -> Bool) :
    f x = f (restrictTo6 idx x) := by
  -- Collapse all outside true coordinates of `x` into a 7th variable `u 6`!
  let phi : Fin N -> SubstVal 7 := fun k =>
    match (List.finRange 6).find? (fun j => decide (idx j = k)) with
    | some j => .var ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    | none => if x k then .var ⟨6, by decide⟩ else .constFalse
  let g : (Fin 7 -> Bool) -> Bool := fun u => f (fun k => evalSubstVal (phi k) u)
  have hg_deg : BoolHasDegLe 3 g := hasDegLe_subst phi hf
  have hg0 : g (fun _ => false) = false := by
    have heq : (fun k => evalSubstVal (phi k) (fun _ => false)) = fun _ => false := by
      funext k; simp only [phi]
      cases (List.finRange 6).find? (fun j => decide (idx j = k)) with
      | some j => rfl
      | none => cases x k <;> rfl
    simp [g, heq, hf0]
  have hg1 : ∀ j : Fin 6, g (unitVec 7 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true := by
    intro j
    have heq : (fun k => evalSubstVal (phi k) (unitVec 7 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
        unitVec N (idx j) := by
      funext k
      simp only [phi, unitVec]
      cases hfind : (List.finRange 6).find? (fun j' => decide (idx j' = k)) with
      | some j0 =>
        dsimp only
        have hj0 : idx j0 = k :=
          decide_eq_true_eq.mp (List.find?_some (p := fun j' => decide (idx j' = k)) hfind)
        simp only [evalSubstVal]
        by_cases hval : j0 = j
        · rw [hval] at hj0 ⊢
          simp [unitVec, hj0]
        · have hne1 : (⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ : Fin 7) ≠
              ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h =>
                hval (Fin.ext (congrArg (fun z : Fin 7 => z.val) h))
          have hne2 : k ≠ idx j := fun h => hval (hinj (hj0.trans h))
          simp [unitVec, hne1, hne2]
      | none =>
        dsimp only
        have hne : k ≠ idx j := fun h => by
          have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simp [h] at hnone
        have hne6 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => by
          have : (6 : Nat) = j.val := congrArg (fun z : Fin 7 => z.val) h
          omega
        cases hxk : x k
        · simp [hxk, evalSubstVal, unitVec, hne]
        · simp [hxk, evalSubstVal, unitVec, hne]; exact hne6
    simp [g, heq, hf1 j]
  -- Apply Step 1 (n = 7 core) to g at u = fun j => x (idx j)
  have hiso := deg3_isolation_n7 hg_deg hg0 hg1 (fun j => x (idx j))
  have htrue : (fun k => evalSubstVal (phi k) (snocVec (fun j => x (idx j)) true)) = x := by
    funext k
    simp only [phi]
    cases hfind : (List.finRange 6).find? (fun j => decide (idx j = k)) with
    | some j0 =>
      dsimp only
      have hj0 : idx j0 = k :=
        decide_eq_true_eq.mp (List.find?_some (p := fun j => decide (idx j = k)) hfind)
      simp [evalSubstVal, snocVec_cast, hj0]
    | none =>
      dsimp only
      cases hxk : x k
      · simp [hxk, evalSubstVal]
      · simp [hxk, evalSubstVal, snocVec]
        intro h; exact absurd h (by decide)
  have hfalse : (fun k => evalSubstVal (phi k) (snocVec (fun j => x (idx j)) false)) =
      restrictTo6 idx x := by
    funext k
    simp only [phi, restrictTo6]
    cases hfind : (List.finRange 6).find? (fun j => decide (idx j = k)) with
    | some j0 =>
      dsimp only
      simp [evalSubstVal, snocVec_cast]
    | none =>
      dsimp only
      cases hxk : x k
      · simp [hxk, evalSubstVal]
      · simp [hxk, evalSubstVal, snocVec]
        intro h; exact absurd h (by decide)
  simp only [g, htrue, hfalse] at hiso
  exact hiso

/-- Theorem B (Sensitivity-6 Isolation for ALL `N : Nat` and ALL base inputs `x0`):
    If `f : (Fin N -> Bool) -> Bool` has real degree <= 3 and sensitivity 6 at `x0`
    along distinct coordinates `idx : Fin 6 -> Fin N`, then `f` depends ONLY on
    those 6 coordinates: any two inputs agreeing on `idx 0..5` have the same value. -/
theorem deg3_sensitivity6_isolation {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (idx : Fin 6 -> Fin N)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hsens : SensitiveCoords f x0 idx) :
    ∀ x y : Fin N -> Bool, (∀ j : Fin 6, x (idx j) = y (idx j)) -> f x = f y := by
  let f' : (Fin N -> Bool) -> Bool := fun z => xor (f (fun k => xor (x0 k) (z k))) (f x0)
  have hf'_deg : BoolHasDegLe 3 f' := boolHasDegLe_recenter x0 hf
  have hf'_0 : f' (fun _ => false) = false := by
    have heq : (fun k => xor (x0 k) false) = x0 := by funext k; simp
    simp [f', heq]
  have hf'_1 : ∀ j : Fin 6, f' (unitVec N (idx j)) = true := by
    intro j
    have heq : (fun k => xor (x0 k) (unitVec N (idx j) k)) = flipBit x0 (idx j) := by
      funext k
      simp only [unitVec, flipBit]
      by_cases h : k = idx j
      · rw [h]; cases x0 (idx j) <;> simp
      · simp [h]
    simp only [f', heq]
    have hne := hsens j
    cases h1 : f (flipBit x0 (idx j)) <;> cases h2 : f x0 <;> simp_all
  intro x y hxy
  let zx : Fin N -> Bool := fun k => xor (x0 k) (x k)
  let zy : Fin N -> Bool := fun k => xor (x0 k) (y k)
  have hrx : f' zx = f' (restrictTo6 idx zx) :=
    deg3_sensitivity6_restrict_zero idx hf'_deg hinj hf'_0 hf'_1 zx
  have hry : f' zy = f' (restrictTo6 idx zy) :=
    deg3_sensitivity6_restrict_zero idx hf'_deg hinj hf'_0 hf'_1 zy
  have hreq : restrictTo6 idx zx = restrictTo6 idx zy := by
    funext k
    simp only [restrictTo6]
    cases (List.finRange 6).find? (fun j => decide (idx j = k)) with
    | none => rfl
    | some j => simp [zx, zy, hxy j]
  have hfeq : f' zx = f' zy := by rw [hrx, hry, hreq]
  have hinvx : (fun k => xor (x0 k) (zx k)) = x := by
    funext k; dsimp only [zx]; cases x0 k <;> cases x k <;> rfl
  have hinvy : (fun k => xor (x0 k) (zy k)) = y := by
    funext k; dsimp only [zy]; cases x0 k <;> cases y k <;> rfl
  simp only [f', hinvx, hinvy] at hfeq
  cases hfx : f x <;> cases hfy : f y <;> cases hf0 : f x0 <;> simp_all

/-- Coordinate `k` is relevant for `f` if flipping `k` changes `f` on some input. -/
def IsRelevant {N : Nat} (f : (Fin N -> Bool) -> Bool) (k : Fin N) : Prop :=
  ∃ x : Fin N -> Bool, f (flipBit x k) ≠ f x

/-- Corollary B.1: Every variable outside `range idx` is irrelevant (no 7th relevant variable!). -/
theorem deg3_sensitivity6_irrelevant {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (idx : Fin 6 -> Fin N)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hsens : SensitiveCoords f x0 idx) :
    ∀ k : Fin N, (∀ j : Fin 6, idx j ≠ k) -> ∀ x : Fin N -> Bool, f (flipBit x k) = f x := by
  intro k hout x
  apply deg3_sensitivity6_isolation x0 idx hf hinj hsens
  intro j
  simp [flipBit, hout j]

/-- Corollary B.2: Exact relevant variable set (`rel(f) = 6`): `IsRelevant f k ↔ k ∈ range idx`. -/
theorem deg3_sensitivity6_relevant_iff {N : Nat} {f : (Fin N -> Bool) -> Bool}
    (x0 : Fin N -> Bool) (idx : Fin 6 -> Fin N)
    (hf : BoolHasDegLe 3 f) (hinj : Function.Injective idx)
    (hsens : SensitiveCoords f x0 idx) (k : Fin N) :
    IsRelevant f k ↔ ∃ j : Fin 6, idx j = k := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hex : ∃ j : Fin 6, idx j = k
    · exact hex
    · exfalso
      have hout : ∀ j : Fin 6, idx j ≠ k := fun j h => hex ⟨j, h⟩
      exact hx (deg3_sensitivity6_irrelevant x0 idx hf hinj hsens k hout x)
  · rintro ⟨j, rfl⟩
    exact ⟨x0, hsens j⟩

/-- A list `S` of coordinates is a certificate for `f` at `x` if every input agreeing
    with `x` on `S` evaluates to `f x`. -/
def IsCertificate {N : Nat} (f : (Fin N -> Bool) -> Bool) (x : Fin N -> Bool)
    (S : List (Fin N)) : Prop :=
  ∀ y : Fin N -> Bool, (∀ i ∈ S, y i = x i) -> f y = f x


/-! ## Section 7: Theorem C — Exact Certificate Complexity Bound `C(f) <= 6` on `n = 8` -/

/-- Exact 4-variable cubic alternating level-sum identity:
    `S0 - S1 + S2 - S3 + S4 = 0` for every real degree <= 3 function on `{0,1}^4`. -/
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

/-- Concrete 4-bit vector constructor matching `sumLevel 4`'s recursion. -/
def vec4 (b0 b1 b2 b3 : Bool) : Fin 4 -> Bool :=
  consVec b0 (consVec b1 (consVec b2 (consVec b3 (fun i => Fin.elim0 i))))

/-- Exact expansion of the 4-variable alternating level sum into all 16 `vec4` points. -/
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

/-- If two distinct coordinates `a ≠ b` satisfy `f(e_a) = f(e_b) = f(e_a ∨ e_b) = false`
    (with `f(0^8) = false`), then leaving out `{a, b}` gives a size-6 certificate at `0^8`. -/
theorem cert_le_6_of_zero_pair {f : (Fin 8 -> Bool) -> Bool}
    (hf0 : f (fun _ => false) = false)
    {a b : Fin 8} (hab : a ≠ b)
    (hfa : f (unitVec 8 a) = false) (hfb : f (unitVec 8 b) = false)
    (hfab : f (pairVec 8 a b) = false) :
    ∃ S : List (Fin 8), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  let S := ((List.finRange 8).erase a).erase b
  have ha_mem : a ∈ List.finRange 8 := List.mem_finRange a
  have hb_mem1 : b ∈ (List.finRange 8).erase a :=
    (List.mem_erase_of_ne (Ne.symm hab)).mpr (List.mem_finRange b)
  have hlen1 : ((List.finRange 8).erase a).length = 7 := by
    rw [List.length_erase_of_mem ha_mem]; rfl
  have hlen2 : S.length = 6 := by
    have := List.length_erase_of_mem hb_mem1
    dsimp only [S]
    rw [hlen1] at this
    omega
  refine ⟨S, by omega, ?_⟩
  intro y hy
  have hy_out : ∀ k : Fin 8, k ≠ a -> k ≠ b -> y k = false := by
    intro k hka hkb
    have hk_mem : k ∈ S := by
      dsimp only [S]
      exact (List.mem_erase_of_ne hkb).mpr ((List.mem_erase_of_ne hka).mpr (List.mem_finRange k))
    exact hy k hk_mem
  rw [hf0]
  cases hya : y a with
  | false =>
    cases hyb : y b with
    | false =>
      have heq : y = fun _ => false := by
        funext k
        by_cases hka : k = a
        · rw [hka]; exact hya
        · by_cases hkb : k = b
          · rw [hkb]; exact hyb
          · exact hy_out k hka hkb
      rw [heq]; exact hf0
    | true =>
      have heq : y = unitVec 8 b := by
        funext k
        by_cases hkb : k = b
        · rw [hkb]; simp [unitVec, hyb]
        · by_cases hka : k = a
          · rw [hka]; simp [unitVec, hab, hya]
          · simp [unitVec, hkb, hy_out k hka hkb]
      rw [heq]; exact hfb
  | true =>
    cases hyb : y b with
    | false =>
      have heq : y = unitVec 8 a := by
        funext k
        by_cases hka : k = a
        · rw [hka]; simp [unitVec, hya]
        · by_cases hkb : k = b
          · rw [hkb]; simp [unitVec, Ne.symm hab, hyb]
          · simp [unitVec, hka, hy_out k hka hkb]
      rw [heq]; exact hfa
    | true =>
      have heq : y = pairVec 8 a b := by
        funext k
        by_cases hka : k = a
        · rw [hka]; simp [pairVec, hya]
        · by_cases hkb : k = b
          · rw [hkb]; simp [pairVec, hyb]
          · simp [pairVec, hka, hkb, hy_out k hka hkb]
      rw [heq]; exact hfab

/-- Case `|U| >= 4` refutation: if 4 distinct coordinates `u 0..3` are insensitive at `0^8`
    while every pair `{u i, u j}` evaluates to `true`, then `deg(f) <= 3` is impossible. -/
theorem deg3_n8_case_U_ge_4 {f : (Fin 8 -> Bool) -> Bool}
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false)
    (u : Fin 4 -> Fin 8) (hinj : Function.Injective u)
    (hu1 : ∀ j : Fin 4, f (unitVec 8 (u j)) = false)
    (hu2 : ∀ i j : Fin 4, i ≠ j -> f (pairVec 8 (u i) (u j)) = true) : False := by
  let phi : Fin 8 -> SubstVal 4 := fun k =>
    match (List.finRange 4).find? (fun j => decide (u j = k)) with
    | some j => .var j
    | none => .constFalse
  let r : (Fin 4 -> Bool) -> Int := fun v => boolToInt (f (fun k => evalSubstVal (phi k) v))
  have hr_deg : HasDegLe 3 r := hasDegLe_subst phi hf
  have hfind_u : ∀ j : Fin 4,
      (List.finRange 4).find? (fun j' => decide (u j' = u j)) = some j := by
    intro j
    cases hfind : (List.finRange 4).find? (fun j' => decide (u j' = u j)) with
    | none =>
      have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp at this
    | some j0 =>
      have hj0 : u j0 = u j :=
        decide_eq_true_eq.mp (List.find?_some (p := fun j' => decide (u j' = u j)) hfind)
      rw [hinj hj0]
  have hr_eval : ∀ v : Fin 4 -> Bool,
      (fun k => evalSubstVal (phi k) v) =
        fun k => match (List.finRange 4).find? (fun j => decide (u j = k)) with
                 | some j => v j
                 | none => false := by
    intro v; funext k; simp only [phi]
    cases (List.finRange 4).find? (fun j => decide (u j = k)) <;> rfl
  have hr0 : r (vec4 false false false false) = 0 := by
    have heq : (fun k => evalSubstVal (phi k) (vec4 false false false false)) = fun _ => false := by
      rw [hr_eval]; funext k
      cases (List.finRange 4).find? (fun j => decide (u j = k)) with
      | none => rfl
      | some j =>
        dsimp only
        match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
    simp [r, heq, hf0, boolToInt]
  have hr_unit : ∀ (v : Fin 4 -> Bool) (j : Fin 4), v = unitVec 4 j -> r v = 0 := by
    intro v j hv
    have heq : (fun k => evalSubstVal (phi k) v) = unitVec 8 (u j) := by
      rw [hr_eval, hv]; funext k
      cases hfind : (List.finRange 4).find? (fun j' => decide (u j' = k)) with
      | none =>
        have hne : k ≠ u j := fun h => by
          have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simp [h] at this
        simp [unitVec, hne]
      | some j0 =>
        have hj0 : u j0 = k :=
          decide_eq_true_eq.mp (List.find?_some (p := fun j' => decide (u j' = k)) hfind)
        by_cases hval : j0 = j
        · rw [hval] at hj0 ⊢; simp [unitVec, hj0]
        · have hne : k ≠ u j := fun h => hval (hinj (hj0.trans h))
          simp [unitVec, hval, hne]
    simp [r, heq, hu1 j, boolToInt]
  have hr_pair : ∀ (v : Fin 4 -> Bool) (i j : Fin 4), i ≠ j -> v = pairVec 4 i j -> r v = 1 := by
    intro v i j hij hv
    have heq : (fun k => evalSubstVal (phi k) v) = pairVec 8 (u i) (u j) := by
      rw [hr_eval, hv]; funext k
      cases hfind : (List.finRange 4).find? (fun j' => decide (u j' = k)) with
      | none =>
        have hni : k ≠ u i := fun h => by
          have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
          simp [h] at this
        have hnj : k ≠ u j := fun h => by
          have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simp [h] at this
        simp [pairVec, hni, hnj]
      | some j0 =>
        have hj0 : u j0 = k :=
          decide_eq_true_eq.mp (List.find?_some (p := fun j' => decide (u j' = k)) hfind)
        by_cases h1 : j0 = i
        · rw [h1] at hj0 ⊢; simp [pairVec, hj0]
        · by_cases h2 : j0 = j
          · rw [h2] at hj0 ⊢; simp [pairVec, hj0]
          · have hni : k ≠ u i := fun h => h1 (hinj (hj0.trans h))
            have hnj : k ≠ u j := fun h => h2 (hinj (hj0.trans h))
            simp [pairVec, h1, h2, hni, hnj]
    simp [r, heq, hu2 i j hij, boolToInt]
  have hw1_a : r (vec4 false false false true) = 0 :=
    hr_unit _ ⟨3, by decide⟩ (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw1_b : r (vec4 false false true false) = 0 :=
    hr_unit _ ⟨2, by decide⟩ (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw1_c : r (vec4 false true false false) = 0 :=
    hr_unit _ ⟨1, by decide⟩ (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw1_d : r (vec4 true false false false) = 0 :=
    hr_unit _ ⟨0, by decide⟩ (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_a : r (vec4 false false true true) = 1 :=
    hr_pair _ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_b : r (vec4 false true false true) = 1 :=
    hr_pair _ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_c : r (vec4 false true true false) = 1 :=
    hr_pair _ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_d : r (vec4 true false false true) = 1 :=
    hr_pair _ ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_e : r (vec4 true false true false) = 1 :=
    hr_pair _ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hw2_f : r (vec4 true true false false) = 1 :=
    hr_pair _ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      (by funext i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl)
  have hle1 : ∀ v, r v <= 1 := fun v => by dsimp only [r]; cases f _ <;> simp [boolToInt]
  have hge0 : ∀ v, 0 <= r v := fun v => by dsimp only [r]; cases f _ <;> simp [boolToInt]
  have h3a := hle1 (vec4 false true true true)
  have h3b := hle1 (vec4 true false true true)
  have h3c := hle1 (vec4 true true false true)
  have h3d := hle1 (vec4 true true true false)
  have h4 := hge0 (vec4 true true true true)
  have hid := deg3_alt_sum_4 hr_deg
  rw [sumLevel4_alt_expand] at hid
  omega

/-- Concrete 8-bit vector constructor for the `|S| = 5, |U| = 3` canonical refutation. -/
def vec8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 -> Bool :=
  fun i => match i with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
    | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7

/-- Case `|S| = 5, |U| = 3` canonical refutation:
    If `F : (Fin 8 -> Bool) -> Bool` has `deg <= 3`, `F 0^8 = false`,
    `F e_0 = ... = F e_4 = true`, and `F(e_5 ∨ e_6) = F(e_5 ∨ e_7) = F(e_6 ∨ e_7) = true`,
    then we obtain a contradiction via Theorem B (`deg3_isolation_n7`) on the 3 pair-collapses
    plus `deg3_alt_sum_4` on `(x_0, x_5, x_6, x_7)`. -/
theorem deg3_n8_case_S5_U3_canonical {F : (Fin 8 -> Bool) -> Bool}
    (hF : BoolHasDegLe 3 F)
    (hF0 : F (fun _ => false) = false)
    (hS : ∀ j : Fin 5, F (unitVec 8 ⟨j.val, by omega⟩) = true)
    (h56 : F (pairVec 8 ⟨5, by decide⟩ ⟨6, by decide⟩) = true)
    (h57 : F (pairVec 8 ⟨5, by decide⟩ ⟨7, by decide⟩) = true)
    (h67 : F (pairVec 8 ⟨6, by decide⟩ ⟨7, by decide⟩) = true) : False := by
  -- Helper: collapse pair `(p, q)` among `{5, 6, 7}` into variable 5, remaining one into variable 6
  let phi56 : Fin 8 -> SubstVal 7 := fun i =>
    match i with
    | ⟨0, _⟩ => .var ⟨0, by decide⟩ | ⟨1, _⟩ => .var ⟨1, by decide⟩
    | ⟨2, _⟩ => .var ⟨2, by decide⟩ | ⟨3, _⟩ => .var ⟨3, by decide⟩
    | ⟨4, _⟩ => .var ⟨4, by decide⟩ | ⟨5, _⟩ => .var ⟨5, by decide⟩
    | ⟨6, _⟩ => .var ⟨5, by decide⟩ | ⟨7, _⟩ => .var ⟨6, by decide⟩
  let phi57 : Fin 8 -> SubstVal 7 := fun i =>
    match i with
    | ⟨0, _⟩ => .var ⟨0, by decide⟩ | ⟨1, _⟩ => .var ⟨1, by decide⟩
    | ⟨2, _⟩ => .var ⟨2, by decide⟩ | ⟨3, _⟩ => .var ⟨3, by decide⟩
    | ⟨4, _⟩ => .var ⟨4, by decide⟩ | ⟨5, _⟩ => .var ⟨5, by decide⟩
    | ⟨6, _⟩ => .var ⟨6, by decide⟩ | ⟨7, _⟩ => .var ⟨5, by decide⟩
  let phi67 : Fin 8 -> SubstVal 7 := fun i =>
    match i with
    | ⟨0, _⟩ => .var ⟨0, by decide⟩ | ⟨1, _⟩ => .var ⟨1, by decide⟩
    | ⟨2, _⟩ => .var ⟨2, by decide⟩ | ⟨3, _⟩ => .var ⟨3, by decide⟩
    | ⟨4, _⟩ => .var ⟨4, by decide⟩ | ⟨5, _⟩ => .var ⟨6, by decide⟩
    | ⟨6, _⟩ => .var ⟨5, by decide⟩ | ⟨7, _⟩ => .var ⟨5, by decide⟩
  let H56 : (Fin 7 -> Bool) -> Bool := fun v => F (fun k => evalSubstVal (phi56 k) v)
  let H57 : (Fin 7 -> Bool) -> Bool := fun v => F (fun k => evalSubstVal (phi57 k) v)
  let H67 : (Fin 7 -> Bool) -> Bool := fun v => F (fun k => evalSubstVal (phi67 k) v)
  have hH56_iso : ∀ u : Fin 6 -> Bool, H56 (snocVec u true) = H56 (snocVec u false) := by
    apply deg3_isolation_n7 (hasDegLe_subst phi56 hF)
    · have heq : (fun k => evalSubstVal (phi56 k) (fun _ => false)) = fun _ => false := by
        funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
      simp [H56, heq, hF0]
    · intro j
      match j with
      | ⟨0, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨0, by decide⟩)) = unitVec 8 ⟨0, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact hS ⟨0, by decide⟩
      | ⟨1, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨1, by decide⟩)) = unitVec 8 ⟨1, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact hS ⟨1, by decide⟩
      | ⟨2, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨2, by decide⟩)) = unitVec 8 ⟨2, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact hS ⟨2, by decide⟩
      | ⟨3, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨3, by decide⟩)) = unitVec 8 ⟨3, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact hS ⟨3, by decide⟩
      | ⟨4, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨4, by decide⟩)) = unitVec 8 ⟨4, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact hS ⟨4, by decide⟩
      | ⟨5, _⟩ =>
        have heq : (fun k => evalSubstVal (phi56 k) (unitVec 7 ⟨5, by decide⟩)) =
            pairVec 8 ⟨5, by decide⟩ ⟨6, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H56]; rw [heq]; exact h56
  have hH57_iso : ∀ u : Fin 6 -> Bool, H57 (snocVec u true) = H57 (snocVec u false) := by
    apply deg3_isolation_n7 (hasDegLe_subst phi57 hF)
    · have heq : (fun k => evalSubstVal (phi57 k) (fun _ => false)) = fun _ => false := by
        funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
      simp [H57, heq, hF0]
    · intro j
      match j with
      | ⟨0, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨0, by decide⟩)) = unitVec 8 ⟨0, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact hS ⟨0, by decide⟩
      | ⟨1, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨1, by decide⟩)) = unitVec 8 ⟨1, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact hS ⟨1, by decide⟩
      | ⟨2, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨2, by decide⟩)) = unitVec 8 ⟨2, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact hS ⟨2, by decide⟩
      | ⟨3, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨3, by decide⟩)) = unitVec 8 ⟨3, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact hS ⟨3, by decide⟩
      | ⟨4, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨4, by decide⟩)) = unitVec 8 ⟨4, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact hS ⟨4, by decide⟩
      | ⟨5, _⟩ =>
        have heq : (fun k => evalSubstVal (phi57 k) (unitVec 7 ⟨5, by decide⟩)) =
            pairVec 8 ⟨5, by decide⟩ ⟨7, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H57]; rw [heq]; exact h57
  have hH67_iso : ∀ u : Fin 6 -> Bool, H67 (snocVec u true) = H67 (snocVec u false) := by
    apply deg3_isolation_n7 (hasDegLe_subst phi67 hF)
    · have heq : (fun k => evalSubstVal (phi67 k) (fun _ => false)) = fun _ => false := by
        funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
      simp [H67, heq, hF0]
    · intro j
      match j with
      | ⟨0, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨0, by decide⟩)) = unitVec 8 ⟨0, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact hS ⟨0, by decide⟩
      | ⟨1, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨1, by decide⟩)) = unitVec 8 ⟨1, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact hS ⟨1, by decide⟩
      | ⟨2, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨2, by decide⟩)) = unitVec 8 ⟨2, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact hS ⟨2, by decide⟩
      | ⟨3, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨3, by decide⟩)) = unitVec 8 ⟨3, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact hS ⟨3, by decide⟩
      | ⟨4, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨4, by decide⟩)) = unitVec 8 ⟨4, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact hS ⟨4, by decide⟩
      | ⟨5, _⟩ =>
        have heq : (fun k => evalSubstVal (phi67 k) (unitVec 7 ⟨5, by decide⟩)) =
            pairVec 8 ⟨6, by decide⟩ ⟨7, by decide⟩ := by
          funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
        dsimp only [H67]; rw [heq]; exact h67
  -- Extract the 6 symmetry equations at `(w, 0, 0, 0, 0, u0, u1, u2)`
  let mkU (w y : Bool) : Fin 6 -> Bool := fun i =>
    match i with
    | ⟨0, _⟩ => w | ⟨1, _⟩ => false | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false | ⟨4, _⟩ => false | ⟨5, _⟩ => y
  have eq56 : ∀ w y : Bool, F (vec8 w false false false false y y true) =
      F (vec8 w false false false false y y false) := by
    intro w y
    have h := hH56_iso (mkU w y)
    have h1 : (fun k => evalSubstVal (phi56 k) (snocVec (mkU w y) true)) =
        vec8 w false false false false y y true := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    have h2 : (fun k => evalSubstVal (phi56 k) (snocVec (mkU w y) false)) =
        vec8 w false false false false y y false := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    simpa only [H56, h1, h2] using h
  have eq57 : ∀ w y : Bool, F (vec8 w false false false false y true y) =
      F (vec8 w false false false false y false y) := by
    intro w y
    have h := hH57_iso (mkU w y)
    have h1 : (fun k => evalSubstVal (phi57 k) (snocVec (mkU w y) true)) =
        vec8 w false false false false y true y := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    have h2 : (fun k => evalSubstVal (phi57 k) (snocVec (mkU w y) false)) =
        vec8 w false false false false y false y := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    simpa only [H57, h1, h2] using h
  have eq67 : ∀ w y : Bool, F (vec8 w false false false false true y y) =
      F (vec8 w false false false false false y y) := by
    intro w y
    have h := hH67_iso (mkU w y)
    have h1 : (fun k => evalSubstVal (phi67 k) (snocVec (mkU w y) true)) =
        vec8 w false false false false true y y := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    have h2 : (fun k => evalSubstVal (phi67 k) (snocVec (mkU w y) false)) =
        vec8 w false false false false false y y := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    simpa only [H67, h1, h2] using h
  -- Restrict F to the 4 coordinates `(x_0, x_5, x_6, x_7)`
  let phi4 : Fin 8 -> SubstVal 4 := fun i =>
    match i with
    | ⟨0, _⟩ => .var ⟨0, by decide⟩
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => .constFalse
    | ⟨5, _⟩ => .var ⟨1, by decide⟩
    | ⟨6, _⟩ => .var ⟨2, by decide⟩
    | ⟨7, _⟩ => .var ⟨3, by decide⟩
  let r : (Fin 4 -> Bool) -> Int := fun z => boolToInt (F (fun k => evalSubstVal (phi4 k) z))
  have hr_deg : HasDegLe 3 r := hasDegLe_subst phi4 hF
  have hr_vec4 : ∀ b0 b1 b2 b3 : Bool,
      r (vec4 b0 b1 b2 b3) = boolToInt (F (vec8 b0 false false false false b1 b2 b3)) := by
    intro b0 b1 b2 b3
    have heq : (fun k => evalSubstVal (phi4 k) (vec4 b0 b1 b2 b3)) =
        vec8 b0 false false false false b1 b2 b3 := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    simp [r, heq]
  -- Evaluate all 16 points of r
  have hv_0000 : F (vec8 false false false false false false false false) = false := by
    have : vec8 false false false false false false false false = fun _ => false := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    rw [this]; exact hF0
  have hv_1000 : F (vec8 true false false false false false false false) = true := by
    have : vec8 true false false false false false false false = unitVec 8 ⟨0, by decide⟩ := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    rw [this]; exact hS ⟨0, by decide⟩
  have hv_0110 : F (vec8 false false false false false true true false) = true := by
    have : vec8 false false false false false true true false =
        pairVec 8 ⟨5, by decide⟩ ⟨6, by decide⟩ := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    rw [this]; exact h56
  have hv_0101 : F (vec8 false false false false false true false true) = true := by
    have : vec8 false false false false false true false true =
        pairVec 8 ⟨5, by decide⟩ ⟨7, by decide⟩ := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    rw [this]; exact h57
  have hv_0011 : F (vec8 false false false false false false true true) = true := by
    have : vec8 false false false false false false true true =
        pairVec 8 ⟨6, by decide⟩ ⟨7, by decide⟩ := by
      funext k; match k with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩ => rfl
    rw [this]; exact h67
  have hv_0001 : F (vec8 false false false false false false false true) = false := by
    rw [eq56 false false, hv_0000]
  have hv_0010 : F (vec8 false false false false false false true false) = false := by
    rw [eq57 false false, hv_0000]
  have hv_0100 : F (vec8 false false false false false true false false) = false := by
    rw [eq67 false false, hv_0000]
  have hv_0111 : F (vec8 false false false false false true true true) = true := by
    rw [eq56 false true, hv_0110]
  have hv_1001 : F (vec8 true false false false false false false true) = true := by
    rw [eq56 true false, hv_1000]
  have hv_1010 : F (vec8 true false false false false false true false) = true := by
    rw [eq57 true false, hv_1000]
  have hv_1100 : F (vec8 true false false false false true false false) = true := by
    rw [eq67 true false, hv_1000]
  have hv_1110 : F (vec8 true false false false false true true false) =
      F (vec8 true false false false false true true true) := (eq56 true true).symm
  have hv_1101 : F (vec8 true false false false false true false true) =
      F (vec8 true false false false false true true true) := (eq57 true true).symm
  have hv_1011 : F (vec8 true false false false false false true true) =
      F (vec8 true false false false false true true true) := (eq67 true true).symm
  -- Plug into the 4-variable cubic alternating sum: gives 4 - 2*b1 = 0, contradiction!
  have hid := deg3_alt_sum_4 hr_deg
  rw [sumLevel4_alt_expand] at hid
  simp only [hr_vec4, hv_0000, hv_0001, hv_0010, hv_0100, hv_1000,
    hv_0011, hv_0101, hv_0110, hv_1001, hv_1010, hv_1100,
    hv_0111, hv_1011, hv_1101, hv_1110] at hid
  cases hlast : F (vec8 true false false false false true true true) <;>
    simp [hlast, boolToInt] at hid

/-- Theorem C (Normalized at `0^8`): Every degree <= 3 Boolean function on `Fin 8`
    with `f 0^8 = false` admits a certificate of size <= 6 at `0^8`. -/
theorem deg3_cert_le_6_n8_zero (f : (Fin 8 -> Bool) -> Bool)
    (hf : BoolHasDegLe 3 f) (hf0 : f (fun _ => false) = false) :
    ∃ S : List (Fin 8), S.length <= 6 ∧ IsCertificate f (fun _ => false) S := by
  apply Classical.byContradiction
  intro hno
  -- Hence every distinct pair of insensitive coordinates evaluates to `true`
  have hpair_true : ∀ a b : Fin 8, a ≠ b ->
      f (unitVec 8 a) = false -> f (unitVec 8 b) = false -> f (pairVec 8 a b) = true := by
    intro a b hab hfa hfb
    cases hfab : f (pairVec 8 a b) with
    | true => rfl
    | false => exact absurd (cert_le_6_of_zero_pair hf0 hab hfa hfb hfab) hno
  -- Partition `Fin 8` into sensitive list `S_list` and insensitive list `U_list`
  let S_list := (List.finRange 8).filter (fun i => f (unitVec 8 i))
  let U_list := (List.finRange 8).filter (fun i => !(f (unitVec 8 i)))
  have hS_nd : S_list.Nodup := nodup_filter _ _ (List.nodup_finRange 8)
  have hU_nd : U_list.Nodup := nodup_filter _ _ (List.nodup_finRange 8)
  have hlen_sum : S_list.length + U_list.length = 8 := by
    have h := filter_compl_length (fun i : Fin 8 => f (unitVec 8 i)) (List.finRange 8)
    simpa using h
  have hS_true : ∀ i ∈ S_list, f (unitVec 8 i) = true := by
    intro i hi; exact (List.mem_filter.mp hi).2
  have hU_false : ∀ i ∈ U_list, f (unitVec 8 i) = false := by
    intro i hi
    have h := (List.mem_filter.mp hi).2
    cases hfi : f (unitVec 8 i) <;> simp [hfi] at h <;> rfl
  -- Exhaustive case split on `S_list.length`
  by_cases h7 : 7 <= S_list.length
  · -- Case 1: `|S| >= 7`, impossible by `B_3 <= 6`
    let idx : Fin 7 -> Fin 8 := fun j => S_list[j.val]'(by omega)
    have hinj : Function.Injective idx := by
      intro i j hij
      exact Fin.ext (nodup_getElem_inj S_list hS_nd (by omega) (by omega) hij)
    have hsens : SensitiveCoords f (fun _ => false) idx := by
      intro j
      have hflip : flipBit (fun _ : Fin 8 => false) (idx j) = unitVec 8 (idx j) := by
        funext k; by_cases h : k = idx j
        · rw [h]; simp [flipBit, unitVec]
        · simp [flipBit, unitVec, h]
      rw [hflip, hS_true _ (List.getElem_mem _), hf0]
      decide
    exact deg3_no_sensitivity_7 (fun _ => false) idx hf hinj hsens
  · by_cases h6 : S_list.length = 6
    · -- Case 2: `|S| = 6`, `|U| = 2`, impossible by Theorem B (`deg3_sensitivity6_restrict_zero`)
      have hU2 : U_list.length = 2 := by omega
      let idx : Fin 6 -> Fin 8 := fun j => S_list[j.val]'(by omega)
      have hinj : Function.Injective idx := by
        intro i j hij
        exact Fin.ext (nodup_getElem_inj S_list hS_nd (by omega) (by omega) hij)
      have hf1 : ∀ j : Fin 6, f (unitVec 8 (idx j)) = true :=
        fun j => hS_true _ (List.getElem_mem _)
      let a : Fin 8 := U_list[0]'(by omega)
      let b : Fin 8 := U_list[1]'(by omega)
      have hab : a ≠ b := fun h => by
        have := nodup_getElem_inj U_list hU_nd (by omega) (by omega) h
        omega
      have hfa : f (unitVec 8 a) = false := hU_false _ (List.getElem_mem _)
      have hfb : f (unitVec 8 b) = false := hU_false _ (List.getElem_mem _)
      have hfab : f (pairVec 8 a b) = true := hpair_true a b hab hfa hfb
      have hres := deg3_sensitivity6_restrict_zero idx hf hinj hf0 hf1 (pairVec 8 a b)
      have hrestr : restrictTo6 idx (pairVec 8 a b) = fun _ => false := by
        funext k
        simp only [restrictTo6]
        cases hfind : (List.finRange 6).find? (fun j => decide (idx j = k)) with
        | none => rfl
        | some j =>
          have hja : idx j ≠ a := fun h => by
            have ht := hf1 j; rw [h, hfa] at ht; contradiction
          have hjb : idx j ≠ b := fun h => by
            have ht := hf1 j; rw [h, hfb] at ht; contradiction
          simp [pairVec, hja, hjb]
      rw [hrestr, hf0, hfab] at hres
      contradiction
    · by_cases hU4 : 4 <= U_list.length
      · -- Case 3: `|U| >= 4`, impossible by 4-variable alternating sum
        let u : Fin 4 -> Fin 8 := fun j => U_list[j.val]'(by omega)
        have hinj : Function.Injective u := by
          intro i j hij
          exact Fin.ext (nodup_getElem_inj U_list hU_nd (by omega) (by omega) hij)
        have hu1 : ∀ j : Fin 4, f (unitVec 8 (u j)) = false :=
          fun j => hU_false _ (List.getElem_mem _)
        have hu2 : ∀ i j : Fin 4, i ≠ j -> f (pairVec 8 (u i) (u j)) = true :=
          fun i j hij => hpair_true (u i) (u j) (fun h => hij (hinj h)) (hu1 i) (hu1 j)
        exact deg3_n8_case_U_ge_4 hf hf0 u hinj hu1 hu2
      · -- Case 4: `|S| = 5`, `|U| = 3`, permute coordinates into canonical order and apply Case S5/U3
        have hS5 : S_list.length = 5 := by omega
        have hU3 : U_list.length = 3 := by omega
        let s : Fin 5 -> Fin 8 := fun j => S_list[j.val]'(by omega)
        let u : Fin 3 -> Fin 8 := fun j => U_list[j.val]'(by omega)
        have hs_inj : Function.Injective s := by
          intro i j hij
          exact Fin.ext (nodup_getElem_inj S_list hS_nd (by omega) (by omega) hij)
        have hu_inj : Function.Injective u := by
          intro i j hij
          exact Fin.ext (nodup_getElem_inj U_list hU_nd (by omega) (by omega) hij)
        have hs_true : ∀ j : Fin 5, f (unitVec 8 (s j)) = true :=
          fun j => hS_true _ (List.getElem_mem _)
        have hu_false : ∀ j : Fin 3, f (unitVec 8 (u j)) = false :=
          fun j => hU_false _ (List.getElem_mem _)
        have hdisj_su : ∀ (i : Fin 5) (j : Fin 3), s i ≠ u j := fun i j h => by
          have ht := hs_true i; rw [h, hu_false j] at ht; contradiction
        -- Build coordinate permutation sending original coordinate k to its canonical slot in Fin 8
        let phi : Fin 8 -> SubstVal 8 := fun k =>
          match (List.finRange 5).find? (fun j => decide (s j = k)) with
          | some j => .var ⟨j.val, by omega⟩
          | none =>
            match (List.finRange 3).find? (fun j => decide (u j = k)) with
            | some j => .var ⟨5 + j.val, by omega⟩
            | none => .constFalse
        let F : (Fin 8 -> Bool) -> Bool := fun x => f (fun k => evalSubstVal (phi k) x)
        have hF_deg : BoolHasDegLe 3 F := hasDegLe_subst phi hf
        have hF0 : F (fun _ => false) = false := by
          have heq : (fun k => evalSubstVal (phi k) (fun _ => false)) = fun _ => false := by
            funext k; simp only [phi]
            cases (List.finRange 5).find? (fun j => decide (s j = k)) with
            | some _ => rfl
            | none =>
              cases (List.finRange 3).find? (fun j => decide (u j = k)) <;> rfl
          simp [F, heq, hf0]
        have hfind_s_none_of_u : ∀ j : Fin 3,
            (List.finRange 5).find? (fun i => decide (s i = u j)) = none := by
          intro j
          rw [List.find?_eq_none]
          intro i _
          simp [hdisj_su i j]
        have hF_S : ∀ j : Fin 5, F (unitVec 8 ⟨j.val, by omega⟩) = true := by
          intro j
          have heq : (fun k => evalSubstVal (phi k) (unitVec 8 ⟨j.val, by omega⟩)) =
              unitVec 8 (s j) := by
            funext k; simp only [phi]
            cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
            | some i0 =>
              have hi0 : s i0 = k :=
                decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
              simp only [evalSubstVal, unitVec]
              by_cases hval : i0 = j
              · rw [hval] at hi0 ⊢; simp [hi0]
              · have hne1 : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨j.val, by omega⟩ := fun h =>
                  hval (Fin.ext (congrArg (fun z : Fin 8 => z.val) h))
                have hne2 : k ≠ s j := fun h => hval (hs_inj (hi0.trans h))
                simp [hne1, hne2]
            | none =>
              have hnk : k ≠ s j := fun h => by
                have := List.find?_eq_none.mp hfs j (List.mem_finRange j)
                simp [h] at this
              cases hfu : (List.finRange 3).find? (fun i => decide (u i = k)) with
              | some i0 =>
                have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 8) ≠ ⟨j.val, by omega⟩ := fun h => by
                  have hv : 5 + i0.val = j.val := congrArg (fun z : Fin 8 => z.val) h
                  omega
                simp [evalSubstVal, unitVec, hne1, hnk]
              | none =>
                simp [evalSubstVal, unitVec, hnk]
          simp [F, heq, hs_true j]
        have hF_pairU : ∀ (a b : Fin 3), a ≠ b ->
            F (pairVec 8 ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩) = true := by
          intro a b hab
          have heq : (fun k => evalSubstVal (phi k)
                (pairVec 8 ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩)) =
              pairVec 8 (u a) (u b) := by
            funext k; simp only [phi]
            cases hfs : (List.finRange 5).find? (fun i => decide (s i = k)) with
            | some i0 =>
              have hi0 : s i0 = k :=
                decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (s i = k)) hfs)
              have hne_a : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨5 + a.val, by omega⟩ := fun h => by
                have hv : i0.val = 5 + a.val := congrArg (fun z : Fin 8 => z.val) h; omega
              have hne_b : (⟨i0.val, by omega⟩ : Fin 8) ≠ ⟨5 + b.val, by omega⟩ := fun h => by
                have hv : i0.val = 5 + b.val := congrArg (fun z : Fin 8 => z.val) h; omega
              have hka : k ≠ u a := fun h => hdisj_su i0 a (hi0.trans h)
              have hkb : k ≠ u b := fun h => hdisj_su i0 b (hi0.trans h)
              simp [evalSubstVal, pairVec, hne_a, hne_b, hka, hkb]
            | none =>
              cases hfu : (List.finRange 3).find? (fun i => decide (u i = k)) with
              | some i0 =>
                have hi0 : u i0 = k :=
                  decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (u i = k)) hfu)
                simp only [evalSubstVal, pairVec]
                by_cases h1 : i0 = a
                · rw [h1] at hi0 ⊢; simp [hi0]
                · by_cases h2 : i0 = b
                  · rw [h2] at hi0 ⊢; simp [hi0]
                  · have hne1 : (⟨5 + i0.val, by omega⟩ : Fin 8) ≠ ⟨5 + a.val, by omega⟩ :=
                      fun h => by
                        have hv : 5 + i0.val = 5 + a.val := congrArg (fun z : Fin 8 => z.val) h
                        exact h1 (Fin.ext (by omega))
                    have hne2 : (⟨5 + i0.val, by omega⟩ : Fin 8) ≠ ⟨5 + b.val, by omega⟩ :=
                      fun h => by
                        have hv : 5 + i0.val = 5 + b.val := congrArg (fun z : Fin 8 => z.val) h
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
          have hne_u : u a ≠ u b := fun h => hab (hu_inj h)
          simp [F, heq, hpair_true (u a) (u b) hne_u (hu_false a) (hu_false b)]
        exact deg3_n8_case_S5_U3_canonical hF_deg hF0 hF_S
          (hF_pairU ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
          (hF_pairU ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
          (hF_pairU ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))

/-- Theorem C (Exact `n = 8` Certificate Bound — Zero Search!):
    For EVERY Boolean function `f : (Fin 8 -> Bool) -> Bool` of real multilinear degree <= 3
    and EVERY input `x0 : Fin 8 -> Bool`, there exists a certificate `S : List (Fin 8)` of
    length `<= 6` certifying `f` at `x0` (hence `C(f) <= 6`). -/
theorem deg3_cert_le_6_n8 (f : (Fin 8 -> Bool) -> Bool)
    (hf : BoolHasDegLe 3 f) (x0 : Fin 8 -> Bool) :
    ∃ S : List (Fin 8), S.length <= 6 ∧ IsCertificate f x0 S := by
  let f' : (Fin 8 -> Bool) -> Bool := fun z => xor (f (fun k => xor (x0 k) (z k))) (f x0)
  have hf'_deg : BoolHasDegLe 3 f' := boolHasDegLe_recenter x0 hf
  have hf'_0 : f' (fun _ => false) = false := by
    have heq : (fun k => xor (x0 k) false) = x0 := by funext k; simp
    simp [f', heq]
  rcases deg3_cert_le_6_n8_zero f' hf'_deg hf'_0 with ⟨S, hlen, hcert⟩
  refine ⟨S, hlen, ?_⟩
  intro y hy
  let z : Fin 8 -> Bool := fun k => xor (x0 k) (y k)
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
