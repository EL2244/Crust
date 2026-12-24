import MatrixMortality.TwoByTwo.Graph
import MatrixMortality.Background.Projective
import MatrixMortality.Background.Valuations

/-!
# The matrices (Section 5.2)

A move becomes an affine map of ℚ: its step multiplies by `μ(z)`, and its mark is added. The number is held at the scale
`κ_i` in phase `i`, and the map is wrapped in two matrices `U_s` that name the ends of the edge. Along a path the
wrappers cancel, and the constant term is a weighted sum of the marks.
-/

namespace MatrixMortality.TwoByTwo

open Complexity Matrix

/-- What the construction has to choose: numbers `0, …, m` for the vertices, and four large primes. -/
structure Choices (M : CounterMachine 2) where
  m : ℕ
  five_le : 5 ≤ m
  number : Vertex M → ℕ
  number_le : ∀ s, number s ≤ m
  number_injective : Function.Injective number
  p : Fin 4 → ℕ
  prime : ∀ j, (p j).Prime
  large : ∀ j, 16 * m + 1 < p j
  p_injective : Function.Injective p

variable {M : CounterMachine 2} (C : Choices M) {s s' t t' : Vertex M} {e : Edge (Vertex M) Move}
  {π l : List (Edge (Vertex M) Move)} {N : ℕ}

instance (j : Fin 4) : Fact (C.p j).Prime := ⟨C.prime j⟩

instance : Nonempty (Choices M) := by
  obtain ⟨m, ⟨number⟩⟩ := Finite.exists_equiv_fin (Vertex M)
  exact ⟨{
    m := m + 5
    five_le := by omega
    number s := number s
    number_le s := by omega
    number_injective := Fin.val_injective.comp number.injective
    p j := Nat.nth Nat.Prime (16 * (m + 5) + j)
    prime j := Nat.prime_nth_prime _
    large j := lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime _)
    p_injective i j h := by have := Nat.nth_injective Nat.infinite_setOfPred_prime h; omega }⟩

/-! ## The wrappers -/

/-- The wrapper `U_s`. -/
def U (s : ℤ) : GL (Fin 2) ℚ := .mkOfDetNeZero !![1 - 16 * s, 16 * s; -16 * s, 1 + 16 * s] (by simp; grind)

theorem val_U (s : ℤ) : (U s).val = !![1 - 16 * (s : ℚ), 16 * s; -16 * s, 1 + 16 * s] := rfl

theorem U_add (s t : ℤ) : U (s + t) = U s * U t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_U] <;> ring

theorem U_neg (s : ℤ) : U (-s) = (U s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Units.ext (by simp [← U_add, val_U, one_fin_two]))

@[simp] theorem det_U (s : ℤ) : (U s).val.det = 1 := by simp [val_U]; ring

namespace Choices

/-! ## The matrix of an edge -/

/-- The multiplier `μ(z)` of a step. The prime `p_j` sees its extent in the direction `j`. -/
def μ (z : Point) : ℚ := ∏ j, (C.p j : ℚ) ^ (8 * height j z)

/-- The scale `κ_i` of phase `i`. -/
def κ (i : ℕ) : ℚ := 2 ^ (3 - i : ℤ) * ∏ j, (C.p j : ℚ) ^ (4 + i : ℤ)

theorem p_pos (j : Fin 4) : (0 : ℚ) < C.p j := Nat.cast_pos.2 (C.prime j).pos

theorem μ_pos (z : Point) : 0 < C.μ z := Finset.prod_pos fun j _ => zpow_pos (C.p_pos j) _

theorem κ_pos (i : ℕ) : 0 < C.κ i := mul_pos (zpow_pos two_pos _) (Finset.prod_pos fun j _ => zpow_pos (C.p_pos j) _)

@[simp] theorem μ_ne_zero (z : Point) : C.μ z ≠ 0 := (C.μ_pos z).ne'

@[simp] theorem κ_ne_zero (i : ℕ) : C.κ i ≠ 0 := (C.κ_pos i).ne'

@[simp] theorem μ_zero : C.μ 0 = 1 := by simp [μ]

theorem μ_add (z z' : Point) : C.μ (z + z') = C.μ z * C.μ z' := by
  simp only [μ, map_add, mul_add, zpow_add₀ (C.p_pos _).ne', Finset.prod_mul_distrib]

theorem multiplier_ne_zero {i i' : ℕ} {z : Point} : C.κ i' * C.μ z / C.κ i ≠ 0 := by simp

/-- The affine map `g_e`. -/
def g (e : Edge (Vertex M) Move) : GL (Fin 2) ℚ :=
  affine (C.κ e.dst.phase * C.μ e.label.step / C.κ e.src.phase) (C.κ e.dst.phase * e.label.mark) C.multiplier_ne_zero

/-- The matrix `A_e = U_{s'} g_e U_s⁻¹`. -/
def A (e : Edge (Vertex M) Move) : GL (Fin 2) ℚ := U (C.number e.dst) * C.g e * (U (C.number e.src))⁻¹

/-- The set `S`: the matrices of the inner edges. -/
def S : Set (GL (Fin 2) ℚ) := C.A '' Inner M

theorem det_pos_of_mem_S : ∀ A ∈ C.S, 0 < A.val.det := by
  rintro _ ⟨e, -, rfl⟩
  simpa [A, g] using div_pos (mul_pos (C.κ_pos _) (C.μ_pos _)) (C.κ_pos _)

/-- For a machine with `r` rules, the set `S` has at most `4r + 8` matrices (Section 3). -/
theorem encard_S_le : C.S.encard ≤ (4 * (rules M).length + 8 : ℕ) := by
  classical
  obtain ⟨l, length, mem⟩ := exists_list_inner (M := M)
  have sub : Inner M ⊆ l.toFinset := fun e he => List.mem_toFinset.2 (mem e he)
  grw [S, Set.encard_image_le, sub, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_le, length]

theorem finite_S : C.S.Finite := (finite_inner M).image _

/-! ## Their valuations -/

theorem p_ne_two (j : Fin 4) : C.p j ≠ 2 := by have := C.large j; have := C.five_le; omega

theorem ν_prod_zpow (j : Fin 4) (k : Fin 4 → ℤ) : ν (C.p j) (∏ i, (C.p i : ℚ) ^ k i) = k j := by
  simp [ν_prod, ν_prime_zpow (C.prime _), C.p_injective.eq_iff]

theorem ν_μ (j : Fin 4) (z : Point) : ν (C.p j) (C.μ z) = (8 * height j z : ℤ) :=
  C.ν_prod_zpow j fun j => 8 * height j z

theorem ν_κ (j : Fin 4) (i : ℕ) : ν (C.p j) (C.κ i) = (4 + i : ℤ) := by
  rw [κ, AddValuation.map_mul, C.ν_prod_zpow j fun _ => 4 + i, ← Nat.cast_two, ν_prime_zpow Nat.prime_two,
    ite_eq_right (C.p_ne_two j), zero_add]

theorem ν_two_prod_zpow (k : Fin 4 → ℤ) : ν 2 (∏ j, (C.p j : ℚ) ^ k j) = 0 := by
  simp [ν_prod, ν_prime_zpow (C.prime _), (C.p_ne_two _).symm]

theorem ν_two_μ (z : Point) : ν 2 (C.μ z) = 0 := C.ν_two_prod_zpow _

theorem ν_two_κ (i : ℕ) : ν 2 (C.κ i) = (3 - i : ℤ) := by
  rw [κ, AddValuation.map_mul, C.ν_two_prod_zpow fun _ => 4 + i, add_zero]
  exact ν_prime_zpow Nat.prime_two _

/-! ## The matrix of a path -/

/-- The product that corresponds to a sequence of edges. Later edges stand on the left. -/
def product (l : List (Edge (Vertex M) Move)) : GL (Fin 2) ℚ := (l.reverse.map C.A).prod

@[simp] theorem product_nil : C.product [] = 1 := rfl

@[simp] theorem product_cons : C.product (e :: l) = C.product l * C.A e := by simp [product]

@[simp] theorem product_append : C.product (π ++ l) = C.product l * C.product π := by simp [product]

/-- The product of a sequence from `s` to `t` without its two outer wrappers. For a path `π` this is `g_π`. -/
def unwrapped (s : Vertex M) (l : List (Edge (Vertex M) Move)) (t : Vertex M) : GL (Fin 2) ℚ :=
  (U (C.number t))⁻¹ * C.product l * U (C.number s)

/-- Along a path the wrappers cancel. -/
theorem unwrapped_cons : C.unwrapped e.src (e :: π) t = C.unwrapped e.dst π t * C.g e := by
  simp [unwrapped, A, mul_assoc]

/-- A stray wrapper remains where one piece ends at `t` and the next begins at `s'`. -/
theorem unwrapped_append (t s' : Vertex M) :
    C.unwrapped s (π ++ l) t' = C.unwrapped s' l t' * (U (C.number t - C.number s') * C.unwrapped s π t) := by
  simp [unwrapped, sub_eq_neg_add, U_add, U_neg, mul_assoc]

/-- The marks `f`, each with the weight `μ(-y)` of its point. For `f = f_π` this is `b_π`. -/
noncomputable def value : (Point →₀ ℤ) →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ fun y => C.μ (-y)

/-- **Formula (5.2).** A path is an affine map whose constant term is the weighted sum of its marks. -/
theorem unwrapped_path {E : Set (Edge (Vertex M) Move)} (h : IsPath E s π t) :
    C.unwrapped s π t = affine (C.κ t.phase * C.μ (displacement π) / C.κ s.phase)
      (C.κ t.phase * C.μ (displacement π) * C.value (marks 0 π)) C.multiplier_ne_zero := by
  suffices ∀ x, C.unwrapped s π t = affine (C.κ t.phase * C.μ (displacement π) / C.κ s.phase)
      (C.κ t.phase * C.μ (x + displacement π) * C.value (marks x π)) C.multiplier_ne_zero by simpa using this 0
  induction h with
  | nil => simp [unwrapped, affine_one]
  | @cons e π t _ _ ih =>
    intro x
    have neg (z) : C.μ (-z) = (C.μ z)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← μ_add])
    have single (y c) : C.value (.single y c) = c / C.μ y := by simp [value, neg, div_eq_mul_inv]
    rw [unwrapped_cons, ih (x + e.label.step), g, affine_mul]
    simp only [marks, displacement_cons, map_add, single, μ_add]
    have := C.κ_ne_zero e.src.phase
    have := C.κ_ne_zero e.dst.phase
    have := C.μ_ne_zero x
    have := C.μ_ne_zero e.label.step
    congr 1 <;> field_simp

/-! ## The data that depend on the input -/

/-- The last move, with its inner wrapper. -/
def P (N : ℕ) : GL (Fin 2) ℚ := C.g (last M N) * (U (C.number .Left))⁻¹

/-- The first move, with its inner wrapper. -/
def Q (N : ℕ) : GL (Fin 2) ℚ := U (C.number (initial M)) * C.g (first M N)

/-- The first row of `P`. -/
def u (N : ℕ) : Fin 2 → ℚ := fun j => C.P N 0 j

/-- The second column of `Q`. -/
def v (N : ℕ) : Fin 2 → ℚ := fun i => C.Q N i 1

/-- The target of the membership problem. -/
def T (N : ℕ) : GL (Fin 2) ℚ := (C.P N)⁻¹ * affine (C.κ 3 * C.μ (0, N) / C.κ 0) 0 C.multiplier_ne_zero * (C.Q N)⁻¹

theorem u_ne_zero : C.u N ≠ 0 := fun h => (C.P N).det_ne_zero (det_eq_zero_of_row_eq_zero 0 (congrFun h))

theorem v_ne_zero : C.v N ≠ 0 := fun h => (C.Q N).det_ne_zero (det_eq_zero_of_column_eq_zero 1 (congrFun h))

theorem P_mul_T_mul_Q : C.P N * C.T N * C.Q N = affine (C.κ 3 * C.μ (0, N) / C.κ 0) 0 C.multiplier_ne_zero := by
  simp [T, mul_assoc]

theorem P_mul_product_mul_Q : C.P N * C.product l * C.Q N = C.unwrapped (initial M) (complete N l) .Left := by
  simp [P, Q, unwrapped, complete, A, first, last, mul_assoc]

/-- The scalar `uᵀ W v` is the upper right entry of `P W Q`, so it vanishes if and only if `P W Q` fixes 0. -/
theorem form_eq_zero_iff {W : GL (Fin 2) ℚ} : C.u N ⬝ᵥ W • C.v N = 0 ↔ (C.P N * W * C.Q N) • origin = origin := by
  rw [fixes_origin_iff, mul_assoc]
  rfl

end Choices

end MatrixMortality.TwoByTwo
