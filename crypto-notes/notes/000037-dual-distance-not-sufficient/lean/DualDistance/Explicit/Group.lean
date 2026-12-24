import DualDistance.Explicit.Cosets
import DualDistance.Interpolation.Steps
import DualDistance.Interpolation.Sums

/-!
# Unrolling the addition table

The construction of Section 5. Three copies of the Hermitian curve generate a group `G` of `3 × 3` matrices over
`F[z] / (z ^ (m + 1))`, and the system is that of their cosets. The *position* of a matrix says over which cell of the
addition table it lies.
-/

noncomputable section
namespace DualDistance.Explicit
open Finset Matrix Polynomial

variable {F R : Type} {r m : ℕ} [Field F] [CommRing R] [Algebra F R]

/-! ## The ring -/

variable (F m) in
/-- The ring `F[z] / (z ^ (m + 1))`. -/
abbrev Truncated : Type := AdjoinRoot (X ^ (m + 1) : F[X])

namespace Truncated

variable (F m) in
/-- The variable `z`. -/
abbrev z : Truncated F m := AdjoinRoot.root _

/-- The value at `z = 0`. -/
abbrev atZero : Truncated F m →+* F := AdjoinRoot.lift (.id F) 0 (by simp)

/-- The coefficients of `1, z, …, z ^ m`. -/
def coeffs : Truncated F m ≃ₗ[F] (Fin (m + 1) → F) :=
  ((AdjoinRoot.powerBasisAux' (monic_X_pow _)).reindex (finCongr (natDegree_X_pow _))).equivFun

theorem coeffs_mk (f : F[X]) (i : Fin (m + 1)) : coeffs (AdjoinRoot.mk _ f) i = f.coeff i := by
  simp [coeffs, modByMonic_eq_sub_mul_div, coeff_X_pow_mul', i.is_le.not_gt]

instance [Finite F] : Finite (Truncated F m) := .of_injective _ coeffs.injective

theorem card [Fintype F] : Nat.card (Truncated F m) = Fintype.card F ^ (m + 1) :=
  (Nat.card_congr coeffs.toEquiv).trans (by simp)

end Truncated

/-! ## The matrices -/

/-- The matrix `J(x)`. -/
def upper (x : Fin 2 → F) : Matrix (Fin 3) (Fin 3) F := !![0, x 0, x 1; 0, 0, 0; 0, 0, 0]

/-- The matrix `J'(x) / z`. -/
def lower (r : ℕ) (x : Fin 2 → F) : Matrix (Fin 3) (Fin 3) F := !![0, 0, 0; x 1 ^ r, 0, 0; x 0 ^ r, 0, 0]

theorem upper_add (x y : Fin 2 → F) : upper (x + y) = upper x + upper y := by simp [upper]

theorem upper_smul (c : F) (x : Fin 2 → F) : upper (c • x) = c • upper x := by simp [upper]

theorem upper_mul_upper (x y : Fin 2 → F) : upper x * upper y = 0 := by
  simp [upper, ← Matrix.ext_iff, Fin.forall_fin_succ]

theorem lower_smul (c : F) (x : Fin 2 → F) : lower r (c • x) = c ^ r • lower r x := by simp [lower, mul_pow]

theorem lower_mul_lower (x y : Fin 2 → F) : lower r x * lower r y = 0 := by
  simp [lower, ← Matrix.ext_iff, Fin.forall_fin_succ]

variable (R) in
/-- A matrix over `F`, regarded as a matrix over `R`. -/
def constant : Matrix (Fin 3) (Fin 3) F →ₐ[F] Matrix (Fin 3) (Fin 3) R := (Algebra.ofId F R).mapMatrix

@[simp] theorem constant_apply (A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    constant R A i j = algebraMap F R (A i j) := rfl

/-- The three directions of the addition table. -/
def direction : Fin 3 → Fin 2 → F := ![![1, 0], ![0, 1], ![1, 1]]

/-- The coefficient of `z` in `σ_d(t, w)` has rank one. This is its column. -/
def column (d : Fin 3) : Fin 3 → F := ![0, direction d 1, direction d 0]

/-- And this is its row. -/
def row (d : Fin 3) (p : Curve F r) : Fin 3 → F := ![p.t ^ r, p.w * direction d 0, p.w * direction d 1]

variable [Fintype F] [SquareField F r]

theorem lower_add (x y : Fin 2 → F) : lower r (x + y) = lower r x + lower r y := by
  simp [lower, SquareField.add_pow F]

theorem direction_pow (d : Fin 3) (i : Fin 2) : (direction d i : F) ^ r = direction d i := by
  fin_cases d <;> fin_cases i <;> simp [direction, SquareField.zero_pow F]

variable (F r) in
/-- The maps `J` and `J'`, over any ring with an element `z`. -/
def steps (z : R) : Steps F r (Fin 2 → F) (Matrix (Fin 3) (Fin 3) R) where
  J := .mk' (fun x => constant R (upper x)) fun x y => by rw [upper_add, map_add]
  J' := .mk' (fun x => z • constant R (lower r x)) fun x y => by rw [lower_add, map_add, smul_add]
  J_smul c x := by simp only [AddMonoidHom.mk'_apply, upper_smul, map_smul]
  J'_smul c x := by simp only [AddMonoidHom.mk'_apply, lower_smul, map_smul, smul_comm z]
  J_mul_J x y := by simp only [AddMonoidHom.mk'_apply, ← map_mul, upper_mul_upper, map_zero]
  J'_mul_J' x y := by
    simp only [AddMonoidHom.mk'_apply, smul_mul_smul_comm, ← map_mul, lower_mul_lower, map_zero, smul_zero]

theorem steps_J (z : R) (x : Fin 2 → F) : (steps F r z).J x = constant R (upper x) := rfl

theorem steps_J' (z : R) (x : Fin 2 → F) : (steps F r z).J' x = z • constant R (lower r x) := rfl

theorem isDirection (z : R) (d : Fin 3) : (steps F r z).IsDirection (direction d) where
  ne_zero := by fin_cases d <;> simp [direction, funext_iff, Fin.forall_fin_two]
  J_mul_J' := by
    have : upper (direction d) * lower r (direction d : Fin 2 → F) = 0 := by
      simp [upper, lower, direction_pow, mul_comm, CharTwo.add_self_eq_zero, ← Matrix.ext_iff, Fin.forall_fin_succ]
    rw [steps_J, steps_J', Matrix.mul_smul, ← map_mul, this, map_zero, smul_zero]

/-- **Equation (5.1).** -/
theorem σ_eq (z : R) (d : Fin 3) (p : Curve F r) :
    (steps F r z).σ (direction d) p.t p.w =
      constant R (1 + upper (p.t • direction d : Fin 2 → F)) + z • constant R (vecMulVec (column d) (row d p)) := by
  have : vecMulVec (column d) (row d p) =
      p.t ^ r • lower r (direction d) + p.w • (lower r (direction d) * upper (direction d)) := by
    simp [upper, lower, column, row, direction_pow, mul_comm, mul_left_comm, mul_assoc, funext_iff, Fin.forall_fin_succ]
  simp only [this, Steps.σ, steps_J, steps_J', upper_smul, map_add, map_one, map_smul,
    map_mul, smul_add, smul_comm z, Matrix.smul_mul, add_assoc]

/-! ## The group -/

variable (F r m)

/-- The homomorphism `σ_d`, whose image is `H_d`. -/
def generator (d : Fin 3) : Curve F r →* (Matrix (Fin 3) (Fin 3) (Truncated F m))ˣ :=
  (steps F r (Truncated.z F m)).hom (isDirection _ d)

/-- The group `G` that the three `H_d` generate. -/
def group : Subgroup (Matrix (Fin 3) (Fin 3) (Truncated F m))ˣ := .closure {g | ∃ d p, generator F r m d p = g}

instance : Fintype (group F r m) := .ofFinite _

/-- The homomorphism `σ_d`, with values in `G`. -/
def move (d : Fin 3) : Curve F r →* group F r m :=
  (generator F r m d).codRestrict _ fun p => Subgroup.subset_closure ⟨d, p, rfl⟩

/-- **The explicit system**, with its equations and variables numbered in some way. -/
abbrev Unrolled : Type := CosetSystem (move F r m)

variable {F r m}

/-- The matrix of an element of `G`. -/
def matrix : group F r m →* Matrix (Fin 3) (Fin 3) (Truncated F m) := (Units.coeHom _).comp (group F r m).subtype

theorem matrix_injective : Function.Injective (matrix (F := F) (r := r) (m := m)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem matrix_move (d : Fin 3) (p : Curve F r) :
    matrix (move F r m d p) = (steps F r (Truncated.z F m)).σ (direction d) p.t p.w := rfl

/-- Every element of `G` is a product of moves. -/
theorem group_induction {motive : group F r m → Prop} (move : ∀ d p, motive (move F r m d p))
    (mul : ∀ g h, motive g → motive h → motive (g * h)) (g : group F r m) : motive g := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction'' with
  | mem _ h => obtain ⟨d, p, rfl⟩ := h; exact move d p
  | inv_mem _ h => obtain ⟨d, p, rfl⟩ := h; exact (map_inv (Explicit.move F r m d) p ▸ move d p⁻¹ :)
  | one => exact (map_one (Explicit.move F r m 0) ▸ move 0 1 :)
  | mul _ _ _ _ hg hh => exact mul _ _ hg hh

theorem card_group_le : Nat.card (group F r m) ≤ (r ^ 2) ^ (9 * (m + 1)) := by
  refine (Nat.card_le_card_of_injective (β := Fin 3 → Fin 3 → Truncated F m) _ matrix_injective).trans_eq ?_
  rw [Nat.card_fun, Nat.card_fun, Truncated.card, SquareField.card_eq, Nat.card_fin]
  ring

/-! ## The position -/

/-- The *position* consists of the last two entries of the first row, taken at `z = 0`. -/
def position (g : group F r m) : Fin 2 → F := fun i => Truncated.atZero (matrix g 0 i.succ)

theorem position_eq {g : group F r m} {x : Fin 2 → F} (h : (matrix g).map Truncated.atZero = 1 + upper x) :
    position g = x := by
  ext i
  refine (congrFun₂ h 0 i.succ).trans ?_
  fin_cases i <;> simp [upper]

theorem atZero_move (d : Fin 3) (p : Curve F r) :
    (matrix (move F r m d p)).map Truncated.atZero = 1 + upper (p.t • direction d) := by
  ext
  simp [matrix_move, σ_eq, Matrix.one_apply, apply_ite Truncated.atZero]

theorem atZero_mul {g h : group F r m} {x y : Fin 2 → F} (hg : (matrix g).map Truncated.atZero = 1 + upper x)
    (hh : (matrix h).map Truncated.atZero = 1 + upper y) :
    (matrix (g * h)).map Truncated.atZero = 1 + upper (x + y) := by
  rw [map_mul, Matrix.map_mul, hg, hh]
  simp [mul_add, add_mul, upper_mul_upper, upper_add, add_assoc]

/-- At `z = 0`, nothing is left of a matrix but its position. -/
theorem atZero_matrix (g : group F r m) : (matrix g).map Truncated.atZero = 1 + upper (position g) := by
  induction g using group_induction with
  | move d p => rw [position_eq (atZero_move d p), atZero_move]
  | mul g h hg hh => rw [position_eq (atZero_mul hg hh), atZero_mul hg hh]

/-- The position is a homomorphism. -/
@[simp] theorem position_mul (g h : group F r m) : position (g * h) = position g + position h :=
  position_eq (atZero_mul (atZero_matrix g) (atZero_matrix h))

/-- A star lies over a line. -/
@[simp] theorem position_move (d : Fin 3) (p : Curve F r) : position (move F r m d p) = p.t • direction d :=
  position_eq (atZero_move d p)

theorem position_surjective : Function.Surjective (position : group F r m → Fin 2 → F) := fun x => by
  have above (t : F) : ∃ p : Curve F r, p.t = t := by
    obtain ⟨w, hw⟩ := card_pos.1 ((two_pos.trans_le (SquareField.two_le F)).trans_eq (Curve.card_solutions t).symm)
    exact ⟨⟨t, w, Curve.mem_solutions.1 hw⟩, rfl⟩
  choose p hp using above
  refine ⟨move F r m 0 (p (x 0)) * move F r m 1 (p (x 1)), funext fun i => ?_⟩
  fin_cases i <;> simp [hp, direction]

/-- A fraction `1 / q²` of the equations lies over each position. -/
theorem card_position_mem [DecidableEq F] (A : Finset (Fin 2 → F)) :
    #{g : group F r m | position g ∈ A} * (r ^ 2) ^ 2 = #A * Nat.card (group F r m) := by
  have fibre (a : Fin 2 → F) : #{g : group F r m | position g = a} = #{g : group F r m | position g = 0} := by
    obtain ⟨h, rfl⟩ := position_surjective (m := m) a
    exact (card_equiv (Equiv.mulLeft h) (by simp)).symm
  have count (A : Finset (Fin 2 → F)) :
      #{g : group F r m | position g ∈ A} = #A * #{g : group F r m | position g = 0} := by
    rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun a _ => fibre a, sum_const, smul_eq_mul]
  have all : Nat.card (group F r m) = (r ^ 2) ^ 2 * #{g : group F r m | position g = 0} := by
    simpa [SquareField.card_eq (F := F)] using count univ
  rw [count, all]
  ring

end DualDistance.Explicit
