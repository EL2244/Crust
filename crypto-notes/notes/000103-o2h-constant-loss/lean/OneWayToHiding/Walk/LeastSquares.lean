import Mathlib

/-! # A product of two reflections solves a least-squares problem

This is Step 1 of the proof of Theorem 10.2, and the use of Pythagoras' theorem in Step 3. Nothing here is quantum: it all takes
place in a Euclidean space. -/

noncomputable section
namespace OneWayToHiding.Walk
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal reflection, in a subspace of any dimension. -/
structure IsReflection (R : Module.End ℝ V) : Prop where
  twice : Function.Involutive R
  symm : R.IsSymmetric

theorem IsReflection.norm_eq {R : Module.End ℝ V} (h : IsReflection R) (x : V) : ‖R x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, h.symm, h.twice, ← norm_eq_sqrt_real_inner]

theorem IsReflection.inner_comm {R : Module.End ℝ V} (h : IsReflection R) (x y : V) : ⟪x, R y⟫ = ⟪y, R x⟫ := by
  rw [← h.symm, real_inner_comm]

variable (V) in
/-- The reflection X, the unit vector b that it fixes, and the damping factor, which the paper calls λ. -/
structure Problem where
  X : Module.End ℝ V
  b : V
  r : ℝ
  isReflection : IsReflection X
  X_b : X b = b
  unit : ‖b‖ = 1
  r_nonneg : 0 ≤ r
  r_lt_one : r < 1

namespace Problem
variable (P : Problem V) (R : Module.End ℝ V)

/-- The operator 1 - λX. -/
def defect : Module.End ℝ V := 1 - P.r • P.X

/-- The cost of a history. It is to be minimized over the vectors that a second reflection `R` fixes. -/
def cost (f : V) : ℝ := ‖P.defect f - P.b‖ ^ 2

/-- The state of the walk after `t` steps. -/
def orbit (t : ℕ) : V := ((P.X * R) ^ t) P.b

/-- The steady state, which the paper calls a. -/
def steady : V := ∑' t, P.r ^ t • P.orbit R t

/-- Its projection on the space that `R` fixes. -/
def solution : V := (1 / 2 : ℝ) • (P.steady R + R (P.steady R))

/-- The paper's ρ. The name is justified by `minimum_le`. -/
def minimum : ℝ := P.cost (P.solution R)

theorem defect_apply (f : V) : P.defect f = f - P.r • P.X f := rfl

theorem orbit_zero : P.orbit R 0 = P.b := rfl

theorem orbit_succ (t : ℕ) : P.orbit R (t + 1) = P.X (R (P.orbit R t)) := by rw [orbit, pow_succ']; rfl

/-- A vector that X fixes costs very little. -/
theorem defect_sub_le {x y : V} (still : P.X y = y) (apart : ⟪x, y⟫ = 0) :
    ‖P.defect (x - y)‖ ^ 2 ≤ (1 + P.r) ^ 2 * ‖x‖ ^ 2 + (1 - P.r) ^ 2 * ‖y‖ ^ 2 := by
  have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm x (P.X x))) P.r_nonneg
  rw [show P.defect (x - y) = x - P.r • P.X x - (1 - P.r) • y by simp only [defect_apply, map_sub, still]; module]
  simp only [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, inner_smul_right, P.isReflection.symm x y, still, apart,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, P.isReflection.norm_eq] at this ⊢
  linarith

variable {R} {R' : Module.End ℝ V} (h : IsReflection R)
include h

theorem norm_orbit : ∀ t, ‖P.orbit R t‖ = 1
  | 0 => P.unit
  | t + 1 => by rw [orbit_succ, P.isReflection.norm_eq, h.norm_eq, norm_orbit t]

theorem solution_fixed : R (P.solution R) = P.solution R := by rw [solution, map_smul, map_add, h.twice, add_comm]

/-! ## The steady state -/

variable [FiniteDimensional ℝ V]

theorem hasSum_steady : HasSum (fun t => P.r ^ t • P.orbit R t) (P.steady R) :=
  ((summable_geometric_of_lt_one P.r_nonneg P.r_lt_one).of_norm_bounded fun t => by
    simp [norm_smul, P.norm_orbit h, abs_of_nonneg P.r_nonneg]).hasSum

theorem steady_eq : P.steady R = P.b + P.r • P.X (R (P.steady R)) := by
  have later := ((P.hasSum_steady h).map (P.X * R) (P.X * R).continuous_of_finiteDimensional).const_smul P.r
  simpa [orbit_zero] using (P.hasSum_steady h).unique
    (.zero_add (later.congr_fun fun t => by simp [orbit_succ, pow_succ', mul_smul]))

theorem X_steady : P.X (P.steady R) = P.b + P.r • R (P.steady R) := by
  simpa [P.X_b, P.isReflection.twice _] using congrArg P.X (P.steady_eq h)

theorem inner_steady (y : V) : ⟪P.steady R, y⟫ = ⟪P.b, y⟫ + P.r * ⟪R (P.steady R), P.X y⟫ := by
  rw [← P.isReflection.symm, ← real_inner_smul_left, ← inner_add_left, ← P.steady_eq h]

/-! ## It gives the minimum -/

theorem residual : P.defect (P.solution R) - P.b = ((1 - P.r ^ 2) / 2) • R (P.steady R) - ((1 + P.r) / 2) • P.b := by
  simp only [defect_apply, solution, map_smul, map_add]
  linear_combination (norm := module) (1 / 2 : ℝ) • P.steady_eq h - (P.r / 2) • P.X_steady h

/-- The normal equation: the residual is orthogonal to the image of the fixed space. -/
theorem normal {y : V} (hy : R y = y) : ⟪P.defect (P.solution R) - P.b, P.defect y⟫ = 0 := by
  rw [P.residual h]
  simp only [defect_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right,
    ← P.isReflection.symm P.b y, P.X_b, h.symm _ y, hy, P.inner_steady h y]
  ring

theorem pythagoras {y : V} (hy : R y = y) : P.cost y = P.minimum R + ‖P.defect (y - P.solution R)‖ ^ 2 := by
  have right := P.normal h (y := y - P.solution R) (by rw [map_sub, hy, P.solution_fixed h])
  have split : P.defect y - P.b = P.defect (P.solution R) - P.b + P.defect (y - P.solution R) := by
    rw [map_sub, sub_add_sub_cancel']
  rw [cost, split, norm_add_sq_real, right, mul_zero, add_zero, minimum, cost]

/-- **The walk finds the minimum.** -/
theorem minimum_le {y : V} (hy : R y = y) : P.minimum R ≤ P.cost y := by
  rw [P.pythagoras h hy]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem minimum_eq : P.minimum R = (1 + P.r) / 2 - (1 - P.r ^ 2) / 2 * ⟪P.b, R (P.steady R)⟫ := by
  rw [minimum, cost, ← real_inner_self_eq_norm_sq, inner_sub_right, P.normal h (P.solution_fixed h), P.residual h,
    real_inner_comm]
  simp [inner_sub_right, inner_smul_right, P.unit]

/-! ## Comparing two reflections -/

theorem minimum_sub (h' : IsReflection R') :
    P.minimum R' - P.minimum R = (1 - P.r ^ 2) / 2 * ⟪P.steady R', R (P.steady R) - R' (P.steady R)⟫ := by
  rw [P.minimum_eq h, P.minimum_eq h', inner_sub_right, h'.inner_comm (P.steady R'), P.inner_steady h, P.inner_steady h',
    P.isReflection.inner_comm (R _)]
  ring

/-- **Pythagoras.** If one problem allows the solution of another, then the gap between their minima is a squared distance
between the two walks. -/
theorem minimum_sub_of_nested (h' : IsReflection R') (nested : R (P.solution R') = P.solution R') :
    P.r ^ 2 * (P.minimum R' - P.minimum R) = ((1 - P.r ^ 2) / 2) ^ 2 * ‖P.steady R - P.steady R'‖ ^ 2 := by
  have solutions : P.defect (P.solution R - P.solution R') = ((1 - P.r ^ 2) / 2) • (R (P.steady R) - R' (P.steady R')) := by
    rw [map_sub]; linear_combination (norm := module) P.residual h - P.residual h'
  have walks : P.X (P.steady R - P.steady R') = P.r • (R (P.steady R) - R' (P.steady R')) := by
    rw [map_sub]; linear_combination (norm := module) P.X_steady h - P.X_steady h'
  rw [minimum, P.pythagoras h nested, ← neg_sub (P.solution R), map_neg, solutions,
    ← P.isReflection.norm_eq (P.steady R - _), walks]
  simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end Problem
end OneWayToHiding.Walk
