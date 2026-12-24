import CliqueToHypergraph.Tensor.Rotations
import CliqueToHypergraph.Definitions

/-!
# A solver for a uniform signal works for every law of signals

Rotate all indices of the tensor, run the solver, and rotate its answer back. The noise stays standard Gaussian.
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open Finset Matrix MeasureTheory

variable {P n : ℕ}

/-! ## Answers and their chance of success -/

theorem overlaps_iff (x z : Fin n → ℝ) : Overlaps x z ↔ 0 < z ⬝ᵥ z ∧ 0.9 * √(z ⬝ᵥ z) ≤ |x ⬝ᵥ z| := by
  rw [Overlaps, norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, ← dotProduct_self_star_pos_iff, star_trivial]

theorem measurable_overlaps {Ω : Type} [MeasurableSpace Ω] {x z : Ω → Fin n → ℝ} (hx : Measurable x)
    (hz : Measurable z) : Measurable fun ω => Overlaps (x ω) (z ω) := by
  simp only [overlaps_iff]
  fun_prop

/-- The vector that a circuit outputs on a real tensor. -/
def answer {W : ℕ} (solve : Tensor P n (Numeral W) → Fin n → Numeral W) (T : Tensor P n ℝ) (v : Fin n) : ℝ :=
  (solve (fun I => .of W (T I)) v).value

theorem measurable_numeral (W : ℕ) : Measurable (Numeral.of W) :=
  .prodMk (by fun_prop) <|
    (Measurable.of_discrete (f := fun (k : ℕ) (j : Fin (2 * W)) => k.testBit j)).comp (.nat_floor (by fun_prop))

theorem measurable_answer {W : ℕ} (solve : Tensor P n (Numeral W) → Fin n → Numeral W) : Measurable (answer solve) :=
  (Measurable.of_discrete (f := fun T v => (solve T v).value)).comp <|
    Measurable.of_eval fun I => (measurable_numeral W).comp (measurable_pi_apply I)

theorem measurable_spiked (strength : ℝ) (x : Fin n → ℝ) : Measurable (spiked (P := P) strength x) := by
  unfold spiked; fun_prop

variable {A : Tensor P n ℝ → Fin n → ℝ}

open Classical in
/-- The chance, over the noise, that `A` finds the signal `x`. -/
def success (A : Tensor P n ℝ → Fin n → ℝ) (strength : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ noise, if Overlaps x (A (spiked strength x noise)) then 1 else 0 ∂stdGaussian (Fin P → Fin n)

theorem measurable_finds (hA : Measurable A) (strength : ℝ) :
    Measurable fun ω : (Fin n → ℝ) × Tensor P n ℝ => Overlaps ω.1 (A (spiked strength ω.1 ω.2)) :=
  measurable_overlaps measurable_fst (hA.fun_comp (by unfold spiked; fun_prop))

open Classical in
theorem isTest_overlaps (hA : Measurable A) (strength : ℝ) (x : Fin n → ℝ) :
    IsTest fun noise => if Overlaps x (A (spiked strength x noise)) then 1 else 0 :=
  .indicator (measurable_overlaps measurable_const (hA.fun_comp (measurable_spiked strength x)))

theorem isTest_success (hA : Measurable A) (strength : ℝ) : IsTest (success A strength) :=
  .integral (.indicator (measurable_finds hA strength)) _

/-- The probability in the definition of tensor PCA is the mean of `success` over the sphere. -/
theorem pr_overlaps_eq (hA : Measurable A) (strength : ℝ) :
    ((uniformSphere (Fin n)).prod (stdGaussian (Fin P → Fin n))).real {ω | Overlaps ω.1 (A (spiked strength ω.1 ω.2))}
      = ∫ x, success A strength x ∂uniformSphere (Fin n) := by
  classical
  rw [← integral_ite_one (measurable_finds hA strength).setOf]
  exact integral_prod _ (IsTest.indicator (measurable_finds hA strength)).integrable

/-! ## Rotating a tensor -/

theorem sum_prod_mul_prod (x y : Fin P → Fin n → ℝ) :
    ∑ I : Fin P → Fin n, (∏ l, x l (I l)) * ∏ l, y l (I l) = ∏ l, x l ⬝ᵥ y l := by
  simp only [dotProduct, Fintype.prod_sum, prod_mul_distrib]

/-- One rotation, applied to all `P` indices. -/
def onAllIndices (P : ℕ) (O : Rotation (Fin n)) : Rotation (Fin P → Fin n) :=
  ⟨.of fun I J => ∏ l, O.1 (I l) (J l), (mem_orthogonalGroup_iff _ ℝ).2 <| Matrix.ext fun I J => by
    have rows (u v) : O.1 u ⬝ᵥ O.1 v = if u = v then 1 else 0 := congrFun₂ (mul_transpose_rotation O) u v
    refine (sum_prod_mul_prod (fun l => O.1 (I l)) fun l => O.1 (J l)).trans ?_
    simp only [rows, Fintype.prod_boole, Matrix.one_apply, ← funext_iff]⟩

theorem onAllIndices_spiked (O : Rotation (Fin n)) (strength : ℝ) (x : Fin n → ℝ) (g : Tensor P n ℝ) :
    (onAllIndices P O).1 *ᵥ spiked strength x g = spiked strength (O.1 *ᵥ x) ((onAllIndices P O).1 *ᵥ g) := by
  rw [show spiked strength x g = strength • (fun I => ∏ l, x (I l)) + g from rfl, mulVec_add, mulVec_smul]
  exact funext fun I => congrArg (strength * · + _) (sum_prod_mul_prod (fun l => O.1 (I l)) fun _ => x)

/-- Rotate the tensor, solve, and undo the rotation. -/
def rotated (A : Tensor P n ℝ → Fin n → ℝ) (O : Rotation (Fin n)) (T : Tensor P n ℝ) : Fin n → ℝ :=
  O⁻¹.1 *ᵥ A ((onAllIndices P O).1 *ᵥ T)

theorem measurable_rotated (hA : Measurable A) (O : Rotation (Fin n)) : Measurable (rotated A O) :=
  measurable_const.mulVec (hA.fun_comp (measurable_const.mulVec measurable_id))

theorem success_rotated (hA : Measurable A) (O : Rotation (Fin n)) (strength : ℝ) (x : Fin n → ℝ) :
    success (rotated A O) strength x = success A strength (O.1 *ᵥ x) := by
  have undo (z : Fin n → ℝ) : Overlaps x (O⁻¹.1 *ᵥ z) ↔ Overlaps (O.1 *ᵥ x) z := by
    rw [overlaps_iff, overlaps_iff, rotate_dotProduct_rotate, ← rotate_dotProduct_rotate O x, mulVec_mulVec,
      ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  unfold success
  conv_rhs => rw [← stdGaussian_map_mulVec (mul_transpose_rotation (onAllIndices P O))]
  rw [integral_map (by fun_prop) (isTest_overlaps hA _ _).measurable.aestronglyMeasurable]
  exact integral_congr fun g => by rw [rotated, undo, onAllIndices_spiked]

/-- Let the signal be a random unit vector of any law. After a suitable rotation, a solver finds it as often as it finds
a uniform one. -/
theorem exists_rotated_solver [NeZero n] (hA : Measurable A) (strength : ℝ) {Ω : Type} (μ : Law Ω) {x : Ω → Fin n → ℝ}
    (unit : ∀ ω ∈ μ.support, x ω ⬝ᵥ x ω = 1) :
    ∃ O, ∫ y, success A strength y ∂uniformSphere (Fin n) ≤ μ.ex fun ω => success (rotated A O) strength (x ω) := by
  simpa only [success_rotated hA] using exists_rotation_integral_le (isTest_success hA strength) μ unit

end CliqueToHypergraph.Pca
