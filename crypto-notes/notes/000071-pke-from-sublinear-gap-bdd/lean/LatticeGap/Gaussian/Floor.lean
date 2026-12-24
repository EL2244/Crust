import LatticeGap.Definitions.Scheme
import Shared.Probability.Gaussian.Modular
import Shared.Probability.Basic
/-! # The integer part of a real Gaussian -/
noncomputable section
namespace LatticeGap
open MeasureTheory Real

variable {N : ℕ} [NeZero N] {w : ℝ}

private theorem hasSum_floor (c σ : ℝ) (φ : ZMod N → ℝ) :
    HasSum (fun x : ℤ => stdNormal.real {z | ⌊c + σ * z⌋ = x} * φ x) (∫ z, φ (⌊c + σ * z⌋ : ℤ) ∂stdNormal) :=
  MeasureTheory.hasSum_measureReal_mul (X := fun z => ⌊c + σ * z⌋) (φ := fun x : ℤ => φ x) (by fun_prop) fun x =>
    Finset.single_le_sum (f := fun r => |φ r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (x : ZMod N))

theorem hasSum_floorGaussian (c : ℝ) (hw : 0 ≤ w) (φ : ZMod N → ℝ) :
    HasSum (fun x : ℤ => stdNormal.real {z | ⌊c + w / √(2 * π) * z⌋ = x} * φ x) ((floorGaussian N c w).ex φ) := by
  have eq (x : ℤ) : (ProbabilityTheory.gaussianReal c (w ^ 2 / (2 * π)).toNNReal).real {z | ⌊z⌋ = x} =
      stdNormal.real {z | ⌊c + w / √(2 * π) * z⌋ = x} := by
    rw [gaussianReal_toNNReal, map_measureReal_apply (by fun_prop) (by measurable_set), sqrt_div (sq_nonneg w),
      sqrt_sq hw]
    rfl
  simp only [floorGaussian, eq]
  refine hasSum_lawMod (NeZero.pos N) (fun _ => measureReal_nonneg) ?_ φ
  exact ((hasSum_floor (N := N) c _ fun _ => 1).congr_fun fun _ => (mul_one _).symm).congr_value (by simp)

theorem ex_floorGaussian (c : ℝ) (hw : 0 ≤ w) (φ : ZMod N → ℝ) :
    (floorGaussian N c w).ex φ = ∫ z, φ (⌊c + w / √(2 * π) * z⌋ : ℤ) ∂stdNormal :=
  (hasSum_floorGaussian c hw φ).unique (hasSum_floor c _ φ)

/-- An integer can be added before or after taking the integer part. -/
theorem floorGaussian_add_int (c : ℝ) (k : ℤ) (hw : 0 ≤ w) :
    floorGaussian N (c + k) w = (floorGaussian N c w).map fun r : ZMod N => r + (k : ZMod N) := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, ex_floorGaussian _ hw, ex_floorGaussian _ hw]
  refine integral_congr fun z => ?_
  rw [add_right_comm, Int.floor_add_intCast, Int.cast_add]

/-- The integer part of `z` can be read off from that of `M z`. -/
theorem floorGaussian_refine (M : ℕ) [NeZero M] (c : ℝ) (hw : 0 ≤ w) :
    floorGaussian N c w = (floorGaussian (N * M) (M * c) (M * w)).map fun r => ((r.val / M : ℕ) : ZMod N) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have quotient (x : ℤ) : (((x : ZMod (N * M)).val / M : ℕ) : ZMod N) = ((x / M : ℤ) : ZMod N) := by
    rw [← Int.cast_natCast, Int.natCast_ediv, ZMod.val_intCast, Int.emod_def, sub_eq_add_neg,
      show -(((N * M : ℕ) : ℤ) * (x / (N * M : ℕ))) = -(N * (x / (N * M : ℕ))) * M by push_cast; ring,
      Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.2 (NeZero.ne M))]
    simp
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, ex_floorGaussian _ hw, ex_floorGaussian _ (by positivity)]
  refine integral_congr fun z => ?_
  rw [quotient, ← Int.floor_div_natCast, mul_div_assoc, mul_assoc, ← mul_add, mul_div_cancel_left₀ _ hM]

/-- Widening a Gaussian by a factor `s` lowers its density by at most that factor. -/
private theorem integral_le_mul_integral_widen {g : ℝ → ℝ} (hg : Measurable g) (g0 : ∀ z, 0 ≤ g z) (g1 : ∀ z, g z ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) : ∫ z, g z ∂stdNormal ≤ s * ∫ z, g (s * z) ∂stdNormal := by
  have pos : 0 < s := by linarith
  have hgs : Measurable fun z => g (s * z) := by fun_prop
  have change := integral_comp_affine (f := fun x => normalPDF x * g x) (measurable_normalPDF.mul hg) pos.ne' 0
  rw [abs_of_pos pos, eq_inv_mul_iff_mul_eq₀ pos.ne'] at change
  rw [integral_stdNormal hg, integral_stdNormal hgs, ← change]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (normalPDF_pos _).le (g0 _))
    ((integrable_stdNormal_iff hgs).1 (.of_bounded hgs fun _ => (abs_of_nonneg (g0 _)).trans_le (g1 _)))
    (.of_forall fun x => ?_)) pos.le
  have wider : x ^ 2 ≤ (s * x) ^ 2 := mul_pow s x 2 ▸ le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ hs)
  simp only [add_zero, normalPDF_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (exp_le_exp.2 (by linarith)) (sqrt_nonneg _)) (g0 _)

/-- Widening a Gaussian slightly changes it slightly. -/
theorem close_floorGaussian_mul_sqrt (c : ℝ) (hw : 0 ≤ w) {ν : ℝ} (hν : 1 ≤ ν) :
    Close (ν - 1) (floorGaussian N c (w * √ν)) (floorGaussian N c w) := by
  classical
  have one : 1 ≤ √ν := one_le_sqrt.2 hν
  have root : √ν ≤ ν := (le_mul_of_one_le_left (sqrt_nonneg ν) one).trans_eq (mul_self_sqrt (by linarith))
  refine (close_of_pr_le fun E => ?_).symm
  have le : (floorGaussian N c w).pr E ≤ √ν * (floorGaussian N c (w * √ν)).pr E := by
    have floor : Measurable fun z : ℝ => ⌊c + w / √(2 * π) * z⌋ := by fun_prop
    rw [Law.pr_eq, Law.pr_eq, ex_floorGaussian _ hw, ex_floorGaussian _ (by positivity)]
    simp only [mul_div_right_comm w √ν, mul_assoc]
    exact integral_le_mul_integral_widen (g := fun z => if E (⌊c + w / √(2 * π) * z⌋ : ℤ) then 1 else 0)
      (Measurable.comp (g := fun x : ℤ => if E x then (1 : ℝ) else 0) (fun _ _ => trivial) floor)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) one
  have := mul_le_mul_of_nonneg_left ((floorGaussian N c (w * √ν)).pr_le_one E) (sub_nonneg.2 one)
  linarith

end LatticeGap
