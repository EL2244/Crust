import LatticeGap.Gaussian.Floor
import LatticeGap.Sampling.Gaussian
import LatticeGap.Sampling.Width
/-!
# Sampling the integer part of a real Gaussian (Section 7.3)

Scale everything up by a large factor. Then the centre is an integer, and the integer part of the real Gaussian is
almost a discrete Gaussian, which we can sample.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography MeasureTheory Real

/-- On `[x, x + 1]` a Gaussian of deviation `σ ≥ S + 1` is nearly as high as one of deviation `S` at `x`. -/
private theorem gaussianWeight_le {S σ x z : ℝ} (hS : 0 < S) (hσ : S + 1 ≤ σ) (low : x ≤ z * σ) (high : z * σ ≤ x + 1) :
    (1 - 1 / σ) * gaussianWeight S x ≤ exp (-z ^ 2 / 2) := by
  have pos : 0 < σ := by linarith
  obtain ⟨y, rfl⟩ : ∃ y, x = S * y := ⟨x / S, (mul_div_cancel₀ _ hS.ne').symm⟩
  have step : (z * σ - S * y) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have cauchy : z ^ 2 * σ * σ ≤ (σ * y ^ 2 + 1) * σ :=
    calc z ^ 2 * σ * σ ≤ (S * y ^ 2 + (z * σ - S * y) ^ 2) * (S + 1) := by
          linarith [mul_nonneg hS.le (sq_nonneg (y - (z * σ - S * y)))]
      _ ≤ _ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)) step) hσ
          (by linarith) (by positivity)
  have square : z ^ 2 - y ^ 2 ≤ 1 / σ := (le_div_iff₀ pos).2 (by linarith [le_of_mul_le_mul_right cauchy pos])
  rw [gaussianWeight_eq, inv_mul_cancel_left₀ hS.ne']
  refine (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [one_div_pos.2 pos]

private theorem discreteGaussianMass_le {S σ : ℝ} (hS : 0 < S) (low : S + 1 ≤ σ) (high : σ ≤ S + 2) (x : ℤ) :
    (1 - 3 / σ) * discreteGaussianMass S x ≤ stdNormal.real {z | ⌊σ * z⌋ = x} := by
  have pos : 0 < σ := by linarith
  have root := sqrt_two_pi_pos
  have cell : {z : ℝ | ⌊σ * z⌋ = x} = Set.Ico (x / σ) ((x + 1) / σ) := Set.ext fun z => by
    rw [Set.mem_Ico, div_le_iff₀' pos, lt_div_iff₀' pos]
    exact Int.floor_eq_iff
  have ordered : (x : ℝ) / σ ≤ (x + 1) / σ := div_le_div_of_nonneg_right (by linarith) pos.le
  have factor : 1 - 3 / σ ≤ (1 - 1 / σ) * (S / σ) := by
    rw [one_sub_div pos.ne', ← mul_div_assoc, one_sub_mul, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [(div_le_one pos).2 (by linarith : S ≤ σ)]) pos.le
  have mass : discreteGaussianMass S x ≤ gaussianWeight S x / (S * √(2 * π)) :=
    div_le_div_of_nonneg_left (exp_pos _).le (mul_pos hS root) (le_tsum_gaussianWeight hS)
  rw [cell, stdNormal_real_Ico ordered, normalCDF_sub]
  calc (1 - 3 / σ) * discreteGaussianMass S x
      ≤ (1 - 1 / σ) * (S / σ) * (gaussianWeight S x / (S * √(2 * π))) :=
        mul_le_mul factor mass (discreteGaussianMass_pos hS x).le
          (mul_nonneg (sub_nonneg.2 ((div_le_one pos).2 (by linarith))) (div_pos hS pos).le)
    _ = ∫ _ in (x / σ)..((x + 1) / σ), (1 - 1 / σ) * gaussianWeight S x / √(2 * π) := by
        rw [intervalIntegral.integral_const, ← sub_div, add_sub_cancel_left, smul_eq_mul]
        field_simp
    _ ≤ _ := intervalIntegral.integral_mono_on ordered intervalIntegrable_const
        (continuous_normalPDF.intervalIntegrable _ _) fun z hz => normalPDF_def z ▸ div_le_div_of_nonneg_right
          (gaussianWeight_le hS low ((div_le_iff₀ pos).1 hz.1) ((le_div_iff₀ pos).1 hz.2)) root.le

/-- The integer part of a wide real Gaussian is nearly a discrete Gaussian. -/
private theorem close_discreteGaussianMod (N : ℕ) [NeZero N] {S w : ℝ} (hS : 0 < S) (hw : 0 ≤ w)
    (low : S + 1 ≤ w / √(2 * π)) (high : w / √(2 * π) ≤ S + 2) :
    Close (3 / (w / √(2 * π))) (discreteGaussianMod N S) (floorGaussian N 0 w) := by
  classical
  refine close_of_pr_le fun E => ?_
  have le : (1 - 3 / (w / √(2 * π))) * (discreteGaussianMod N S).pr E ≤ (floorGaussian N 0 w).pr E := by
    rw [Law.pr_eq, Law.pr_eq]
    refine hasSum_le (fun x => ?_) ((hasSum_discreteGaussianMod (NeZero.pos N) hS _).mul_left _)
      (hasSum_floorGaussian 0 hw _)
    simp only [zero_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (discreteGaussianMass_le hS low high x) (by split_ifs <;> norm_num)
  have := mul_le_of_le_one_right (div_nonneg zero_le_three (by linarith : 0 ≤ w / √(2 * π)))
    ((discreteGaussianMod N S).pr_le_one E)
  linarith

/-- The discrete Gaussian that stands in for the width `w`, at the precision `κ`. -/
private def standIn (w : ℝ) (κ : ℕ) : Law ℤ :=
  truncatedGaussian (⌊w / √(2 * π)⌋₊ - 1 : ℕ) (2 * κ * (⌊w / √(2 * π)⌋₊ - 1))

private theorem close_standIn (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 ≤ w) {κ : ℕ}
    (wide : w = 0 ∨ 2 * 2 ^ κ ≤ w / √(2 * π)) :
    Close (5 / 2 ^ κ) ((standIn w κ).map Int.cast) (floorGaussian N 0 w) := by
  obtain rfl | wide := wide
  · refine .of_eq (Law.ext' fun φ => ?_) (by positivity)
    simp [standIn, ex_truncatedGaussian, ex_floorGaussian]
  have one : (1 : ℝ) ≤ 2 ^ κ := one_le_pow₀ one_le_two
  obtain ⟨S, eq⟩ : ∃ S, ⌊w / √(2 * π)⌋₊ = S + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 (by linarith)).ne'
  obtain ⟨low, high⟩ := (Nat.floor_eq_iff (by linarith)).1 eq
  push_cast at low high
  have hS : (0 : ℝ) < S := by linarith
  have tail : gaussianWeight S ((2 * κ * S : ℕ) + 1) ≤ 1 / 2 ^ κ := by
    have far : 2 * κ ≤ (S : ℝ)⁻¹ * ((2 * κ * S : ℕ) + 1) := (le_inv_mul_iff₀ hS).2 (by push_cast; linarith)
    have square : (κ : ℝ) ≤ κ ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero κ
    rw [gaussianWeight_eq]
    refine (exp_le_exp.2 ?_).trans (exp_neg_le_half_pow κ)
    linarith [pow_le_pow_left₀ (by positivity) far 2, sq_nonneg (κ : ℝ)]
  have small : 3 / (w / √(2 * π)) ≤ 3 / 2 ^ κ := div_le_div_of_nonneg_left zero_le_three (by positivity) (by linarith)
  rw [standIn, eq, Nat.add_sub_cancel]
  refine ((close_truncatedGaussian (NeZero.pos N) hS _).symm.trans
    (close_discreteGaussianMod N hS hw low (by linarith))).mono ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left tail zero_le_two) small).trans_eq (by ring)

variable {α : Type} {e : α → Tree} {N : α → ℕ} {c : α → ℚ} {w : α → ℝ}

private theorem papprox_standIn {κ : α → ℕ} (hw : PWidth e w) (hκ : PTime e κ) :
    PApprox e fun a => (standIn (w a) (κ a)).map Binary.mk :=
  papprox_truncatedGaussian (t := fun a => 2 * κ a) (hw.floor.subNat (.const 1)) (by polytime)

theorem papprox_floorGaussian [∀ a, NeZero (N a)] (hN : BTime e N) (hc : BTime e c) (hw : PWidth e w) :
    PApprox e fun a => (floorGaussian (N a) (c a) (w a)).map Binary.mk := by
  -- The scale `M` clears the denominator of the centre, and makes the Gaussian wide.
  obtain ⟨M, hM, pos, whole, wide⟩ : ∃ M : α → ℕ → ℕ, BTime (ext e fun _ => ℕ) (fun p => M p.1 p.2) ∧
      (∀ a κ, NeZero (M a κ)) ∧ (∀ a κ, ∃ k : ℤ, M a κ * c a = k) ∧
      ∀ a κ, M a κ * w a = 0 ∨ 2 * 2 ^ κ ≤ M a κ * w a / √(2 * π) := by
    obtain ⟨K, hK, scale⟩ := hw.exists_scale
    refine ⟨fun a κ => 2 * 2 ^ κ * K a * (c a).den, by polytime,
      fun a κ => ⟨by have := (scale a).1; have := (c a).den_pos; positivity⟩,
      fun a κ => ⟨2 * 2 ^ κ * K a * (c a).num, by push_cast; rw [← Rat.mul_den_eq_num]; ring⟩,
      fun a κ => (scale a).2.imp (fun h => by rw [h, mul_zero]) fun h => ?_⟩
    refine (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (c a).den_pos) h)).trans_eq ?_
    push_cast
    ring
  have draw := papprox_standIn ((hw.pull _ ptree_ext).nat_mul hM) (κ := fun p => p.2) .var
  refine papprox_of_limit (fun a κ => (standIn (M a κ * w a) κ).map fun x =>
      Binary.mk ((((x + ⌊M a κ * c a⌋ : ℤ) : ZMod (N a * M a κ)).val / M a κ : ℕ) : ZMod (N a))) 5
    (draw.map (f := fun (p : Σ _ : α, ℕ) (x : Binary ℤ) => Binary.mk
      ((((x.val + ⌊M p.1 p.2 * c p.1⌋ : ℤ) : ZMod (N p.1 * M p.1 p.2)).val / M p.1 p.2 : ℕ) : ZMod (N p.1)))
      (by polytime)) fun a κ => ?_
  obtain ⟨k, hk⟩ := whole a κ
  have nonneg : 0 ≤ M a κ * w a := mul_nonneg (Nat.cast_nonneg _) (hw.nonneg a)
  rw [floorGaussian_refine (M a κ) _ (hw.nonneg a), show (M a κ * c a : ℝ) = 0 + k by rw [zero_add]; exact_mod_cast hk,
    floorGaussian_add_int _ _ nonneg, hk, Int.floor_intCast, Law.map_map, Law.map_map, Nat.cast_ofNat]
  simp only [Int.cast_add]
  exact (close_standIn (N a * M a κ) nonneg (wide a κ)).map fun r : ZMod (N a * M a κ) =>
    Binary.mk (((r + k).val / M a κ : ℕ) : ZMod (N a))

end LatticeGap
