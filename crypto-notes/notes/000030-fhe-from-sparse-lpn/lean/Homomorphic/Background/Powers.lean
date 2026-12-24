import Homomorphic.Background.Vectors
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Limits

/-! # Powers of two, rational powers and their growth -/

noncomputable section
namespace Homomorphic
open Complexity Filter Real

theorem two_pow_rpow (r : ℕ) (x : ℝ) : ((2 ^ r : ℕ) : ℝ) ^ x = (2 ^ x) ^ r := by simp [rpow_pow_comm]

theorem logb_two_pow (r : ℕ) : logb 2 ((2 ^ r : ℕ) : ℝ) = r := by simp

/-- What holds for all large `r` holds for `r = ⌈log n⌉`, for all large `n`. -/
theorem eventually_clog {P : ℕ → Prop} (h : ∀ᶠ r in atTop, P r) : ∀ᶠ n in atTop, P (Nat.clog 2 n) :=
  (Nat.tendsto_clog_atTop one_lt_two).eventually h

/-- A larger base beats any polynomial factor. -/
theorem eventually_mul_pow_le {x y : ℝ} (pos : 0 < x) (lt : x < y) (C : ℝ) (j : ℕ) : ∀ᶠ r : ℕ in atTop, C * r ^ j * x ^ r ≤ y ^ r := by
  have small := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt j ((norm_of_nonneg pos.le).trans_lt lt)
  filter_upwards [(small.const_mul_left C).eventuallyLE] with r h
  rw [norm_of_nonneg (pow_pos (pos.trans lt) r).le, ← mul_assoc] at h
  exact (le_norm_self _).trans h

theorem eventually_poly_le {y : ℝ} (lt : 1 < y) (C : ℝ) (j : ℕ) : ∀ᶠ r : ℕ in atTop, C * r ^ j ≤ y ^ r := by
  simpa only [one_pow, mul_one] using eventually_mul_pow_le one_pos lt C j

/-- If `j` factors `ρ` halve a number, then `j log X` factors divide it by `X`. -/
theorem pow_le_one_div {ρ : ℝ} {j X M : ℕ} (nonneg : 0 ≤ ρ) (half : ρ ^ j ≤ 1 / 2) (pos : 0 < X) (many : X ^ j ≤ 2 ^ M) :
    ρ ^ M ≤ 1 / X := by
  refine le_of_pow_le_pow_left₀ (n := j) (by rintro rfl; norm_num at half) (by positivity) ?_
  calc (ρ ^ M) ^ j ≤ (1 / 2) ^ M := by rw [pow_right_comm]; gcongr
    _ ≤ (1 / X) ^ j := by rw [one_div_pow, one_div_pow]; gcongr 1 / ?_; exact_mod_cast many

variable {α : Type} {e : α → Tree} {c n : α → ℕ} {μ : ℚ}

@[ptime] theorem pbound_two_pow_clog (hn : PTime e n) : PBound e fun a => 2 ^ Nat.clog 2 (n a) :=
  (show PTime e fun a => 2 * (n a + 1) by ptime).pbound.of_le fun a =>
    (Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 (Nat.le_succ _))).trans (Nat.pow_clog_lt_mul one_lt_two (Nat.succ_pos _)).le

theorem mul_rpow_pow_den (nonneg : 0 ≤ μ) (c n : ℕ) : (c * (n : ℝ) ^ (μ : ℝ)) ^ μ.den = (c ^ μ.den * n ^ μ.num.toNat : ℕ) := by
  have : (μ : ℝ) * μ.den = (μ.num.toNat : ℕ) := by
    rw [← Int.cast_natCast μ.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 nonneg)]
    exact_mod_cast Rat.mul_den_eq_num μ
  rw [mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul n.cast_nonneg, this, rpow_natCast]
  norm_cast

/-- Rational powers can be rounded in polynomial time, by taking an integer root. This is why `μ` has to be rational. -/
theorem ptime_floor_rpow (nonneg : 0 ≤ μ) (hc : PTime e c) (hn : PTime e n) : PTime e fun a => ⌊c a * (n a : ℝ) ^ (μ : ℝ)⌋₊ := by
  refine .congr (f := fun a => Nat.nthRoot μ.den (c a ^ μ.den * n a ^ μ.num.toNat)) (by ptime) fun a => eq_of_forall_le_iff fun x => ?_
  rw [Nat.le_nthRoot_iff μ.den_nz, Nat.le_floor_iff (by positivity), ← pow_le_pow_iff_left₀ x.cast_nonneg (by positivity) μ.den_nz,
    mul_rpow_pow_den nonneg]
  norm_cast

theorem ptime_ceil_rpow (nonneg : 0 ≤ μ) (hc : PTime e c) (hn : PTime e n) : PTime e fun a => ⌈c a * (n a : ℝ) ^ (μ : ℝ)⌉₊ := by
  have test (a) (x : ℕ) : ⌈c a * (n a : ℝ) ^ (μ : ℝ)⌉₊ ≤ x ↔ c a ^ μ.den * n a ^ μ.num.toNat ≤ x ^ μ.den := by
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) μ.den_nz, mul_rpow_pow_den nonneg]
    norm_cast
  have power : PTime e fun a => c a ^ μ.den * n a ^ μ.num.toNat := by ptime
  exact .of_pdec_le (PDec.congr (p := fun x : Σ _ : α, ℕ => c x.1 ^ μ.den * n x.1 ^ μ.num.toNat ≤ x.2 ^ μ.den) (by ptime)
    fun x => test x.1 x.2) (power.pbound.of_le fun a => (test a _).2 (Nat.le_self_pow μ.den_nz _))

end Homomorphic
