import LpnToLwe.Reduction.ThreeDimensions
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# The parameters of Theorem 1.1

Section 13. For the modulus `2 ^ J`, the determinant reader with minors of side `r` holds `2 ^ r²` bits and has size
`2 ^ O(r² + r J)`. It must hold a power of `n`, so `r` is of the order of `√(log n)`. It must also be smaller than `n`,
and this is where the bound `J = O(√(log n))` comes from.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Real

variable {φ C : ℝ}

/-- The side `r ≈ a √(log n)` of the minors, for a constant `a` so small that the determinant reader has size `n ^ α`
and order `δ √(log n)`. It still holds `n ^ β` bits. -/
theorem exists_side {J : ℕ → ℕ} (hJ : ∀ᶠ n : ℕ in atTop, J n ≤ C * √(logb 2 n)) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (c : ℕ) : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 9 ≤ r ∧ (4 * r + 6 : ℕ) ≤ δ * √(logb 2 n) ∧
      (2 ^ (264 * r ^ 2 + 88 * r * J n) : ℕ) ≤ (n : ℝ) ^ α ∧ (n : ℝ) ^ β ≤ (2 ^ r ^ 2 : ℕ) ∧
      Nat.log 2 (n ^ c) + 2 ≤ 2 ^ r := by
  obtain ⟨a, a_pos, a_one, aδ, aα⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ δ / 9 ∧ a ≤ α / (1056 + 176 * |C|) :=
    ⟨min 1 (min (δ / 9) (α / (1056 + 176 * |C|))), by positivity, by simp⟩
  rw [le_div_iff₀ (by positivity)] at aα
  refine ⟨a ^ 2, by positivity, ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, 9 ≤ a * √(logb 2 n) ∧ c * logb 2 n + 2 ≤ 2 ^ (a * √(logb 2 n)) := by growth
  filter_upwards [hJ, large, eventually_ge_atTop 1] with n hJ ⟨nine, rows⟩ hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have power (e : ℝ) : (n : ℝ) ^ e = 2 ^ (√(logb 2 n) ^ 2 * e) := by
    rw [sq_sqrt (logb_nonneg one_lt_two hn'), rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) (by positivity)]
  have x_nonneg := sqrt_nonneg (logb 2 n)
  generalize √(logb 2 n) = x at *
  replace hJ : J n ≤ |C| * x := hJ.trans (by gcongr; exact le_abs_self C)
  obtain ⟨r, lower, upper⟩ : ∃ r : ℕ, a * x ≤ r ∧ r ≤ 2 * (a * x) :=
    ⟨⌈a * x⌉₊, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  refine ⟨r, by exact_mod_cast nine.trans lower, ?_, ?_, ?_, ?_⟩
  · push_cast; linarith [mul_le_mul_of_nonneg_right aδ x_nonneg]
  · rw [power, Nat.cast_pow, ← rpow_natCast]
    push_cast
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    calc _ ≤ 264 * (2 * (a * x)) ^ 2 + 88 * (2 * (a * x)) * (|C| * x) := by gcongr
      _ = x ^ 2 * (a * (1056 * a + 176 * |C|)) := by ring
      _ ≤ _ := by gcongr x ^ 2 * ?_; exact le_trans (by gcongr; linarith) aα
  · rw [power, Nat.cast_pow, ← rpow_natCast _ (r ^ 2), ← mul_pow, mul_comm x]
    push_cast
    exact rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  · have log := natLog_two_le_logb (n ^ c)
    have := rpow_le_rpow_of_exponent_le one_le_two lower
    rw [Nat.cast_pow, logb_pow] at log
    rw [rpow_natCast] at this
    exact_mod_cast (by linarith : (Nat.log 2 (n ^ c) : ℝ) + 2 ≤ 2 ^ r)

/-- The three dimensions are `n ^ (β / 7)`, `n ^ (φ / 4)` and `√n`, and the noise level is `n ^ (-φ² / 40)`. -/
theorem LPNHard.threeDimensions (h : LPNHard φ) (h0 : 0 < φ) (h1 : φ < 1) {J : ℕ → ℕ}
    (hJ : ∀ᶠ n : ℕ in atTop, J n ≤ C * √(logb 2 n)) : ∃ α : ℝ, 0 < α ∧ ∀ δ : ℝ, 0 < δ → ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ p : ThreeDimensions (J n) (n ^ c) (n - 1) (n ^ (c + 1)) (1 / (n : ℝ) ^ ((c + 1) * 6)) ((n : ℝ) ^ (-α)),
        (4 * p.r + 6 : ℕ) ≤ δ * √(logb 2 n) := by
  obtain ⟨α, hα, pads, gates⟩ : ∃ α : ℝ, 0 < α ∧ 4 * α < φ / 4 * φ ∧ 8 * α < φ / 4 :=
    ⟨φ ^ 2 / 40, by positivity, by nlinarith, by nlinarith⟩
  refine ⟨α, hα, fun δ hδ c => ?_⟩
  obtain ⟨β, hβ, side⟩ := exists_side hJ hα hδ c
  have lpn {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, HardLPN ((n ^ (c + 1)) ^ 6) (1 / (n : ℝ) ^ ((c + 1) * 6))
      ⌈(n : ℝ) ^ e⌉₊ (n ^ (c + 1)) ((⌈(n : ℝ) ^ e⌉₊ : ℝ) ^ (-φ)) := (h.eventually he ((c + 1) * 6)).mono fun n hard =>
    (pow_mul n _ 6 ▸ hard _ (Nat.le_ceil _)).fewer (Nat.le_self_pow (by simp) _)
  have secret : ∀ᶠ n : ℕ in atTop, (⌈(n : ℝ) ^ (β / 7)⌉₊ : ℝ) ^ (-φ) ≤ 1 / 16 ∧
      (3 * δ + 4 * C) * √(logb 2 n) ≤ ⌈(n : ℝ) ^ (β / 7)⌉₊ ∧ (⌈(n : ℝ) ^ (β / 7)⌉₊ : ℝ) ^ 6 ≤ (n : ℝ) ^ β ∧
      (1 / 2) ^ ⌈(n : ℝ) ^ (β / 7)⌉₊ ≤ 1 / (n : ℝ) ^ ((c + 1) * 6) := by growth
  have dimensions : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ α⌉₊ ^ 3 * (⌈(n : ℝ) ^ (φ / 4)⌉₊ : ℝ) ^ (-φ) ≤ (n : ℝ) ^ (-α) ∧
      ⌈(n : ℝ) ^ α⌉₊ ^ 7 * ⌈(n : ℝ) ^ (φ / 4)⌉₊ * (⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ : ℝ) ^ (-φ) ≤ (n : ℝ) ^ (-α) ∧
      2 * ⌈(n : ℝ) ^ α⌉₊ ^ 5 * ⌈(n : ℝ) ^ (φ / 4)⌉₊ * ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ < n := by growth
  filter_upwards [side, hJ, lpn (e := β / 7) (by positivity), lpn (e := φ / 4) (by positivity),
    lpn (e := 1 / 2) (by positivity), secret, dimensions, eventually_ge_atTop 4]
    with n ⟨r, r_large, order, size, bits, rowBits⟩ hJ lpn lpn₁ lpn₂ ⟨rate, long, short, decrypts⟩
      ⟨padNoise, gateNoise, length⟩ hn
  have pos (e : ℝ) : 0 < ⌈(n : ℝ) ^ e⌉₊ := Nat.ceil_pos.2 (by positivity)
  have isRate (e : ℝ) : (⌈(n : ℝ) ^ e⌉₊ : ℝ) ^ (-φ) ∈ Set.Icc 0 1 :=
    ⟨by positivity, rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast pos e) (by linarith)⟩
  have : 0 < n ^ c ∧ n ^ c * 4 ≤ n ^ (c + 1) := ⟨by positivity, Nat.mul_le_mul_left _ hn⟩
  exact ⟨{
    r, Z := ⌈(n : ℝ) ^ α⌉₊, k := _, k₁ := _, k₂ := _, η₀ := _, η₁ := _, η₂ := _
    lpn, lpn₁, lpn₂, r_large, rowBits, decrypts, padNoise, gateNoise
    rate := ⟨(isRate _).1, rate⟩, rate₁ := isRate _, rate₂ := isRate _, k₁_pos := pos _, k₂_pos := pos _
    k_large := (Nat.cast_le (α := ℝ)).1 (by push_cast at order ⊢; linarith only [order, hJ, long])
    readerSize := Nat.cast_le.1 (size.trans (Nat.le_ceil _))
    room := by exact_mod_cast short.trans bits
    length := Nat.le_sub_one_of_lt length
    unknowns := (Nat.sub_le n 1).trans (Nat.le_self_pow (by simp) n)
    equations := by omega }, order⟩

/-- **Section 13.** LPN gives the hypothesis of Proposition 11.1, for `log Q ≤ C √(log n)`. -/
theorem smallErrors_of_lpn (h0 : 0 < φ) (h1 : φ < 1) (lpn : LPNHard φ) (C : ℝ) :
    SmallErrorsAreHardUpTo fun n => 2 ^ (C * √(logb 2 n)) := by
  intro J bound
  have hJ : ∀ᶠ n : ℕ in atTop, J n ≤ C * √(logb 2 n) :=
    bound.mono fun n h => (rpow_le_rpow_left_iff one_lt_two).1 (by rwa [rpow_natCast])
  obtain ⟨α, hα, parameters⟩ := lpn.threeDimensions h0 h1 hJ
  refine ⟨⟨α, hα, fun δ hδ c => ?_⟩, ?_⟩
  · filter_upwards [parameters δ hδ c, eventually_gt_atTop 0] with n ⟨p, order⟩ hn
    refine ⟨_, order, p.hasSmallErrors.mono (Nat.pow_le_pow_right hn c.le_succ) ?_⟩
    calc _ = 1 / (n : ℝ) ^ ((c + 1) * 4) := by push_cast; field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (Nat.one_le_cast.2 hn) (by omega))
  · have large : ∀ᶠ n : ℕ in atTop, C * √(logb 2 n) ≤ Nat.log 2 n := by growth
    filter_upwards [hJ, large, eventually_ne_atTop 0] with n hJ large hn
    exact Nat.pow_le_of_le_log hn (by exact_mod_cast hJ.trans large)

end LpnToLwe
