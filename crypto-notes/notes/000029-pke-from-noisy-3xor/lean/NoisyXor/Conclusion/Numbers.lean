import NoisyXor.ExactStatements
import NoisyXor.Levels

/-! # Real exponents, at lengths that are powers of two -/

noncomputable section
namespace NoisyXor
open Filter

theorem two_pow_le_rpow {a u : ℕ} {s : ℝ} (h : a ≤ u * s) : ((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) ^ s := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem exists_div_le {δ : ℝ} (pos : 0 < δ) : ∃ r > 0, ∀ u : ℕ, (u / r : ℕ) ≤ u * δ := by
  have enough : 1 ≤ ⌈1 / δ⌉₊ * δ := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  refine ⟨⌈1 / δ⌉₊, Nat.ceil_pos.2 (by positivity), fun u => ?_⟩
  calc _ ≤ (u / ⌈1 / δ⌉₊ : ℕ) * (⌈1 / δ⌉₊ * δ) := le_mul_of_one_le_right (Nat.cast_nonneg _) enough
    _ ≤ _ := (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self u _) pos.le)

theorem exists_stretch_le_power {s : ℝ} (hs : 1 < s) : ∃ d > 0, ∀ u, stretch d u ≤ power s u := by
  obtain ⟨d, hd, small⟩ := exists_div_le (sub_pos.2 hs)
  exact ⟨d, hd, fun u => (Nat.cast_le (α := ℝ)).1
    ((two_pow_le_rpow (by rw [Nat.cast_add]; linarith [small u])).trans (Nat.le_ceil _))⟩

theorem power_le (s : ℝ) (u : ℕ) : power s u ≤ 2 ^ (⌈s⌉₊ * u) := by
  rw [power, Nat.ceil_le, pow_mul', Nat.cast_pow (2 ^ u), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast u.two_pow_pos) (Nat.le_ceil s)

theorem tiny_le_inversePower (k i : ℕ) {d : ℕ} (hd : 0 < d) : ∀ᶠ u in atTop, tiny k d u ≤ inversePower i u := by
  filter_upwards [linear_le_two_pow i (show 0 < 20 * d * (k + 1) by positivity)] with u small
  rw [tiny, inversePower, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (le_trans (by nlinarith) small))

variable {Q : ℕ → ℕ → Prop}

theorem holds_polynomial (h : ∀ c : ℕ, ∀ᶠ n in atTop, Q n (n ^ c)) : Hardness.polynomial.Holds fun u => Q (2 ^ u) :=
  fun c => ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (h c)).mono fun u h => by rwa [pow_mul']

theorem holds_subexponential {δ : ℝ} (pos : 0 < δ) (mono : ∀ n S S', S' ≤ S → Q n S → Q n S')
    (h : ∀ᶠ n : ℕ in atTop, Q n (2 ^ ⌊(n : ℝ) ^ δ⌋₊)) : Hardness.subexponential.Holds fun u => Q (2 ^ u) :=
  let ⟨r, hr, small⟩ := exists_div_le pos
  ⟨r, hr, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h).mono fun u =>
    mono _ _ _ (two_pow_le (Nat.le_floor (two_pow_le_rpow (small u))))⟩

end NoisyXor
