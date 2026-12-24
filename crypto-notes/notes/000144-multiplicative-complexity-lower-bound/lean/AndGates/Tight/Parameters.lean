import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# The parameters of the cheap disperser

The inequalities that the construction needs, and the paper's powers of `n`, which meet them for all large `n`. Where the
paper has `O(j log n)` and `√(2N)`, we round up to the powers `c` and `u` of `n`. Its rank `R` is `2 l + 4` here.
-/

noncomputable section

namespace AndGates.Tight

open Filter Real

/-- The sizes of the parts of the construction. -/
structure Sizes where
  /-- The key has `s` bits. -/
  s : ℕ
  /-- Each bit of the key is a sum of `r` products. -/
  r : ℕ
  /-- The bilinear map of the key vanishes on no two independent subspaces of dimension `h`. -/
  h : ℕ
  /-- A test has dimension `l`. -/
  l : ℕ
  /-- Any `p` keys have independent masks. -/
  p : ℕ
  /-- The checksum detects changes in `j` symbols. -/
  j : ℕ
  /-- The checksum has `c` bits. -/
  c : ℕ
  /-- The final polynomial has degree less than `u²`. -/
  u : ℕ

/-- The sizes are good enough for a disperser on `n` bits for dimension `k`. -/
structure Sizes.Suffice (z : Sizes) (n k : ℕ) : Prop where
  pos : 0 < z.s
  /-- The union bound for the key. -/
  key : n * z.h + 2 * z.r ^ 2 * z.s < z.r * z.s * z.h
  /-- A subspace of dimension `k` is large enough to be spread out. -/
  dimension : 2 * z.h + z.h * (2 * z.l + 4) ≤ k
  /-- The union bound for the checksum. -/
  checksum : ((n + 1) / 2 * 7 + 1) ^ z.j < 2 ^ z.c
  /-- The union bound for the masks. -/
  masks : n * (z.l + 2) + z.l * z.p < z.j * z.p
  /-- The union bound for the polynomial. -/
  polynomial : n * (z.l + 2) + z.p < 2 ^ z.l
  /-- The polynomial has a coefficient for each input in a test. -/
  degree : 2 * 2 ^ z.l ≤ z.u * z.u

/-- The number of AND gates: for the key, its powers, the masked products, and the polynomial. -/
def Sizes.gates (z : Sizes) (n : ℕ) : ℕ := z.s * z.r + z.p * z.s ^ 2 + (n + 1) / 2 + (2 * z.u + 1) * (z.s + z.c) ^ 2

/-- The sizes for `n` input bits. -/
def sizes (n : ℕ) : Sizes where
  s := ⌈(n : ℝ) ^ (0.04 : ℝ)⌉₊
  r := ⌈(n + (n : ℝ) ^ (0.99 : ℝ) / 2) / ⌈(n : ℝ) ^ (0.04 : ℝ)⌉₊⌉₊
  h := ⌈7 * (n : ℝ) ^ (0.97 : ℝ)⌉₊
  l := ⌈1.1 * logb 2 n⌉₊
  p := ⌈(n : ℝ) ^ (0.9 : ℝ)⌉₊
  j := ⌈(n : ℝ) ^ (0.11 : ℝ)⌉₊
  c := ⌈(n : ℝ) ^ (0.12 : ℝ)⌉₊
  u := ⌈3 * (n : ℝ) ^ (0.55 : ℝ)⌉₊

variable {n : ℕ}

/-- The key takes `n + n^0.99 / 2` gates, up to rounding. -/
private theorem key_gates (pos : 0 < (sizes n).s) :
    n + (n : ℝ) ^ (0.99 : ℝ) / 2 ≤ (sizes n).r * (sizes n).s ∧
      ((sizes n).r - 1 : ℝ) * (sizes n).s < n + (n : ℝ) ^ (0.99 : ℝ) / 2 := by
  have pos : (0 : ℝ) < (sizes n).s := Nat.cast_pos.2 pos
  rw [← div_le_iff₀ pos, ← lt_div_iff₀ pos, sub_lt_iff_lt_add]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

/-- A test has between `n^1.1` and `2 n^1.1` points. -/
private theorem test_points (pos : 1 ≤ n) :
    (n : ℝ) ^ (1.1 : ℝ) ≤ 2 ^ (sizes n).l ∧ 2 ^ (sizes n).l ≤ (n : ℝ) ^ (1.1 : ℝ) * 2 := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 pos
  have log := logb_nonneg one_lt_two one
  have power : (n : ℝ) ^ (1.1 : ℝ) = 2 ^ (1.1 * logb 2 n) := by
    rw [mul_comm, rpow_mul zero_le_two, two_rpow_logb (by positivity)]
  rw [power, ← rpow_add_one two_ne_zero, ← rpow_natCast]
  exact ⟨rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _),
    rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one (by positivity)).le⟩

/-- The `n^0.99 / 2` spare gates of the key outweigh the loss in its union bound. -/
private theorem sizes_key : ∀ᶠ n : ℕ in atTop,
    n * (sizes n).h + 2 * (sizes n).r ^ 2 * (sizes n).s < (sizes n).r * (sizes n).s * (sizes n).h := by
  have large : ∀ᶠ n : ℕ in atTop,
      0 < (sizes n).s ∧ (2 * (sizes n).r ^ 2 * (sizes n).s : ℝ) < (n : ℝ) ^ (0.99 : ℝ) / 2 * (sizes n).h := by
    simp only [sizes]
    growth
  filter_upwards [large] with n ⟨pos, loss⟩
  have := mul_le_mul_of_nonneg_right (key_gates pos).1 (Nat.cast_nonneg (sizes n).h)
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  linarith

private theorem sizes_polynomial : ∀ᶠ n : ℕ in atTop,
    n * ((sizes n).l + 2) + (sizes n).p < 2 ^ (sizes n).l ∧ 2 * 2 ^ (sizes n).l ≤ (sizes n).u * (sizes n).u := by
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n * ((sizes n).l + 2) + (sizes n).p : ℝ) < (n : ℝ) ^ (1.1 : ℝ) ∧
      2 * ((n : ℝ) ^ (1.1 : ℝ) * 2) ≤ (sizes n).u * (sizes n).u := by
    simp only [sizes]
    growth
  filter_upwards [large] with n ⟨pos, below, above⟩
  have ⟨lower, upper⟩ := test_points pos
  exact ⟨mod_cast below.trans_le lower, mod_cast (mul_le_mul_of_nonneg_left upper zero_le_two).trans above⟩

theorem sizes_suffice : ∀ᶠ n : ℕ in atTop, (sizes n).Suffice n ⌈(n : ℝ) ^ (0.98 : ℝ)⌉₊ := by
  have large : ∀ᶠ n : ℕ in atTop, 0 < (sizes n).s ∧
      2 * (sizes n).h + (sizes n).h * (2 * (sizes n).l + 4) ≤ ⌈(n : ℝ) ^ (0.98 : ℝ)⌉₊ ∧
      ((n + 1) / 2 * 7 + 1) ^ (sizes n).j < 2 ^ (sizes n).c ∧
      n * ((sizes n).l + 2) + (sizes n).l * (sizes n).p < (sizes n).j * (sizes n).p := by
    simp only [sizes]
    growth
  filter_upwards [large, sizes_key, sizes_polynomial] with n ⟨pos, dimension, checksum, masks⟩ key ⟨polynomial, degree⟩
  exact { pos, key, dimension, checksum, masks, polynomial, degree }

/-- Apart from the key and the masked products, everything takes `O(n^0.98)` gates. -/
theorem sizes_gates : ∀ᶠ n : ℕ in atTop, (sizes n).gates n ≤ 3 * n / 2 + (n : ℝ) ^ (0.99 : ℝ) := by
  have large : ∀ᶠ n : ℕ in atTop, 0 < (sizes n).s ∧ (1 + (sizes n).s + (sizes n).p * (sizes n).s ^ 2 +
      (2 * (sizes n).u + 1) * ((sizes n).s + (sizes n).c) ^ 2 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) / 2 := by
    simp only [sizes]
    growth
  filter_upwards [large] with n ⟨pos, rest⟩
  have key := (key_gates pos).2
  have products := Nat.cast_div_le (α := ℝ) (m := n + 1) (n := 2)
  push_cast [Sizes.gates] at products ⊢
  linarith

end AndGates.Tight
