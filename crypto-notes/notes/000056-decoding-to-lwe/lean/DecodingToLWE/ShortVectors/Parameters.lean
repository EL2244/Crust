import DecodingToLWE.Statements
import Shared.LinearAlgebra.GrowthTactic

/-! # The parameters of Corollary 12.2

The lattice has rank N, about 8 u ^ (1 + ε), and its planted vector has weight w, about u ^ (ε / 2). The radius
r = N ^ (1/2 - ε) √(w + 1) has r² = O(u ^ (1 - ε / 2)), which leaves room for the factor log N in the count of short vectors. -/

noncomputable section
namespace DecodingToLWE.ShortVectors
open Filter Real
variable {ε : ℝ}

/-- The radius `r` up to which there is no vector but the planted one. -/
abbrev latticeRadius (ε : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 2 - ε) * √(latticeWeight ε N + 1)

/-- The length of the lists in Short-Lists, with ε / 2 in place of ε. -/
abbrev listLength (ε : ℝ) (N : ℕ) : ℕ := ⌈(latticeRows ε N : ℝ) ^ (1 + ε / 2)⌉₊

/-- What the proof needs of the rank `N`, of `u` rows, of `w` lists of length `B`, and of the radius `r`. -/
structure Fits (N u w B : ℕ) (r : ℝ) : Prop where
  weight_pos : 0 < w
  length_pos : 0 < B
  lists_fit : w * B ≤ N - 1
  rows_lt : u < N
  rank_le : N ≤ u ^ 2
  planted_le : √(w + 1) ≤ r
  radius_lt : 2 * r < N
  /-- The number of short vectors, times the probability that one of them lies in the lattice. -/
  union_bound : ((2 * N + 1) ^ ⌊r ^ 2⌋₊ : ℕ) * (2⁻¹ : ℝ) ^ u ≤ 2 ^ (-(u : ℝ) / 2)

theorem Fits.weight_le {N u w B : ℕ} {r : ℝ} (h : Fits N u w B r) : w ≤ N - 1 :=
  (Nat.le_mul_of_pos_right _ h.length_pos).trans h.lists_fit

theorem Fits.radius_nonneg {N u w B : ℕ} {r : ℝ} (h : Fits N u w B r) : 0 ≤ r := (sqrt_nonneg _).trans h.planted_le

theorem tendsto_rows (pos : 0 < ε) : Tendsto (latticeRows ε) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))

theorem rows_rpow_le (pos : 0 < ε) (N : ℕ) : (latticeRows ε N : ℝ) ^ (1 + ε) ≤ N / 8 := by
  rw [← le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity), ← one_div]
  exact Nat.floor_le (by positivity)

theorem union_bound_le {N u : ℕ} {r : ℝ} (h : r ^ 2 * log (2 * N + 1) ≤ u / 4) :
    ((2 * N + 1) ^ ⌊r ^ 2⌋₊ : ℕ) * (2⁻¹ : ℝ) ^ u ≤ 2 ^ (-(u : ℝ) / 2) := by
  push_cast
  rw [le_rpow_iff_log_le (by positivity) two_pos, log_mul (by positivity) (by positivity), log_pow, log_pow, log_inv]
  have floor := mul_le_mul_of_nonneg_right (Nat.floor_le (sq_nonneg r))
    (log_nonneg (le_add_of_nonneg_left (by positivity) : (1 : ℝ) ≤ 2 * N + 1))
  linarith [mul_le_mul_of_nonneg_left half_lt_log_two.le (Nat.cast_nonneg (α := ℝ) u)]

/-- The probability 2 ^ (-u / 2) that the gap fails is negligible. -/
theorem failure_negligible (pos : 0 < ε) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-(latticeRows ε N : ℝ) / 2) ≤ 1 / (N ^ c : ℕ) := by
  have exponent : 0 < 1 / (1 + ε) := by positivity
  unfold latticeRows
  generalize 1 / (1 + ε) = a at exponent ⊢
  growth

/-- The paper's parameters fit for all large ranks. -/
theorem eventually_fits (pos : 0 < ε) (half : ε < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, Fits N (latticeRows ε N) (latticeWeight ε N) (listLength ε N) (latticeRadius ε N) := by
  have lists : ∀ᶠ u : ℕ in atTop, 0 < ⌈(u : ℝ) ^ (ε / 2)⌉₊ ∧ 0 < ⌈(u : ℝ) ^ (1 + ε / 2)⌉₊ ∧
      (⌈(u : ℝ) ^ (ε / 2)⌉₊ * ⌈(u : ℝ) ^ (1 + ε / 2)⌉₊ : ℝ) < 8 * (u : ℝ) ^ (1 + ε) := by growth
  have sizes : ∀ᶠ N : ℕ in atTop, latticeRows ε N < N ∧ N ≤ latticeRows ε N ^ 2 ∧ 2 * latticeRadius ε N < N ∧
      latticeRadius ε N ^ 2 * log (2 * N + 1) ≤ latticeRows ε N / 4 := by
    -- All these are powers of N, since u is of the order N ^ a.
    have inverse : 1 / (1 + ε) * (1 + ε) = 1 := by field_simp
    have exponent : 0 < 1 / (1 + ε) := by positivity
    unfold latticeRadius latticeWeight latticeRows
    clear lists
    generalize 1 / (1 + ε) = a at inverse exponent ⊢
    have below : a < 1 := by linarith [mul_pos exponent pos]
    have above : 1 - ε < a := by linarith [mul_lt_mul_of_pos_right below pos]
    growth
  filter_upwards [(tendsto_rows pos).eventually lists, sizes, eventually_ge_atTop 1]
    with N ⟨weight, length, fit⟩ ⟨rows, rank, radius, few⟩ one
  refine ⟨weight, length, Nat.le_sub_one_of_lt ((Nat.cast_lt (α := ℝ)).1 ?_), rows, rank,
    le_mul_of_one_le_left (sqrt_nonneg _) (one_le_rpow (Nat.one_le_cast.2 one) (by linarith)), radius, union_bound_le few⟩
  rw [Nat.cast_mul]
  exact fit.trans_le (by linarith only [rows_rpow_le pos N])

end DecodingToLWE.ShortVectors
