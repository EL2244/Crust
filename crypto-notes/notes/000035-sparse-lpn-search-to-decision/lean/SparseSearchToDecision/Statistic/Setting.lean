import SparseSearchToDecision.Statistic.Circuits
import SparseSearchToDecision.Statistic.Likelihood

/-!
# The numbers of Section 7

The standing assumptions of the section hold in the range (5.1), and there all its sizes are `n ^ O(L)`.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Filter

variable {n m k t L : ℕ} {P : Predicate k}

/-- The paper's `C₁ q`, where `C₁ = (2 + C_P)²`. -/
def crossRate (P : Predicate k) (n t L : ℕ) : ℝ := (2 + rarity P) ^ 2 * closedBound k t n (2 * k * L)

theorem crossRate_nonneg (P : Predicate k) (n t L : ℕ) : 0 ≤ crossRate P n t L :=
  mul_nonneg (sq_nonneg _) (closedBound_nonneg _ _ _ _)

/-- What Section 7 assumes throughout, of the predicate and of the parameters. -/
structure Setting (P : Predicate k) (n m t L : ℕ) : Prop where
  nonconstant : ∃ z z', P z ≠ P z'
  immune : CorrelationImmune (t - 1) P
  large : 2 * k ^ 2 ≤ n
  rarity_le : rarity P ≤ n
  L_pos : 0 < L
  rare : m * L * crossRate P n t L ≤ 1 / 256

theorem eventually_setting (nonconstant : ∃ z z', P z ≠ P z') (immune : CorrelationImmune (t - 1) P) :
    ∀ᶠ C in atTop, ∀ n m b L, InRange C t n m b L → Setting P n m t L := by
  have pos : 0 < (2 + rarity P) ^ 2 := pow_pos (by linarith [rarity_nonneg P]) 2
  filter_upwards [eventually_ge_atTop (2 * k ^ 2), eventually_ge_atTop ⌈rarity P⌉₊,
    eventually_closedBound_le k t (ε := 1 / 256 / (2 + rarity P) ^ 2) (div_pos (by norm_num) pos)]
    with C large rarity_le rare n m b L range
  refine ⟨nonconstant, immune, large.trans range.large, Nat.ceil_le.1 (rarity_le.trans range.large), range.L_pos, ?_⟩
  rw [crossRate]
  linarith [(le_div_iff₀ pos).1 (rare n m b L range)]

/-- Covers are rare enough for Proposition 5.7. -/
theorem Setting.covers_rare (setting : Setting P n m t L) {ℓ : ℕ} (le : ℓ ≤ m) :
    ℓ * L * closedBound k t n (2 * k * L) ≤ 1 / 64 := by
  have nonneg := closedBound_nonneg k t n (2 * k * L)
  have slower : closedBound k t n (2 * k * L) ≤ crossRate P n t L :=
    le_mul_of_one_le_left nonneg (one_le_pow₀ (by linarith [rarity_nonneg P]))
  calc _ ≤ m * L * crossRate P n t L := by gcongr
    _ ≤ 1 / 64 := setting.rare.trans (by norm_num)

/-- The paper's `R`. The cleaning removes all correlations above `1 / R`. -/
def resolution (n m k b L : ℕ) : ℕ := 8 * (b * m) ^ L * (n ^ (k + 1)) ^ (L + 1)

theorem resolution_pos {b : ℕ} (n_pos : 0 < n) (m_pos : 0 < m) (b_pos : 0 < b) : 0 < resolution n m k b L := by
  unfold resolution
  positivity

/-- The extra gates are `n ^ O(L)`, and so is the inverse of the margin by which the statistic varies. -/
theorem eventually_sizes (k t : ℕ) : ∀ᶠ C in atTop, ∀ n m b L, InRange C t n m b L →
    overhead n m k L + 1 ≤ n ^ (C * L) ∧
      (2 ^ L * (resolution n m k b L + 1)) ^ 2 * (2 * (b * m) ^ L) ≤ n ^ (C * L) := by
  filter_upwards [eventually_ge_atTop (10 * k + 10 * t + 100)] with C large n m b L range
  have ⟨C_le, _, L_pos, _, b_le, _⟩ := range
  have two_le := range.two_le
  have m_le : m ≤ n ^ t := range.m_le (by omega)
  have raise {x j : ℕ} (e : ℕ) (base : x ≤ n ^ e) (exponent : j ≤ 2 * L) : x ^ j ≤ (n ^ L) ^ (2 * e) :=
    calc x ^ j ≤ (n ^ e) ^ j := Nat.pow_le_pow_left base j
      _ ≤ (n ^ e) ^ (2 * L) := Nat.pow_le_pow_right (Nat.pow_pos (by omega)) exponent
      _ = (n ^ L) ^ (2 * e) := by ring
  -- Everything is now bounded by a constant power of `n ^ L`.
  have : 2 ^ L ≤ n ^ L := Nat.pow_le_pow_left two_le L
  have : (b * m) ^ L ≤ _ := raise (t + 1) (by pow_bound) (by omega)
  have : (m + 1) ^ (L + 1) ≤ _ := raise (t + 2) (by pow_bound) (by omega)
  have : (n ^ k * 2) ^ L ≤ _ := raise (k + 1) (by pow_bound) (by omega)
  have : (n ^ k * 2) ^ (L + 1) ≤ _ := raise (k + 1) (by pow_bound) (by omega)
  have : (n ^ (k + 1)) ^ (L + 1) ≤ _ := raise (k + 1) le_rfl (by omega)
  have n_le : n ≤ n ^ L := Nat.le_self_pow L_pos.ne' n
  have : 2 ≤ n ^ L := two_le.trans n_le
  have : k ≤ n ^ L := le_trans (by omega) n_le
  have : L ≤ n ^ L := (range.L_le (by omega)).trans n_le
  rw [pow_mul' n C L]
  unfold overhead coverTestSize tableSize resolution
  exact ⟨by pow_bound, by pow_bound⟩

/-- The statistic is a component of degree `j ≤ L` divided by `2 ^ j (R + 1)`. This leaves a margin of `1 / T`. -/
theorem scaled_margin_le {j b R T : ℕ} (small : j ≤ L) (m_pos : 0 < m) (b_pos : 0 < b)
    (wide : (2 ^ L * (R + 1)) ^ 2 * (2 * (b * m) ^ L) ≤ T) :
    (2 ^ j * (R + 1) : ℝ) ^ 2 / T ≤ 1 / (2 * (b * m) ^ L) := by
  have T_pos : 0 < T := lt_of_lt_of_le (by positivity) wide
  have degree : (2 : ℝ) ^ j ≤ 2 ^ L := pow_le_pow_right₀ one_le_two small
  rw [div_le_div_iff₀ (Nat.cast_pos.2 T_pos) (by positivity), one_mul]
  calc _ ≤ (2 ^ L * (R + 1) : ℝ) ^ 2 * (2 * (b * m) ^ L) := by gcongr (?_ * _) ^ 2 * _
    _ ≤ T := mod_cast wide

end SparseSearchToDecision.Statistic
