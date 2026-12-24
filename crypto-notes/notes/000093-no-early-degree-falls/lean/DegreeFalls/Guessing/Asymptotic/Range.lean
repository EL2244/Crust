import DegreeFalls.Guessing.Event
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Logb

/-!
# The range of Theorem 9.3

In this range the attacker can afford to guess only a small fraction of the variables, and every affordable bidegree has
total degree at most `Kr / (3M)`. Where the paper writes `o(1)`, we use explicit and generous constants.
-/

namespace DegreeFalls.MinRank
open Finset

/-- The range `K ≪ M ≪ Kr` and `Kr² ≤ M²`. -/
structure InRange (M K r : ℕ) : Prop where
  pos : 0 < M
  few_matrices : 10 ^ 7 * K ≤ M
  overdetermined : 10 ^ 7 * M ≤ K * r
  low_rank : K * r ^ 2 ≤ M ^ 2

/-- The exponent `θ` of the cost. -/
noncomputable def costExponent (M K r : ℕ) : ℕ := ⌊2 * K * r / (3 * M : ℝ) * Real.logb 2 (M / (max K r : ℕ))⌋₊

/-- The total degree `Kr / (3M)`, rounded down. -/
def topDegree (M K r : ℕ) : ℕ := K * r / (3 * M)

theorem pow_le_monomialsUpTo {ρ : ℝ} {n a : ℕ} (one_le : 1 ≤ ρ) (le : ρ * a ≤ n) : ρ ^ a ≤ monomialsUpTo n a := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · simp [monomialsUpTo]
  have a_le : a ≤ n := Nat.cast_le.1 ((le_mul_of_one_le_left a.cast_nonneg one_le).trans le)
  calc ρ ^ a ≤ (n / a : ℝ) ^ a := pow_le_pow_left₀ (by linarith) ((le_div_iff₀ (Nat.cast_pos.2 pos)).2 le) a
    _ ≤ n.choose a := Nat.div_pow_le_choose a_le
    _ ≤ monomialsUpTo n a := Nat.cast_le.2 (single_le_sum (fun _ _ => Nat.zero_le _) (self_mem_range_succ a))

namespace InRange
variable {M K r : ℕ} (h : InRange M K r)
include h

theorem small_rank : 10 ^ 7 * r ≤ M := by
  refine Nat.le_of_mul_le_mul_right ?_ h.pos
  linarith [Nat.mul_le_mul_right r h.overdetermined, h.low_rank]

theorem sizes_pos : 0 < K ∧ 0 < r := CanonicallyOrderedAdd.mul_pos.1 (by linarith [h.pos, h.overdetermined])

theorem large_topDegree : 10 ^ 6 ≤ topDegree M K r :=
  (Nat.le_div_iff_mul_le (by linarith [h.pos])).2 (by linarith [h.overdetermined, h.pos])

/-- The ratio `Kr / M` is at most `√K`. -/
theorem sq_topDegree_le : 9 * topDegree M K r ^ 2 ≤ K := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 2) h.pos)
  calc 9 * topDegree M K r ^ 2 * M ^ 2 = (topDegree M K r * (3 * M)) ^ 2 := by ring
    _ ≤ (K * r) ^ 2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 2
    _ = K * (K * r ^ 2) := by ring
    _ ≤ K * M ^ 2 := Nat.mul_le_mul_left K h.low_rank

theorem lt_topDegree_add_one : (K * r / (3 * M) : ℝ) < topDegree M K r + 1 := by
  have pos : 0 < 3 * M := by linarith [h.pos]
  rw [div_lt_iff₀' (by exact_mod_cast pos)]
  exact_mod_cast Nat.lt_mul_div_succ (K * r) pos

theorem le_topDegree {d : ℕ} (le : (d : ℝ) ≤ K * r / (3 * M)) : d ≤ topDegree M K r :=
  Nat.le_of_lt_add_one (by exact_mod_cast le.trans_lt h.lt_topDegree_add_one)

theorem max_pos : (0 : ℝ) < (max K r : ℕ) := Nat.cast_pos.2 (lt_max_of_lt_left h.sizes_pos.1)

theorem large_ratio : (10 ^ 7 : ℝ) ≤ M / (max K r : ℕ) := by
  have := h.few_matrices
  have := h.small_rank
  rw [le_div_iff₀ h.max_pos]
  exact_mod_cast (by omega : 10 ^ 7 * max K r ≤ M)

/-- The exponent `θ` is small against `K` and `r`. -/
theorem costExponent_le : 1000 * costExponent M K r ≤ min K r := by
  have large := h.large_ratio
  have M_pos : (0 : ℝ) < M := Nat.cast_pos.2 h.pos
  have product : (K * r : ℝ) * (M / (max K r : ℕ)) = (min K r : ℕ) * M := by
    rw [← Nat.cast_mul, ← min_mul_max K r, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ h.max_pos.ne']
  unfold costExponent
  generalize (M / (max K r : ℕ) : ℝ) = ρ at large product
  have log_le : Real.logb 2 ρ ≤ ρ / 1000 := by
    have := Real.logb_two_le_self (x := ρ / 2 ^ 11) (by linarith)
    rw [Real.logb_div (by linarith) (by norm_num), Real.logb_two_two_pow] at this
    push_cast at this
    linarith
  have log_nonneg : 0 ≤ Real.logb 2 ρ := Real.logb_nonneg one_lt_two (by linarith)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  calc (1000 * ⌊2 * K * r / (3 * M : ℝ) * Real.logb 2 ρ⌋₊ : ℝ)
    _ ≤ 1000 * (2 * K * r / (3 * M) * (ρ / 1000)) := by
      gcongr
      exact (Nat.floor_le (by positivity)).trans (by gcongr)
    _ = 2 / 3 * (K * r * ρ / M) := by field_simp
    _ ≤ (min K r : ℕ) := by
      rw [product, mul_div_cancel_right₀ _ M_pos.ne']
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)

theorem two_pow_costExponent_le :
    (2 : ℝ) ^ costExponent M K r ≤ ((M / (max K r : ℕ) : ℝ) ^ (topDegree M K r + 1)) ^ 2 := by
  have large := h.large_ratio
  unfold costExponent
  generalize (M / (max K r : ℕ) : ℝ) = ρ at large
  have ρ_pos : 0 < ρ := by linarith
  have log_nonneg : 0 ≤ Real.logb 2 ρ := Real.logb_nonneg one_lt_two (by linarith)
  rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le one_lt_two (by positivity), ← pow_mul, Real.logb_pow]
  refine (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ log_nonneg)
  rw [mul_assoc, mul_div_assoc]
  push_cast
  linarith [h.lt_topDegree_add_one]

/-- **Every affordable bidegree has total degree at most `Kr / (3M)`,** because up to that degree each unit of degree
multiplies the number of monomials by at least `M / max K r`. -/
theorem le_topDegree_of_cheap {w a b : ℕ} (hw : w ≤ costExponent M K r)
    (mem : (a, b) ∈ cheap K r (costExponent M K r) w) : a + b ≤ topDegree M K r := by
  have large := h.large_topDegree
  have few := h.costExponent_le
  have many {n i j : ℕ} (hn : min K r ≤ 2 * n) (hi : i ≤ topDegree M K r + 1) (hj : i ≤ j) :
      (M / (max K r : ℕ) : ℝ) ^ i ≤ monomialsUpTo n j := by
    refine (pow_le_monomialsUpTo (by linarith [h.large_ratio]) ?_).trans (Nat.cast_le.2 (monomialsUpTo_mono le_rfl hj))
    have top : topDegree M K r * (3 * M) ≤ min K r * max K r := min_mul_max K r ▸ Nat.div_mul_le_self _ _
    have : M * i ≤ n * max K r := by
      linarith [Nat.mul_le_mul_right (max K r) hn, Nat.mul_le_mul_left M (show 2 * i ≤ 3 * topDegree M K r by omega)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h.max_pos]
    exact_mod_cast this
  by_contra high
  obtain ⟨i, j, hi, hj, sum⟩ : ∃ i j, i ≤ a ∧ j ≤ b ∧ i + j = topDegree M K r + 1 :=
    ⟨min a (topDegree M K r + 1), topDegree M K r + 1 - a, by omega, by omega, by omega⟩
  have cost := mem.resolve_left fun low : a + b ≤ 1 => by omega
  refine cost.not_ge (le_trans ?_ (Nat.le_mul_of_pos_left _ w.two_pow_pos))
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  refine h.two_pow_costExponent_le.trans ?_
  rw [← sum, pow_add]
  gcongr
  exacts [many (by omega) (by omega) hi, many (by omega) (by omega) hj]

end InRange
end DegreeFalls.MinRank
