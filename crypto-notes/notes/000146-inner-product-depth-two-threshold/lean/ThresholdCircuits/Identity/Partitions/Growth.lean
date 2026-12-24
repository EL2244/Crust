import ThresholdCircuits.Identity.Partitions.Basic
import ThresholdCircuits.Identity.Partitions.Series

/-!
# The number of partitions

We show that `ln p(n) = 2 ζ √n + O(log n)` with `ζ = π / √6`, which is the part of the formula of Hardy and Ramanujan
that the paper uses. Both bounds follow by induction from the recurrence `n p(n) = ∑ v p(n - v k)`, as in Erdős's
elementary proof. If `p(n - x)` is about `p(n) exp(-t x)`, then the right side is about `p(n) ζ² / t²`. So the slope `t`
has to be `ζ / √n`.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset Real Filter

/-- **The upper bound.** The tangent of the square root lies above it. -/
theorem p_le (n : ℕ) : (p n : ℝ) ≤ exp (2 * ζ * √n) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [p_zero]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s0 := sqrt_pos.2 n0
  have s2 := sq_sqrt n0.le
  generalize √(n : ℝ) = s at *
  obtain ⟨t, t0, ht⟩ : ∃ t > 0, t * s = ζ := ⟨ζ / s, div_pos ζ_pos s0, div_mul_cancel₀ _ s0.ne'⟩
  have tangent (x : ℕ) : pShift n x ≤ exp (2 * ζ * s) * exp (-(t * x)) ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun hx => ?_
    rw [pShift, ← exp_add]
    split_ifs with h
    · refine (ih _ (by omega)).trans (exp_le_exp.2 ?_)
      have r2 := sq_sqrt (Nat.cast_nonneg (α := ℝ) (n - x))
      generalize √((n - x : ℕ) : ℝ) = r at *
      rw [← ht, show (x : ℝ) = s ^ 2 - r ^ 2 by rw [r2, s2, Nat.cast_sub h]; ring]
      linarith [mul_nonneg t0.le (sq_nonneg (s - r))]
    · simpa using exp_nonneg _
  refine le_of_mul_le_mul_left ?_ n0
  rw [p_recurrence]
  calc _ ≤ ∑ k ∈ Icc 1 n, exp (2 * ζ * s) * expSum (n + 1) (t * k) := sum_le_sum fun k hk => by
        rw [expSum, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rcases tangent (v * k) with h | h
        · rw [show t * (v * k : ℕ) = t * k * v by push_cast; ring] at h
          linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v)]
        · simp [(Nat.mul_eq_zero.1 h).resolve_right (Nat.ne_of_gt (mem_Icc.1 hk).1)]
    _ ≤ ∑ k ∈ Icc 1 n, exp (2 * ζ * s) * ((t * k) ^ 2)⁻¹ := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (expSum_le _ (mul_pos t0 (Nat.cast_pos.2 (mem_Icc.1 hk).1))) (exp_nonneg _)
    _ ≤ _ := by
        rw [← mul_sum, sum_inv_mul_sq, mul_comm]
        refine mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (pow_pos t0 2)).2 ?_) (exp_nonneg _)
        rw [← s2, ← mul_pow, ht]
        exact invSquares_le n

/-! ## The lower bound

A factor `n ^ (-1036)` makes the slope smaller. This leaves room for the curvature of the square root, and for the
errors in the two series. -/

/-- The lower bound on `p(n)`. -/
def lowerEstimate (n : ℝ) : ℝ := exp (2 * ζ * √n - 1036 * log (n + 1) - 4144)

/-- The slope of its logarithm at `n = s²`, roughly. -/
def lowerSlope (s : ℝ) : ℝ := ζ / s - 518 / s ^ 2

variable {s x : ℝ}

theorem lowerSlope_mul (hs : 1036 ≤ s) : lowerSlope s * s * s = ζ * s - 518 ∧ ζ / 2 ≤ lowerSlope s * s := by
  have s0 : 0 < s := by linarith
  have e : lowerSlope s * s * s = ζ * s - 518 := by unfold lowerSlope; field_simp
  exact ⟨e, le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right one_le_ζ s0.le]) s0⟩

/-- The estimate to second order around `n = s²`. -/
theorem lowerEstimate_sub (hs : 1 ≤ s) (x0 : 0 ≤ x) (hx : x ≤ s ^ 2) :
    lowerEstimate (s ^ 2) * (exp (-(lowerSlope s * x)) * exp (-(ζ / s ^ 3 * x ^ 2))) ≤ lowerEstimate (s ^ 2 - x) := by
  have s0 : 0 < s := by linarith
  have := ζ_pos
  have root : 2 * ζ * (s - √(s ^ 2 - x)) ≤ ζ / s * x + ζ / s ^ 3 * x ^ 2 := by
    have r2 := sq_sqrt (sub_nonneg.2 hx)
    have r0 := sqrt_nonneg (s ^ 2 - x)
    generalize √(s ^ 2 - x) = r at *
    obtain rfl : x = s ^ 2 - r ^ 2 := by linarith
    refine (le_add_of_nonneg_right (b := ζ / s ^ 3 * (s - r) ^ 2 * (2 * s * r + r ^ 2)) (by positivity)).trans_eq ?_
    field_simp; ring
  have logarithm : log (s ^ 2 - x + 1) - log (s ^ 2 + 1) ≤ -(x / (2 * s ^ 2)) := by
    have n1 : 0 < s ^ 2 + 1 := by positivity
    rw [← log_div (by linarith) n1.ne']
    refine (log_le_sub_one_of_pos (div_pos (by linarith) n1)).trans ?_
    rw [show (s ^ 2 - x + 1) / (s ^ 2 + 1) - 1 = -(x / (s ^ 2 + 1)) by field_simp; ring]
    exact neg_le_neg (div_le_div_of_nonneg_left x0 n1 (by linarith [one_le_pow₀ (n := 2) hs]))
  unfold lowerEstimate
  rw [← exp_add, ← exp_add, exp_le_exp, sqrt_sq s0.le,
    show lowerSlope s * x = ζ / s * x - 1036 * (x / (2 * s ^ 2)) by unfold lowerSlope; ring]
  linarith

/-- The main term of the recurrence exceeds `n = s²` by more than all the errors. Here `S` is the sum of `1 / k²` up to
`K ≈ s`, and `ι` is the inverse square of the slope. -/
theorem room_for_errors {S K ι : ℝ} (hs : 1036 ≤ s) (S1 : S ≤ ζ ^ 2) (S2 : ζ ^ 2 ≤ S + s⁻¹) (hK : K ≤ s + 1)
    (ι0 : 0 ≤ ι) (hι : ι * lowerSlope s ^ 2 = 1) : s ^ 2 ≤ ι * S - K - 8 * (ζ / s ^ 3) * ι * (4 * ι * S) := by
  have s0 : 0 < s := by linarith
  have z0 := ζ_pos
  have a0 : ι * (lowerSlope s * s) ^ 2 = s ^ 2 := by linear_combination s ^ 2 * hι
  obtain ⟨a1, σ1⟩ := lowerSlope_mul hs
  generalize lowerSlope s * s = σ at *
  have σ2 : σ ≤ ζ := le_of_mul_le_mul_right (by linarith) s0
  have crude : ζ ^ 2 * ι ≤ 4 * s ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) σ1 2) ι0]
  have main : s ^ 2 + 518 * s ≤ ζ ^ 2 * ι := by
    have : σ ^ 2 ≤ ζ + σ := by linarith [mul_le_mul_of_nonneg_left (σ2.trans ζ_le_two) (show 0 ≤ σ by linarith)]
    have e : ζ ^ 2 * ι * s = s ^ 3 + 518 * (ι * (ζ + σ)) := by linear_combination s * a0 - ι * (ζ + σ) * a1
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left this ι0]) s0
  have zι : ζ * ι ≤ 4 * s ^ 2 := by linarith [mul_le_mul_of_nonneg_right one_le_ζ (mul_nonneg z0.le ι0)]
  have curvature : 8 * (ζ / s ^ 3) * ι * (4 * ι * S) ≤ 512 * s := by
    rw [show 8 * (ζ / s ^ 3) * ι * (4 * ι * S) = 32 * (S * ι * (ζ * ι)) / s ^ 3 by ring, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul ((mul_le_mul_of_nonneg_right S1 ι0).trans crude) zι (by positivity) (by positivity)]
  have tail : s⁻¹ * ι ≤ 4 * s := (inv_mul_le_iff₀ s0).2 (by linarith [mul_le_mul_of_nonneg_right one_le_ζ ι0])
  linarith [mul_le_mul_of_nonneg_right S2 ι0]

/-- A quadratic factor can be traded for a slower decay. -/
theorem two_exponentials_le {τ c : ℝ} (τ0 : 0 < τ) (c0 : 0 ≤ c) (x0 : 0 ≤ x) :
    exp (-(τ * x)) - 8 * c * (τ ^ 2)⁻¹ * exp (-(τ / 2 * x)) ≤ exp (-(τ * x)) * (1 - c * x ^ 2) := by
  have u0 : 0 ≤ τ / 2 * x := by positivity
  have : x ^ 2 ≤ (τ ^ 2)⁻¹ * (8 * exp (τ / 2 * x)) :=
    (le_inv_mul_iff₀ (by positivity)).2 (by linarith [quadratic_le_exp_of_nonneg u0])
  rw [show -(τ / 2 * x) = -(τ * x) + τ / 2 * x by ring, exp_add]
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg c0 (exp_nonneg (-(τ * x))))]

/-- **The lower bound.** -/
theorem le_p (n : ℕ) : lowerEstimate n ≤ p n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total √(n : ℝ) 1036 with hs | hs
  · refine le_trans (exp_le_one_iff.2 ?_) (Nat.one_le_cast.2 (p_pos n))
    linarith [log_nonneg (x := n + 1) (by linarith), mul_le_mul_of_nonneg_right ζ_le_two (sqrt_nonneg n)]
  have s2 := sq_sqrt nn
  generalize √(n : ℝ) = s at hs s2
  have s0 : 0 < s := by linarith
  have z0 := ζ_pos
  have f0 : 0 ≤ lowerEstimate n := exp_nonneg _
  have τ0 : 0 < lowerSlope s := lt_of_mul_lt_mul_right (by linarith [(lowerSlope_mul hs).2]) s0.le
  obtain ⟨L, L0, hL⟩ : ∃ L ≥ 0, L = 8 * (ζ / s ^ 3) * (lowerSlope s ^ 2)⁻¹ := ⟨_, by positivity, rfl⟩
  -- By induction, `p(n - x)` is at least a difference of two exponentials in `x`.
  have shift (x : ℕ) (hx : 0 < x) :
      lowerEstimate n * (exp (-(lowerSlope s * x)) - L * exp (-(lowerSlope s / 2 * x))) ≤ pShift n x := by
    rw [hL, pShift]
    refine (mul_le_mul_of_nonneg_left (two_exponentials_le τ0 (by positivity) (Nat.cast_nonneg x)) f0).trans ?_
    split_ifs with h
    · refine le_trans ?_ (ih _ (by omega))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (exp_nonneg _)) f0).trans ?_
      rw [Nat.cast_sub h, ← s2]
      exact lowerEstimate_sub (by linarith) (Nat.cast_nonneg x) (s2 ▸ Nat.cast_le.2 h)
    · rw [Nat.cast_zero]
      refine mul_nonpos_of_nonneg_of_nonpos f0 (mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.2 ?_))
      have : s ^ 2 ≤ x := s2 ▸ Nat.cast_le.2 (by omega)
      calc (1 : ℝ) ≤ ζ * s := by linarith [mul_le_mul_of_nonneg_right one_le_ζ s0.le]
        _ = ζ / s ^ 3 * (s ^ 2) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
  -- Sum over `v`.
  have term (k : ℕ) (hk : 0 < k) :
      lowerEstimate n * (((lowerSlope s * k) ^ 2)⁻¹ - 1 - L * ((lowerSlope s / 2 * k) ^ 2)⁻¹) ≤
        ∑ v ∈ range (n + 1), (v : ℝ) * pShift n (v * k) := by
    obtain ⟨M, lower, hM⟩ := ((le_expSum (u := lowerSlope s * k) (by positivity)).and (eventually_gt_atTop n)).exists
    have upper := mul_le_mul_of_nonneg_left (expSum_le (u := lowerSlope s / 2 * k) M (by positivity)) L0
    refine (mul_le_mul_of_nonneg_left (sub_le_sub lower upper) f0).trans ?_
    rw [sum_subset (s₂ := range M) (fun x => by simp only [mem_range]; omega) fun v _ hv => by
      have := Nat.le_mul_of_pos_right v hk
      rw [mem_range] at hv
      rw [pShift, ite_eq_right (by omega), Nat.cast_zero, mul_zero], expSum, expSum, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rcases v.eq_zero_or_pos with rfl | hv
    · simp
    have := mul_le_mul_of_nonneg_left (shift _ (Nat.mul_pos hv hk)) (Nat.cast_nonneg v)
    simp only [show ∀ t : ℝ, t * (v * k : ℕ) = t * k * v from fun t => by push_cast; ring] at this
    linarith
  -- Sum over `k ≤ ⌈s⌉`.
  have K1 := Nat.le_ceil s
  have K2 := (Nat.ceil_lt_add_one s0.le).le
  have Kn : ⌈s⌉₊ ≤ n := Nat.ceil_le.2 (by linarith [mul_le_mul_of_nonneg_right hs s0.le])
  refine le_of_mul_le_mul_left ?_ (s2 ▸ pow_pos s0 2 : (0 : ℝ) < n)
  rw [p_recurrence]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc 1 ⌈s⌉₊) (fun x => by simp only [mem_Icc]; omega)
    fun k _ _ => sum_nonneg fun v _ => by positivity)
  refine le_trans ?_ (sum_le_sum fun k hk => term k (mem_Icc.1 hk).1)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_inv_mul_sq, sum_inv_mul_sq, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one, mul_comm,
    show ((lowerSlope s / 2) ^ 2)⁻¹ = 4 * (lowerSlope s ^ 2)⁻¹ by ring, hL]
  exact mul_le_mul_of_nonneg_left (s2 ▸ room_for_errors hs (invSquares_le _)
    ((ζ_sq_le (Nat.ceil_pos.2 s0)).trans (by gcongr)) K2 (by positivity) (inv_mul_cancel₀ (by positivity))) f0

end ThresholdCircuits.Identity
