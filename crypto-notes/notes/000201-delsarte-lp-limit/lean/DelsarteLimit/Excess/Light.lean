import DelsarteLimit.Excess.TermBounds
import Shared.Probability.Concentration.HammingBall

/-! # Light terms are small on the real axis (Proposition 10.4, Step 1)

We suppose from here on that the largest excess `K` is exponentially large. On the real axis, the zeroth term of one
side has the shape of the other side's ceiling. Beyond its saddle, every light term stays exponentially below `K` times
that ceiling. This is (10.3). -/

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {M : ℝ} {N : ℕ}

variable {U} in
/-- The situation to be ruled out: the excesses are bounded by an exponentially large `K`, and those of the two zeroth
terms are far smaller. We shall see that no term attains `K`. -/
structure Identity.Bounded (I : U.Identity N) (M K : ℝ) : Prop where
  length_pos : 0 < N
  large : exp (M * N) ≤ K
  le : ∀ e, ∀ j ≤ N, I.excess e j ≤ K
  zero : ∀ e, I.excess e 0 ≤ exp (M / 4 * N)

variable {U} in
theorem Identity.Bounded.pos {I : U.Identity N} {K : ℝ} (h : I.Bounded M K) : 0 < K := (exp_pos _).trans_le h.large

variable {U} in
theorem Identity.coeff_mul_exp (I : U.Identity N) (j : ℕ) (h : ℝ) :
    I.coeff e j * exp (N * h) = I.excess e j * exp (N * (h - U.level e (e.order N j))) := by
  rw [Identity.excess, mul_assoc, ← exp_add]; congr 2; ring

/-- The extreme binomial coefficients are `e^o(N)`. -/
theorem exists_choose_le {ε : ℝ} (hε : 0 < ε) :
    ∃ y > 0, ∀ N > 0, ∀ j ≤ N, e.order N j < y → (N.choose j : ℝ) ≤ exp (ε * N) := by
  obtain ⟨y, pos, small⟩ := Metric.eventually_nhds_iff.1
    ((binEntropy_continuous.tendsto' 0 0 binEntropy_zero).eventually_le_const hε)
  refine ⟨min y (1 / 2), by positivity, fun N hN j hj h => (choose_le_two_rpow_binaryEntropy hj).trans ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 h
  have small := @small (e.order N j) (by simpa [abs_of_nonneg (e.order_mem hN hj).1] using h₁)
  have same : binEntropy (j / N) = binEntropy (e.order N j) := by
    rcases e.order_cases hN j with ⟨-, -, eq⟩ | ⟨-, -, ⟨-, eq⟩ | ⟨-, eq⟩⟩
    · rw [eq]
    · rw [eq, binEntropy_one_sub]
    · linarith
  rw [binaryEntropy_eq_binEntropy_div, same, rpow_def_of_pos two_pos, mul_left_comm,
    mul_div_cancel₀ _ (log_pos one_lt_two).ne', mul_comm]
  gcongr

/-- Beyond its saddle, a light term is exponentially smaller than the zeroth term would be if that had the largest
excess. For the lightest terms this is because the coefficient is at most a binomial coefficient. -/
theorem light_le (hM : 0 < M) : ∃ c > 0, ∀ N (I : U.Identity N) K, I.Bounded M K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ j ≤ N,
    e.order N j ≤ U.saddleWeight e s →
    I.coeff e j * exp (N * U.height e (e.order N j) s) ≤ K * exp (N * (U.height e 0 s - U.level e 0 - c)) := by
  -- Call a term tiny if its relative weight is below `y₀`, so that its binomial coefficient is negligible.
  obtain ⟨y, hy, choose_le⟩ := exists_choose_le e (show 0 < M / 4 by positivity)
  obtain ⟨y₀, pos, le_y, le_dist⟩ : ∃ y₀, 0 < y₀ ∧ y₀ ≤ y ∧ y₀ ≤ U.dist e :=
    ⟨_, lt_min hy (U.dist_mem e).1, min_le_left _ _, min_le_right _ _⟩
  have mem₀ : y₀ ∈ Icc 0 (U.dist e) := ⟨pos.le, le_dist⟩
  have rise := U.level_lt_height e ⟨le_rfl, (U.dist_mem e).1.le⟩ (U.saddle_mem e mem₀)
    (by rw [U.saddleWeight_saddle e mem₀]; exact pos.ne')
  obtain ⟨c, hc, c₁, c₂⟩ : ∃ c, 0 < c ∧ c ≤ M / 2 ∧ c ≤ U.height e 0 (U.saddle e y₀) - U.level e 0 :=
    ⟨_, lt_min (half_pos hM) (sub_pos.2 rise), min_le_left _ _, min_le_right _ _⟩
  refine ⟨c, hc, fun N I K h s hs j hj light => ?_⟩
  have mem : e.order N j ∈ Icc 0 (U.dist e) :=
    ⟨(e.order_mem h.length_pos hj).1, light.trans (U.saddleWeight_mem e hs).2⟩
  have ratio {s : ℝ} (hs : s ∈ Icc 0 1) : U.height e 1 s ≤ U.height e 0 s := by
    simpa [height] using log_le_log (U.norm_P₁_pos e (ofReal_mem_quarter hs)) (U.norm_le e _ (ofReal_mem_quarter hs))
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  rcases lt_or_ge (e.order N j) y₀ with tiny | big
  · -- A tiny term is hardly larger than the zeroth, whose excess is far below `K`.
    have : U.height e (e.order N j) s ≤ U.height e 0 s := by
      rw [U.height_eq e (e.order N j)]; nlinarith [ratio hs, mem.1]
    have := I.nonneg e 0
    calc _ ≤ exp (M / 4 * N) * I.coeff e 0 * exp (N * U.height e 0 s) := by
          gcongr
          exact (I.le_choose e j hj).trans (by gcongr; exact choose_le N h.length_pos j hj (tiny.trans_le le_y))
      _ ≤ exp (M / 4 * N) * (exp (M / 4 * N) * exp (N * (U.height e 0 s - U.level e 0))) := by
          rw [mul_assoc, I.coeff_mul_exp, Edge.order_zero]; gcongr; exact h.zero e
      _ ≤ exp (M * N) * exp (N * (U.height e 0 s - U.level e 0 - c)) := by
          simp only [← exp_add, exp_le_exp]; nlinarith
      _ ≤ _ := by gcongr; exact h.large
  · -- Any other has its saddle where the sheet is `c` below the ceiling, and it falls from there to `s`.
    have τ := U.saddle_mem e mem
    have eq := U.saddleWeight_saddle e mem
    have eq₀ := U.saddleWeight_saddle e mem₀
    have h₁ := U.height_le e (x := 0) (U.saddle_mem e mem₀) τ (by linarith) (by linarith)
    have h₂ := U.height_le e (x := 0) τ hs (by linarith) (by linarith)
    have h₃ := U.height_ge e (x := 1) τ hs (by linarith) (by linarith [(U.saddleWeight_mem e hs).2, (U.dist_mem e).2])
    rw [I.coeff_mul_exp]
    refine mul_le_mul (h.le e j hj) (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hN)) (exp_pos _).le h.pos.le
    rw [U.level_light e mem.2, U.height_eq e (e.order N j), U.height_eq e (e.order N j)]
    nlinarith [mem.1]

end DelsarteLimit.Sheet
