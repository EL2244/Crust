import ShannonKEM.Quantum.Solver.Accuracy
import ShannonKEM.Quantum.Solver.Score
/-!
# The solver finds the errors

The solver first searches for a selection whose walk survives. Then it resamples each column in turn,
and calls it an error if the test's rate falls back to `α`. This file shows that it succeeds with
probability 1/2, knowing only that the rates of the selections are accurate.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver.Tuning
open Finset Classical
variable {Ω Sel ν : Type} [Finite Ω] [Nonempty Ω] [Fintype ν] {ε fail p : ℝ} (T : Tuning)

theorem approximates {r r' x : ℝ} (x0 : 0 ≤ x) (p0 : 0 ≤ p) (close : T.K * |r - r'| ≤ x ^ 2)
    (variance : T.K * (r' - p) ^ 2 ≤ x ^ 2 * (p * (1 - p))) : T.Approximates r (p - T.α) x := by
  have τ0 := T.τ_pos
  have α0 := T.α_nonneg
  have xτ := mul_nonneg (sq_nonneg x) τ0.le
  have close := abs_le.1 (show |r - r'| ≤ x ^ 2 * T.τ by
    linarith [mul_le_mul_of_nonneg_right close τ0.le,
      mul_le_mul_of_nonneg_right T.one_le (abs_nonneg (r - r'))])
  -- The variance at `p` exceeds that at `α` by at most the distance `d` between the two.
  have spread {d : ℝ} (d0 : 0 ≤ d) (h : p * (1 - p) ≤ T.α * (1 - T.α) + d) :
      (r' - p) ^ 2 ≤ x ^ 2 * (T.τ ^ 2 + T.τ * d) := by
    refine le_of_mul_le_mul_left ?_ T.K_pos
    have : p * (1 - p) ≤ T.K * (T.τ ^ 2 + T.τ * d) := by
      linarith [T.variance_le (r := T.α) le_rfl (by linarith) (by linarith),
        mul_le_mul_of_nonneg_right T.one_le d0]
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
  refine ⟨x0, fun below => ?_, fun above => ?_⟩
  · have d0 : 0 ≤ T.α - p := by linarith
    have rest : 0 ≤ T.α - p + x ^ 2 * T.τ / 2 := by linarith
    have room : 0 ≤ 2 - T.α - p := by linarith [T.le_one]
    have square := spread d0 (by linarith [mul_nonneg d0 room])
    have cross := mul_nonneg (mul_nonneg x0 τ0.le) rest
    have bound := abs_le_of_sq_le_sq' (a := r' - p) (b := x * T.τ + (T.α - p + x ^ 2 * T.τ / 2))
      (by linarith [sq_nonneg (T.α - p), sq_nonneg (x ^ 2 * T.τ)])
      (add_nonneg (mul_nonneg x0 τ0.le) rest)
    linarith [close.2, bound.2]
  · have d0 := above.le
    have bound := abs_le_of_sq_le_sq' (a := r' - p) (b := x * (T.τ + (p - T.α)))
      (by linarith [spread d0 (by linarith [mul_nonneg d0 (add_nonneg α0 p0)]), mul_nonneg xτ d0,
        sq_nonneg (x * (p - T.α))])
      (mul_nonneg x0 (add_nonneg τ0.le d0))
    have := mul_nonneg (sq_nonneg x) d0
    exact abs_le.2 ⟨by linarith [close.1, bound.1], by linarith [close.2, bound.2]⟩

/-- An accurate rate has a small relative error, in the mean square. -/
theorem exists_error {r : Ω → ℝ} (h : Accurate ε fail r p) (ε0 : 0 ≤ ε) (mem : 0 ≤ p ∧ p ≤ 1) :
    ∃ x : Ω → ℝ, (unif Ω).ex (fun ω => x ω ^ 2) ≤ T.K * (ε + fail) ∧
      ∀ ω, T.Approximates (r ω) (p - T.α) (x ω) := by
  obtain ⟨r', close, variance⟩ := h
  have K0 := T.K_pos.le
  have v0 := mul_nonneg mem.1 (sub_nonneg.2 mem.2)
  obtain ⟨y, y0, mean, square⟩ : ∃ y : Ω → ℝ, (∀ ω, 0 ≤ y ω) ∧ (unif Ω).ex y ≤ ε ∧
      ∀ ω, (r' ω - p) ^ 2 = y ω * (p * (1 - p)) := by
    rcases v0.eq_or_lt with zero | pos
    · rw [← zero, mul_zero] at variance
      refine ⟨fun _ => 0, fun _ => le_rfl, by rwa [Law.ex_const], fun ω => ?_⟩
      rw [zero_mul]
      exact (Law.ex_eq_zero_iff _ fun ω => sq_nonneg (r' ω - p)).1
        (le_antisymm variance (Law.ex_nonneg _ _ fun _ => sq_nonneg _)) ω (mem_support_unif ω)
    · exact ⟨fun ω => (r' ω - p) ^ 2 / (p * (1 - p)), fun _ => div_nonneg (sq_nonneg _) v0,
        by rwa [Law.ex_div_const, div_le_iff₀ pos], fun _ => (div_mul_cancel₀ _ pos.ne').symm⟩
  have sq ω : √(T.K * (y ω + |r ω - r' ω|)) ^ 2 = T.K * (y ω + |r ω - r' ω|) :=
    Real.sq_sqrt (mul_nonneg K0 (add_nonneg (y0 ω) (abs_nonneg _)))
  refine ⟨fun ω => √(T.K * (y ω + |r ω - r' ω|)), ?_,
    fun ω => T.approximates (r' := r' ω) (Real.sqrt_nonneg _) mem.1 ?_ ?_⟩
  · simp only [sq, Law.ex_const_mul, Law.ex_add]
    exact mul_le_mul_of_nonneg_left (add_le_add mean close) K0
  · rw [sq]; linarith [mul_nonneg K0 (y0 ω)]
  · rw [sq, square]; linarith [mul_nonneg (mul_nonneg K0 (abs_nonneg (r ω - r' ω))) v0]

theorem marks_nonneg {rate : ν → ℝ} (error : ν → Prop) (h : ∀ j, 0 ≤ rate j ∧ rate j ≤ 1) :
    0 ≤ T.marks rate error := prod_nonneg fun j _ => by
  have := fewer_mem (h j).1 (h j).2 (T.counts * T.batch) T.threshold
  split_ifs <;> linarith [this.1, this.2]

/-- If a selection raises the rate enough, and its rates are close to ideal, it reveals the errors. -/
theorem marks_ge {rate x : ν → ℝ} {error : ν → Prop} {Δ : ℝ}
    (columns : Fintype.card ν ≤ 2 ^ 19) (mem : ∀ j, 0 ≤ rate j ∧ rate j ≤ 1)
    (h : ∀ j, T.Approximates (rate j) (if error j then 0 else Δ) (x j))
    (small : ∀ j, 2 ^ 12 * x j ^ 2 ≤ 1) (strong : 9 / 10 * T.τ ≤ Δ) :
    511 / 512 ≤ T.marks rate error := by
  have τ0 := T.τ_pos
  refine le_trans ?_ (prod_le_prod₀ (f := fun _ : ν => (1 - 1 / 2 ^ 28 : ℝ))
    (fun _ _ => by norm_num) fun j _ => ?_)
  · have : (Fintype.card ν : ℝ) ≤ 2 ^ 19 := by exact_mod_cast columns
    rw [prod_const, card_univ]
    exact le_trans (by linarith) (Real.one_sub_mul_le_one_sub_pow (by norm_num) _)
  have error_le : x j + 2 * x j ^ 2 ≤ 162 / 10000 := by linarith [small j, sq_nonneg (x j - 1 / 64)]
  obtain ⟨low, high⟩ := T.count_is_right (mem j).1 (mem j).2
  have h := h j
  split_ifs at h ⊢
  · linarith [low (by linarith [h.null le_rfl, mul_le_mul_of_nonneg_right error_le τ0.le])]
  · linarith [high (by linarith [(abs_le.1 (h.near (by linarith))).1,
      mul_le_mul_of_nonneg_right error_le (show 0 ≤ T.τ + Δ by linarith)])]

variable {error : ν → Prop} {ideal : Sel → ℝ} {rate : Sel → Ω → ℝ} {resampled : Sel → Ω → ν → ℝ}
  (R : AccurateRates ε fail T.α error ideal rate resampled) (mem : ∀ σ, 0 ≤ ideal σ ∧ ideal σ ≤ 1)
  (ε0 : 0 ≤ ε)
include R mem ε0

/-- The score of each selection is near its gain, up to a loss that is small on most instances. -/
theorem exists_loss (columns : Fintype.card ν ≤ 2 ^ 19) (σ : Sel) :
    ∃ loss : Ω → ℝ, (∀ ω, 0 ≤ loss ω) ∧
      (unif Ω).ex loss ≤ T.K * (ε + fail) * (5 * T.τ + 2 ^ 12 * (Fintype.card ν + 256) *
        (T.τ / 64 * (if 0 < ideal σ - T.α then 1 else 0) + 4 * gain T.ρ T.τ (ideal σ - T.α))) ∧
      ∀ ω, 998 / 1000 * gain T.ρ T.τ (ideal σ - T.α) - T.toll * (5021 / 10000 +
          477 / 100 * (if 0 < ideal σ - T.α then 1 else 0) +
          254 * if Doubtful T.τ (ideal σ - T.α) then 1 else 0) - loss ω ≤
        T.score T.price T.ρ (rate σ ω) (511 / 512 ≤ T.marks (resampled σ ω) error) := by
  have τ0 := T.τ_pos
  obtain ⟨x, mean, hx⟩ := T.exists_error (R.accurate σ) ε0 (mem σ)
  by_cases rise : 0 < ideal σ - T.α
  · have columnwise (j : ν) : ∃ x : Ω → ℝ, (unif Ω).ex (fun ω => x ω ^ 2) ≤ T.K * (ε + fail) ∧
        ∀ ω, T.Approximates (resampled σ ω j) (if error j then 0 else ideal σ - T.α) (x ω) := by
      split_ifs with h
      · simpa only [sub_self] using
          T.exists_error (R.accurate_error σ j h) ε0 ⟨T.α_nonneg, by linarith [T.le_one]⟩
      · exact T.exists_error (R.accurate_other σ j h) ε0 (mem σ)
    choose x' mean' hx' using columnwise
    have g0 := gain_nonneg T.ρ_nonneg T.τ (ideal σ - T.α)
    have weight : 0 ≤ T.τ / 64 + 4 * gain T.ρ T.τ (ideal σ - T.α) := by positivity
    have sum0 ω : 0 ≤ ∑ j, x' j ω ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [ite_eq_left rise]
    refine ⟨fun ω => (T.τ / 64 + 4 * gain T.ρ T.τ (ideal σ - T.α)) *
      (2 ^ 20 * x ω ^ 2 + 2 ^ 12 * ∑ j, x' j ω ^ 2),
      fun ω => mul_nonneg weight (by linarith [sum0 ω, sq_nonneg (x ω)]), ?_, fun ω => ?_⟩
    · have total := sum_le_sum fun j (_ : j ∈ univ) => mean' j
      rw [sum_const, card_univ, nsmul_eq_mul] at total
      simp only [Law.ex_const_mul, Law.ex_add, Law.ex_sum]
      linarith [mul_le_mul_of_nonneg_left mean weight, mul_le_mul_of_nonneg_left total weight,
        mul_nonneg ((Law.ex_nonneg _ _ fun ω => sq_nonneg (x ω)).trans mean) τ0.le]
    · refine le_trans ?_ (T.score_of_rise _ (y := 2 ^ 20 * x ω ^ 2 + 2 ^ 12 * ∑ j, x' j ω ^ 2)
        (R.rate_mem σ ω).1 (R.rate_mem σ ω).2 (hx ω) rise (by linarith [sum0 ω]) fun typical =>
          T.marks_ge columns (R.resampled_mem σ ω) (hx' · ω) fun j => ?_)
      · linarith [T.toll_pos]
      · linarith [sq_nonneg (x ω),
          single_le_sum (f := fun j => x' j ω ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)]
  · have null := not_lt.1 rise
    simp only [ite_eq_right rise, gain_eq_zero (null.trans τ0.le),
      ite_eq_right fun h : Doubtful T.τ (ideal σ - T.α) => rise (lt_trans (by positivity) h.1)]
    refine ⟨fun ω => 5 * T.τ * x ω ^ 2, fun _ => by positivity, ?_, fun ω =>
      le_trans (by linarith) (T.score_null _ (R.rate_mem σ ω).1 (R.rate_mem σ ω).2 (hx ω) null)⟩
    rw [Law.ex_const_mul]
    linarith [mul_le_mul_of_nonneg_left mean τ0.le]

/-- **The solver succeeds** after about `0.7 / price` runs, if the mean gain `G` of a selection is worth
the price of its runs. Few selections, a fraction `πc`, raise the rate at all. -/
theorem solver_succeeds (μ : Law Sel) {πc G waste : ℝ} (fail0 : 0 ≤ fail)
    (columns : 2 ^ 17 ≤ Fintype.card ν ∧ Fintype.card ν ≤ 2 ^ 19)
    (rare : μ.pr (fun σ => 0 < ideal σ - T.α) ≤ πc)
    (hG : (μ.ex fun σ => gain T.ρ T.τ (ideal σ - T.α)) = G) (G0 : 0 < G)
    (accurate : Fintype.card ν * (T.K * (ε + fail)) ≤ 3 / 2 ^ 35 ∧
      T.K * (ε + fail) * T.τ * (2 ^ 22 + 2 ^ 44 * πc) ≤ 11 / 10 * G)
    (waste0 : 0 ≤ waste) (trade : T.batch - 1 ≤ T.ρ * waste)
    (worth : T.toll * (5021 / 10000 + 477 / 100 * πc + 254 * μ.pr fun σ => Doubtful T.τ (ideal σ - T.α)) +
      T.price * waste ≤ 996 / 1000 * G)
    (enough : 6982 / 10000 ≤ T.price * (T.batches * T.batch : ℕ)) (σ : Sel) :
    1 / 2 ≤ (unif Ω).ex fun ω => T.outputs μ σ (rate · ω) (resampled · ω) error := by
  have τ0 := T.τ_pos
  choose loss loss0 mean score using T.exists_loss R mem ε0 columns.2
  -- On all but a 512th of the instances the mean loss is small.
  have mean : (unif Ω).ex (fun ω => μ.ex (loss · ω)) ≤ G / 2 ^ 18 := by
    have few : (2 : ℝ) ^ 17 ≤ Fintype.card ν := by exact_mod_cast columns.1
    have many : (Fintype.card ν : ℝ) ≤ 2 ^ 19 := by exact_mod_cast columns.2
    have e0 := mul_nonneg T.K_pos.le (add_nonneg ε0 fail0)
    have eτ := mul_nonneg e0 τ0.le
    have rise0 := mul_nonneg eτ (μ.pr_nonneg fun σ => 0 < ideal σ - T.α)
    rw [Law.ex_comm]
    refine (μ.ex_mono mean).trans ?_
    simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, hG, ← Law.pr_eq]
    linarith [accurate.2, mul_le_mul_of_nonneg_right accurate.1 G0.le, mul_le_mul_of_nonneg_left rare eτ,
      mul_le_mul_of_nonneg_left many rise0, mul_le_mul_of_nonneg_left few (mul_nonneg e0 G0.le)]
  have markov : (unif Ω).pr (fun ω => G / 512 < μ.ex (loss · ω)) ≤ 1 / 512 :=
    (Law.pr_gt_le _ (fun ω => μ.ex_nonneg _ (loss0 · ω)) (by positivity)).trans
      ((div_le_iff₀ (by positivity)).2 (by linarith))
  refine le_trans (b := (unif Ω).ex fun ω =>
    if G / 512 < μ.ex (loss · ω) then 0 else 502 / 1000 * (511 / 512))
    (by rw [Law.ex_ite]; linarith) (Law.ex_mono _ fun ω => ?_)
  have payoff σ := T.marks_nonneg error (R.resampled_mem σ ω)
  split_ifs with h
  · exact T.search_nonneg (R.rate_mem · ω) payoff _ _ _
  -- On the others the mean score pays for the waste.
  refine T.search_succeeds (R.rate_mem · ω) (by norm_num) payoff (fun _ => id) T.price_pos.le T.ρ_nonneg
    T.batch_pos T.quit_eq
    ⟨by linarith [mul_le_mul_of_nonneg_left T.length_mem.2 T.price_pos.le, T.cheap.1], T.cheap.2.2⟩
    (fun σ => T.denominator_pos (R.rate_mem σ ω).1 (R.rate_mem σ ω).2) waste0 trade
    (le_trans ?_ (μ.ex_mono (score · ω))) enough σ
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_add, Law.ex_const, hG, ← Law.pr_eq]
  linarith [mul_le_mul_of_nonneg_left rare T.toll_pos.le, not_lt.1 h]

end ShannonKEM.KEM.Solver.Tuning
