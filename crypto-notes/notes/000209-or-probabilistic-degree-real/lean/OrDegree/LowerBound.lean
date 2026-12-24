import OrDegree.Rounds
import OrDegree.Background.ProbabilisticDegree

/-!
# Section 6: the lower bound for OR

Averaging turns a probabilistic polynomial for OR into one real polynomial that is nonzero at the origin and is zero on most
inputs from a given distribution. Theorem 5.1 then bounds its degree from below. The number of rounds is taken to be
`m = ⌊(log (2 n / ℓ) - 3) / 24⌋`, which is a little simpler than the paper's choice and gives the same constant.
-/

namespace OrDegree

open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] [CharZero F] {ε : ℝ}

/-! ## From a probabilistic polynomial to one real polynomial -/

/-- **Lemma 6.1.** Condition on being right at the origin, and average. The set `B` is the support of `1 - P`. -/
theorem exists_small_support (h0 : 0 ≤ ε) (h3 : ε ≤ 1 / 3) (ν : Law (ι → Bool)) :
    ∃ B, IsSupport (pdeg F ε (OR ι)) B ∧ origin ∈ B ∧ ν.pr (· ∈ B) ≤ 1.5 * ε + ν.pr (· = origin) := by
  obtain ⟨p, degree, error⟩ := exists_optimal F h0 (OR ι)
  have likely : 2 / 3 ≤ p.pr (· origin = 0) := by
    have := error origin
    rw [Law.pr_not, OR_origin, bit_false] at this
    linarith
  have pos : 0 < p.pr (· origin = 0) := by linarith
  let q := p.cond (· origin = 0)
  have error' (x) (hx : x ≠ origin) : (q.pr fun P => 1 - P x ≠ 0) ≤ 1.5 * ε := by
    have one : OR ι x = true := by rwa [← Bool.not_eq_false, OR_eq_false]
    have wrong : (p.pr fun P => 1 - P x ≠ 0) ≤ ε :=
      (p.pr_mono fun P h => by simpa [one, eq_comm] using sub_ne_zero.1 h).trans (error x)
    refine (Law.pr_cond_le pos _).trans ((div_le_iff₀ pos).2 ?_)
    linarith [mul_le_mul_of_nonneg_left likely h0]
  obtain ⟨P, hP, average⟩ := q.exists_mem_le_ex fun P => ν.pr fun x => 1 - P x ≠ 0
  obtain ⟨possible, right⟩ := (Law.mem_support_cond pos).1 hP
  refine ⟨_, isSupport_of_charZero ((HasDegreeLEIn.const 1).sub (degree P possible)), by simp [right], ?_⟩
  calc _ ≤ ν.ex fun x => q.pr fun P => 1 - P x ≠ 0 := average.trans_eq (Law.ex_comm _ _ _)
    _ ≤ _ := ν.ex_le_add_pr (by positivity) (fun _ => Law.pr_le_one _ _) error'

/-! ## Many scales, and one scale -/

omit [DecidableEq ι] in
theorem pr_scaleMixture_origin_le (m : ℕ) [NeZero m] :
    (scaleMixture ι m).pr (· = origin) ≤ exp (-(Fintype.card ι * (θ ^ m / 2))) := by
  refine Law.ex_le_const (unif (Fin m)) fun j => ?_
  obtain ⟨h0, h1⟩ := θ_pow_mem_Icc (j + 1)
  calc ((coin (θ ^ (j.val + 1) / 2)).iid ι).pr (· = origin) = (1 - θ ^ (j.val + 1) / 2) ^ Fintype.card ι := by
        rw [← Law.mass_def, Law.mass_pi]
        simp [origin, mass_coin (p := θ ^ (j.val + 1) / 2) (by linarith) (by linarith)]
    _ ≤ exp (-(θ ^ m / 2)) ^ Fintype.card ι := by
        have : θ ^ m ≤ θ ^ (j.val + 1) := pow_le_pow_of_le_one θ_mem_Icc.1 θ_mem_Icc.2 j.isLt
        exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(θ ^ m / 2))]) _
    _ = _ := by rw [← exp_nat_mul, mul_neg]

/-- If the variables last for `m` rounds and the error is at most `3^(-κ)`, then the degree exceeds `κ m / 20`. -/
theorem lt_pdeg_of_many_scales {κ m : ℕ} [NeZero m] (hκ : 0 < κ) (h0 : 0 < ε) (small : ε ≤ 1 / 3 ^ κ)
    (last : exp (-(Fintype.card ι * (θ ^ m / 2))) ≤ ε / 4) : κ * m < 20 * pdeg F ε (OR ι) := by
  have h3 : ε ≤ 1 / 3 := small.trans (one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hκ.ne'))
  obtain ⟨B, hB, origin_mem, rare⟩ := exists_small_support F h0.le h3 (scaleMixture ι m)
  by_contra! low
  have common := le_pr_scaleMixture hB origin_mem hκ low
  rw [div_eq_mul_one_div] at common
  linarith [pr_scaleMixture_origin_le (ι := ι) m]

/-- The uniform distribution alone forces degree about `log (1 / ε)`, by the Schwartz–Zippel lemma. -/
theorem le_pdeg_of_one_scale (hn : 1 / 2 ^ Fintype.card ι ≤ ε) (h3 : ε ≤ 1 / 3) :
    logb 2 (1 / ε) - logb 2 2.5 ≤ pdeg F ε (OR ι) := by
  have h0 : 0 < ε := hn.trans_lt' (by positivity)
  obtain ⟨_, ⟨P, degree, rfl⟩, origin_mem, rare⟩ := exists_small_support F h0.le h3 (unif (ι → Bool))
  have common := schwartz_zippel degree ⟨origin, origin_mem⟩
  rw [← Law.mass_def, Cube.mass_unif, ← μ] at rare
  have : 1 / 2 ^ pdeg F ε (OR ι) ≤ ε * 2.5 := by linarith
  rwa [← logb_div (by positivity) (by norm_num), logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast, div_div,
    one_div_le (by positivity) (by positivity)]

/-! ## The choice of `κ` and `m` -/

theorem le_logb_inv (h0 : 0 < ε) (h3 : ε ≤ 1 / 3) : 1.5 ≤ logb 2 (1 / ε) :=
  calc 1.5 ≤ logb 2 3 := by numerical
    _ ≤ _ := logb_le_logb_of_le one_lt_two (by norm_num) ((le_div_iff₀ h0).2 (by linarith))

/-- Take `κ = ⌊log₃ (1 / ε)⌋`. -/
theorem exists_κ (h0 : 0 < ε) (h3 : ε ≤ 1 / 3) : ∃ κ : ℕ, 0 < κ ∧ ε ≤ 1 / 3 ^ κ ∧ logb 2 (1 / ε) ≤ 3.2 * κ := by
  have three : 3 ≤ 1 / ε := (le_div_iff₀ h0).2 (by linarith)
  obtain ⟨κ, below, above⟩ := exists_nat_pow_near (x := 1 / ε) (y := 3) (by linarith) (by norm_num)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h => three.not_gt (by simpa [h] using above)
  refine ⟨κ, hκ, (le_one_div (by positivity) h0).1 below, ?_⟩
  calc logb 2 (1 / ε) ≤ logb 2 (3 ^ (κ + 1)) := logb_le_logb_of_le one_lt_two (by positivity) above.le
    _ ≤ (κ + 1) * 1.6 := by rw [logb_pow, Nat.cast_succ]; gcongr; numerical
    _ ≤ 3.2 * κ := by linarith [(Nat.one_le_cast (α := ℝ)).2 hκ]

/-- If `log (2 n / ℓ)` is at least `24 m + 3`, then `n` variables last for `m` rounds. -/
theorem variables_last {n m : ℕ} (hn : 0 < n) (h0 : 0 < ε) (h3 : ε ≤ 1 / 3)
    (h : 24 * m + 3 ≤ logb 2 (2 * n / logb 2 (1 / ε))) : exp (-(n * (θ ^ m / 2))) ≤ ε / 4 := by
  have hℓ := le_logb_inv h0 h3
  have hε : log ε = -(logb 2 (1 / ε) * log 2) := by
    rw [logb, div_mul_cancel₀ _ (log_pos one_lt_two).ne', one_div, log_inv, neg_neg]
  generalize logb 2 (1 / ε) = ℓ at *
  have many : 4 * ℓ ≤ n * θ ^ m := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), show (24 * m + 3 : ℝ) = (24 * m + 3 : ℕ) by simp, rpow_natCast,
      le_div_iff₀ (by linarith), pow_add, pow_mul] at h
    rw [θ, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  rw [← le_log_iff_exp_le (by positivity), log_div h0.ne' (by norm_num), hε]
  have : log 4 ≤ 1.5 := by numerical
  linarith [mul_le_of_le_one_right (by linarith : 0 ≤ ℓ) (by numerical : log 2 ≤ 1)]

/-- **Theorem 1.2.** -/
theorem le_pdeg_OR (hn : 1 / 2 ^ Fintype.card ι ≤ ε) (h3 : ε ≤ 1 / 3) :
    logb 2 (1 / ε) * logb 2 (2 * Fintype.card ι / logb 2 (1 / ε)) / 3300 ≤ pdeg F ε (OR ι) := by
  have h0 : 0 < ε := hn.trans_lt' (by positivity)
  have pos : 0 < Fintype.card ι := Nat.pos_of_ne_zero fun h => by rw [h] at hn; linarith
  have hℓ := le_logb_inv h0 h3
  set ℓ := logb 2 (1 / ε)
  set scales := logb 2 (2 * Fintype.card ι / ℓ)
  obtain few | many := le_or_gt scales 27
  · have : logb 2 2.5 ≤ 1.4 := by numerical
    linarith [le_pdeg_of_one_scale F hn h3, mul_le_mul_of_nonneg_left few (by linarith : 0 ≤ ℓ)]
  · obtain ⟨κ, hκ, small, κ_large⟩ := exists_κ h0 h3
    let m := ⌊(scales - 3) / 24⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have m_small : 24 * m + 3 ≤ scales := by linarith [Nat.floor_le (by linarith : 0 ≤ (scales - 3) / 24)]
    have m_large : scales ≤ 51 * m := by
      linarith [Nat.lt_floor_add_one ((scales - 3) / 24), (Nat.one_le_cast (α := ℝ)).2 hm]
    have : NeZero m := ⟨by omega⟩
    have main : (κ * m : ℝ) < 20 * pdeg F ε (OR ι) :=
      mod_cast lt_pdeg_of_many_scales F hκ h0 small (variables_last pos h0 h3 m_small)
    have : ℓ * scales ≤ 3.2 * κ * (51 * m) := mul_le_mul κ_large m_large (by linarith) (by positivity)
    linarith [(pdeg F ε (OR ι)).cast_nonneg (α := ℝ)]

/-- Theorem 1.2 at constant error. -/
theorem logb_le_pdeg_OR (hn : 2 ≤ Fintype.card ι) : logb 2 (Fintype.card ι) / 3300 ≤ pdeg F (1 / 3) (OR ι) := by
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ Fintype.card ι := pow_le_pow_right₀ one_le_two hn
  refine le_trans ?_ (le_pdeg_OR F (one_div_le_one_div_of_le (by norm_num) (by linarith)) le_rfl)
  have one : 1 ≤ logb 2 (1 / (1 / 3)) := by numerical
  have two : logb 2 (1 / (1 / 3)) ≤ 2 := by numerical
  replace hn : (2 : ℝ) ≤ Fintype.card ι := mod_cast hn
  generalize logb 2 (1 / (1 / 3)) = ℓ, (Fintype.card ι : ℝ) = n at *
  have more : logb 2 n ≤ logb 2 (2 * n / ℓ) :=
    logb_le_logb_of_le one_lt_two (by linarith) ((le_div_iff₀ (by linarith)).2 (by nlinarith))
  gcongr ?_ / _
  exact more.trans (le_mul_of_one_le_left ((logb_nonneg one_lt_two (by linarith)).trans more) one)

end OrDegree
