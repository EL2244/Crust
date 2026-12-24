import AaronsonAmbainis.Concentration.AllLevels

/-! # The variance inequality

Theorem 6.1(a). Lemma 6.2 is integrated over the levels above the median, and again over those below. -/

noncomputable section
namespace AaronsonAmbainis
open Finset

variable {Ω : ProductSpace} {f : Ω → ℝ} {W : Ω → Ω.Coord → ℝ} {L m τ ξ : ℝ}

/-- The levels above the median. -/
theorem IsCertificate.excess_above_le (h : IsCertificate f W L) (hL : 0 < L) (median : IsMedian f m) (hτ : 0 < τ) :
    Ω.law.ex (fun x => max (f x - m - τ) 0 ^ 2) / 2 ≤
      8 * L / τ * ∑ i, expectedWeight W i * meanChange (fun x => max (f x) m) i := by
  have integral := (h.fallsAndRises hL median).all_levels hτ monotone_id (ψ := fun v => (v - m) ^ 2 / 2)
    fun a b _ => by simp only [id]; nlinarith [sq_nonneg (b - a)]
  rw [← Law.ex_div_const]
  refine (Law.ex_congr _ fun x => ?_).trans_le integral
  rw [← max_sub_sub_right, sub_self, sub_right_comm]
  ring

/-- The levels on both sides. -/
theorem IsCertificate.excess_le (h : IsCertificate f W L) (hL : 0 < L) (median : IsMedian f m) (hτ : 0 < τ) :
    Ω.law.ex (fun x => max (|f x - m| - τ) 0 ^ 2) ≤ 16 * L / τ * ∑ i, expectedWeight W i * meanChange f i := by
  have above := h.excess_above_le hL median hτ
  have below := (h.const_sub 0).excess_above_le hL (median.const_sub 0) hτ
  have excesses : Ω.law.ex (fun x => max (|f x - m| - τ) 0 ^ 2) ≤
      Ω.law.ex (fun x => max (f x - m - τ) 0 ^ 2) + Ω.law.ex fun x => max (0 - f x - (0 - m) - τ) 0 ^ 2 := by
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    obtain e | e := abs_choice (f x - m)
    · rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e, sub_sub_sub_cancel_left, neg_sub]; exact le_add_of_nonneg_left (sq_nonneg _)
  have changes (i) :
      meanChange f i = meanChange (fun x => max (f x) m) i + meanChange (fun x => max (0 - f x) (0 - m)) i := by
    simp only [meanChange_eq, ← exRedraw_add]
    congr 1
    funext x x'
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  simp only [changes, mul_add, sum_add_distrib]
  linear_combination excesses + 2 * above + 2 * below

/-- **The first inequality of Theorem 6.1(a).** -/
theorem variance_inequality : VarianceInequality := by
  intro Ω f W L hL h
  set total := ∑ i, expectedWeight W i * meanChange f i
  rw [Real.rpow_div_two_eq_sqrt _ (Law.variance_nonneg _ f), Real.rpow_ofNat]
  have sq_σ := Real.sq_sqrt (Law.variance_nonneg Ω.law f)
  obtain zero | hσ := (Real.sqrt_nonneg (Ω.law.variance f)).eq_or_lt
  · have : 0 ≤ total := sum_nonneg fun i _ => mul_nonneg (Law.ex_nonneg _ _ (h.nonneg · i)) (meanChange_nonneg f i)
    rw [← zero, zero_pow three_ne_zero]
    positivity
  generalize √(Ω.law.variance f) = σ at sq_σ hσ
  obtain ⟨x₀, median⟩ := exists_median f
  generalize f x₀ = m at median
  -- Most of the variance is still there after every deviation from the median has been shortened by `σ / 3`.
  have shortened (x) : f x ^ 2 - 2 * m * f x + m ^ 2 ≤ 3 / 2 * max (|f x - m| - σ / 3) 0 ^ 2 + σ ^ 2 / 3 := by
    have le : |f x - m| ≤ max (|f x - m| - σ / 3) 0 + σ / 3 := by linarith [le_max_left (|f x - m| - σ / 3) 0]
    linarith [pow_le_pow_left₀ (abs_nonneg _) le 2, sq_abs (f x - m), sq_nonneg (max (|f x - m| - σ / 3) 0 - 2 * σ / 3)]
  have averaged := Law.ex_mono Ω.law shortened
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at averaged
  have bound : 4 / 9 * σ ^ 2 ≤ 16 * L / (σ / 3) * total := by
    linarith [h.excess_le hL median (τ := σ / 3) (by positivity), Law.variance_eq Ω.law f, sq_nonneg (Ω.law.ex f - m)]
  calc σ ^ 3 = 9 / 4 * σ * (4 / 9 * σ ^ 2) := by ring
    _ ≤ 9 / 4 * σ * (16 * L / (σ / 3) * total) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = 108 * L * total := by field_simp; ring

theorem sum_weighted_changes_le {s : ℝ} (hξ : 0 < ξ) (light : ∀ i, expectedWeight W i ≤ ξ)
    (changes : ∑ i, meanChange f i ≤ s) : ∑ i, expectedWeight W i * meanChange f i ≤ ξ * s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left changes hξ.le)
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (light i) (meanChange_nonneg f i)

/-- Theorem 6.1(a), given bounds on the expected weights and on the sum of the mean changes. -/
theorem IsCertificate.variance_le {s : ℝ} (h : IsCertificate f W L) (hL : 0 < L) (hξ : 0 < ξ)
    (light : ∀ i, expectedWeight W i ≤ ξ) (changes : ∑ i, meanChange f i ≤ s) :
    Ω.law.variance f ^ (3 / 2 : ℝ) ≤ 108 * L * (ξ * s) :=
  (variance_inequality Ω f W L hL h).trans
    (mul_le_mul_of_nonneg_left (sum_weighted_changes_le hξ light changes) (by positivity))

/-- A single coordinate moves `f` by at most its weight. -/
theorem IsCertificate.meanChange_le (h : IsCertificate f W L) (i : Ω.Coord) : meanChange f i ≤ expectedWeight W i :=
  Law.ex_mono _ fun x => Law.ex_le_const _ fun v =>
    (abs_sub_comm _ _).trans_le ((h.change_le _ _).trans (changedWeight_update_le (h.nonneg x) x i v))

/-- **The second inequality of Theorem 6.1(a).** -/
theorem IsCertificate.weighted_changes_le (h : IsCertificate f W L) (hL : 0 < L) (hξ : 0 < ξ)
    (light : ∀ i, expectedWeight W i ≤ ξ) : 108 * L * ∑ i, expectedWeight W i * meanChange f i ≤ 108 * L ^ 2 * ξ := by
  have changes : ∑ i, meanChange f i ≤ L := (sum_le_sum fun i _ => h.meanChange_le i).trans h.sum_expectedWeight_le
  linear_combination 108 * L * sum_weighted_changes_le hξ light changes

/-- **Theorem 6.1(a), its conclusion.** -/
theorem small_variance : SmallVariance := fun Ω f W L _ hL h hξ light =>
  (variance_inequality Ω f W L hL h).trans (h.weighted_changes_le hL hξ light)

end AaronsonAmbainis
