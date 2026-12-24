import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Measurability

/-!
# Rare events and mean squares

An event of two draws is rare if it is rare after most first draws. A function of Gaussians that is very rarely large,
and never huge, is small in mean square. Lemma 14.8(d) needs this to get from a bound on the tails to a bound on the
variance.
-/

noncomputable section

namespace PlantedClique

open Finset Matrix MeasureTheory

namespace Random

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Random α} {ν : Random β} {δ : ℝ}

/-! ## Events of two draws -/

/-- An event is rare if it is rare after most first draws. -/
theorem pr_bind_le_add {f : α → Random β} {E : β → Prop} (bad : α → Prop) (nonneg : 0 ≤ δ)
    (rare : ∀ᵐ a ∂μ.toMeasure, ¬bad a → (f a).pr E ≤ δ) (hbad : Measurable bad := by fun_prop)
    (hf : Measurable f := by fun_prop) (hE : Measurable E := by fun_prop) : (μ.bind f).pr E ≤ μ.pr bad + δ := by
  classical
  rw [μ.pr_bind hf hE]
  refine (le_abs_self _).trans (((MeanLE.indicator le_rfl hbad).add (.const nonneg)).of_le ?_).abs_ex_le
  filter_upwards [rare] with a rare
  rw [abs_of_nonneg (pr_nonneg _ _)]
  split_ifs with h
  exacts [le_add_of_le_of_nonneg (pr_le_one _ _) nonneg, (rare h).trans (zero_add δ).ge]

/-- An event is rare if it is rare after almost every first draw. -/
theorem pr_bind_le {f : α → Random β} {E : β → Prop} (rare : ∀ᵐ a ∂μ.toMeasure, (f a).pr E ≤ δ)
    (hf : Measurable f := by fun_prop) (hE : Measurable E := by fun_prop) : (μ.bind f).pr E ≤ δ := by
  rw [μ.pr_bind hf hE]
  exact (le_abs_self _).trans
    (MeanLE.of_bounded (rare.mono fun a => (abs_of_nonneg (pr_nonneg (f a) E)).trans_le)).abs_ex_le

theorem pr_prod_le {E : α × β → Prop} (rare : ∀ a, (ν.pr fun b => E (a, b)) ≤ δ) (hE : Measurable E := by fun_prop) :
    (μ.prod ν).pr E ≤ δ :=
  μ.prod_eq ν ▸ pr_bind_le (ae_of_all _ fun a => by rw [pr_map]; exact rare a)

theorem pr_prod_le_symm {E : α × β → Prop} (rare : ∀ b, (μ.pr fun a => E (a, b)) ≤ δ)
    (hE : Measurable E := by fun_prop) : (μ.prod ν).pr E ≤ δ :=
  μ.prod_eq_symm ν ▸ pr_bind_le (ae_of_all _ fun b => by rw [pr_map]; exact rare b)

/-! ## Mean and variance -/

open ProbabilityTheory in
/-- A number that is close to a constant in mean square has its mean near that constant, and a small variance. -/
theorem MeanLE.mean_and_variance {μ : Random ℝ} {m B : ℝ} (close : μ.MeanLE (fun x => (x - m) ^ 2) B) :
    |μ.ex (fun x => x) - m| ≤ √B ∧ (μ.ex fun x => (x - μ.ex fun x => x) ^ 2) ≤ B := by
  have square : MemLp (· - m) 2 μ.toMeasure := (memLp_two_iff_integrable_sq (by fun_prop)).2 close.integrable
  have integrable : Integrable (fun x => x) μ.toMeasure := integrable_add_const_iff.1 (square.integrable one_le_two)
  -- The mean square around `m` is the variance plus the squared distance of the mean. So both of these are at most `B`.
  have split : (μ.ex fun x => (x - μ.ex fun x => x) ^ 2)
      = (μ.ex fun x => (x - m) ^ 2) - (μ.ex (fun x => x) - m) ^ 2 := by
    simpa [ex, variance_sub_const integrable.1, variance_eq_integral aemeasurable_id', integral_sub integrable]
      using variance_eq_sub square
  have bound := le_of_abs_le close.abs_ex_le
  have nonneg := μ.ex_nonneg fun x => sq_nonneg (x - μ.ex fun x => x)
  exact ⟨Real.abs_le_sqrt (by linarith), by linarith [sq_nonneg (μ.ex (fun x => x) - m)]⟩

end Random

/-! ## The length of a Gaussian vector -/

/-- The squared length of a Gaussian vector is its dimension, on average. -/
theorem gaussian_length (I : Type) [Fintype I] : (gaussian I).MeanLE (l2Norm · ^ 2) (Fintype.card I) := by
  simp only [← dotProduct_self_eq_l2Norm_sq]
  exact .of_nonneg (by integrable_by_growth) dotProduct_self_star_nonneg integral_dotProduct_self_stdGaussian.le

/-- Each coordinate has the fourth moment 3, and the inequality of Cauchy and Schwarz passes this on to the length. -/
theorem gaussian_length_pow_four (I : Type) [Fintype I] :
    (gaussian I).MeanLE (l2Norm · ^ 4) (3 * Fintype.card I ^ 2) := by
  have coordinate (i : I) : (gaussian I).MeanLE (fun g => g i ^ 4) 3 :=
    .of_nonneg (by integrable_by_growth) (fun _ => by positivity)
      ((integral_eval_stdGaussian i (f := (· ^ 4)) (by fun_prop)).trans integral_pow_four_stdNormal).le
  have schwarz (g : I → ℝ) : |l2Norm g ^ 4| ≤ Fintype.card I * ∑ i, g i ^ 4 :=
    calc _ = (∑ i, g i ^ 2) ^ 2 := by rw [← l2Norm_sq_real, abs_of_nonneg (by positivity)]; ring
      _ ≤ Fintype.card I * ∑ i, (g i ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by simp only [← pow_mul]
  have total := (Random.MeanLE.sum univ fun i _ => coordinate i).const_mul (Fintype.card I).cast_nonneg
  exact (total.of_le (ae_of_all _ schwarz)).mono (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]; ring))

private theorem add_sqrt_sq_le {N : ℝ} (pos : 0 < N) (l : ℝ) : (l + √N) ^ 2 ≤ N ^ 2 + (2 / N ^ 2 * l ^ 4 + 2) := by
  have square : N ^ 2 / 2 + 2 / N ^ 2 * l ^ 4 - 2 * l ^ 2 = (N - 2 * l ^ 2 / N) ^ 2 / 2 := by field_simp; ring
  linarith [sq_nonneg (l - √N), Real.sq_sqrt pos.le, sq_nonneg (N - 2 * l ^ 2 / N), sq_nonneg (N - 2)]

/-- If a function of Gaussians grows at most linearly and hardly ever exceeds ρ, then its mean square is not much more
than ρ². -/
theorem meanLE_sq_of_tail {I : Type} [Fintype I] [Nonempty I] {f : (I → ℝ) → ℝ} {ρ δ : ℝ} (measurable : Measurable f)
    (crude : ∀ g, |f g| ≤ l2Norm g + √(Fintype.card I)) (tail : ((gaussian I).pr fun g => ρ < |f g|) ≤ δ) :
    (gaussian I).MeanLE (fun g => f g ^ 2) (ρ ^ 2 + Fintype.card I ^ 2 * δ + 8) := by
  have fourth := gaussian_length_pow_four I
  have pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card I : ℝ) = N at *
  -- The first term is for the usual values, the second for the rare ones up to `N`, and the third for the rest.
  have pointwise (g : I → ℝ) :
      |f g ^ 2| ≤ ρ ^ 2 + N ^ 2 * (if ρ < |f g| then 1 else 0) + (2 / N ^ 2 * l2Norm g ^ 4 + 2) := by
    rw [abs_pow]
    split_ifs with large
    · linarith [pow_le_pow_left₀ (abs_nonneg _) (crude g) 2, add_sqrt_sq_le pos (l2Norm g), sq_nonneg ρ]
    · linarith [pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 large) 2, show 0 ≤ 2 / N ^ 2 * l2Norm g ^ 4 by positivity]
  have usual := Random.MeanLE.const (μ := gaussian I) (sq_nonneg ρ)
  have rare := (Random.MeanLE.indicator tail).const_mul (sq_nonneg N)
  have rest := (fourth.const_mul (c := 2 / N ^ 2) (by positivity)).add (.const zero_le_two)
  exact (((usual.add rare).add rest).of_le (ae_of_all _ pointwise)).mono (le_of_eq (by field_simp; ring))

end PlantedClique
