import PlantedClique.Contiguity.ReverseHypercontractivity
import PlantedClique.TensorPca.LowDegrees.Tossing

/-!
# From noticing some instances to noticing nearly all

Suppose that a test accepts the output of a reduction with a small probability `η`. This might be due to a few special
instances. But it is not, if the reduction adds enough fresh noise: then the probability of acceptance, over the coins
of the reduction alone, is noticeable on nearly every instance.

We call this probability the *alarm*. This is Step 3 of Lemma 14.9, where the paper uses Borell's reverse
hypercontractive inequality for Gaussians. Our tests read signs, so Lemma 13.9 serves, and the fresh noise consists in
keeping each sign with probability 1/4 only.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Cube Finset Matrix MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J] {ν η ζ : ℝ} {f : (I → Bool) → ℝ}

/-- The probability that `f` accepts the signs that are tossed for `S` plus noise, after they have been weakened. -/
def accepts (ν : ℝ) (f : (I → Bool) → ℝ) (S : I → ℝ) : ℝ := (signs fun i => tossMean ν (S i) / 4).ex f

theorem accepts_lipschitz (hν : 1 ≤ ν) (bounded : ∀ y, |f y| ≤ 1) (S S' : I → ℝ) :
    |accepts ν f S - accepts ν f S'| ≤ Fintype.card I * l2Norm (S - S') :=
  abs_ex_signs_sub_le_card bounded fun _ => (abs_div_sub_div_le (by norm_num) _ _).trans (abs_tossMean_sub_le hν _ _)

private theorem abs_quarter_le : |(1 / 4 : ℝ)| ≤ 1 := by norm_num [abs_le]

private theorem abs_noisy_le (bounded : ∀ y, |f y| ≤ 1) (y : I → Bool) : |noiseOp (1 / 4) f y| ≤ 1 :=
  noiseOp_eq_ex_signs abs_quarter_le f y ▸ Law.abs_ex_le_const _ bounded

private theorem noisy_nonneg (nonneg : ∀ y, 0 ≤ f y) (y : I → Bool) : 0 ≤ noiseOp (1 / 4) f y :=
  noiseOp_eq_ex_signs abs_quarter_le f y ▸ Law.ex_nonneg _ _ nonneg

variable [DecidableEq I] {M : Law (Matrix I J ℝ)}

/-- The probability that `f` accepts on the input `T`, over the coins of the reduction. Its map is drawn from `M`. -/
def alarm (ν : ℝ) (M : Law (Matrix I J ℝ)) (f : (I → Bool) → ℝ) (T : J → ℝ) : ℝ :=
  M.ex fun A => afterMap ν A (noiseOp (1 / 4) f) T

/-- The alarm is a test on real inputs, of polynomial size. -/
theorem realTest_alarm : ∃ K : ℕ, ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] (Z : ℕ) (ν : ℝ)
    (M : Law (Matrix I J ℝ)) (f : (I → Bool) → ℝ), Tossable Z f → RealTest (4 * Z + 2) K (alarm ν M f) :=
  realTest_signs.imp fun _ tossing I _ _ _ _ _ ν M _ test =>
    have tossing := tossing I _ _ (tossable_noiseOp test abs_quarter_le)
    .mix_law M fun A => .mix _ fun g => tossing.comp (g := fun T i => (A *ᵥ T + complement A *ᵥ g) i / ν)

/-- It is a Lipschitz function of the input. -/
theorem alarm_lipschitz (hν : 1 ≤ ν) (small : ∀ A ∈ M.support, A.opNorm ≤ 1) (bounded : ∀ y, |f y| ≤ 1) (T T' : J → ℝ) :
    |alarm ν M f T - alarm ν M f T'| ≤ Fintype.card I * l2Norm (T - T') := by
  rw [alarm, alarm, ← M.ex_sub]
  exact (M.abs_ex_le _).trans <| M.ex_le_const_support fun A mem =>
    afterMap_lipschitz hν (small A mem) (abs_noisy_le bounded) T T'

/-- Noise is mapped to uniform signs, so the alarm is seldom much above its rate on these. -/
theorem pr_alarm_on_noise_le (small : ∀ A ∈ M.support, A.opNorm ≤ 1) (nonneg : ∀ y, 0 ≤ f y) (bounded : ∀ y, |f y| ≤ 1)
    {t : ℝ} (pos : 0 < t) : ((gaussian J).pr fun G => t < alarm ν M f G) ≤ (unif _).ex f / t := by
  refine Random.MeanLE.markov (.law_ex M fun A mem => ?_) pos fun _ => le_of_lt
  have mean := meanLE_afterMap (ν := ν) (small A mem) (noisy_nonneg nonneg) (abs_noisy_le bounded) 0
  rw [ex_signs_noiseOp abs_quarter_le fun _ => abs_tossMean_le _ _] at mean
  simpa only [zero_add, mulVec_zero, Pi.zero_apply, tossMean_zero, mul_zero, signs_zero] using mean

/-- If the test accepts the image of `w` plus noise with probability `η`, then the alarm is seldom much below `η²`. -/
theorem pr_no_alarm_le (small : ∀ A ∈ M.support, A.opNorm ≤ 1) (nonneg : ∀ y, 0 ≤ f y) (bounded : ∀ y, |f y| ≤ 1)
    {w : J → ℝ} (hη : 0 < η) (hζ : 0 < ζ) (often : η ≤ M.ex fun A => accepts ν f (A *ᵥ w)) :
    ((gaussian J).pr fun G => alarm ν M f (w + G) ≤ ζ * η ^ 2 / 2) ≤ 2 * ζ := by
  -- Weight each map by the square of its chance of acceptance. Call signs low if the noisy test is far below that.
  let weight (A : Matrix I J ℝ) := accepts ν f (A *ᵥ w) ^ 2
  let low (A : Matrix I J ℝ) (y : I → Bool) : ℝ := if noiseOp (1 / 4) f y < ζ * weight A then 1 else 0
  let lowWeight (T : J → ℝ) := M.ex fun A => weight A * afterMap ν A (low A) T
  have total : η ^ 2 ≤ M.ex weight := (pow_le_pow_left₀ hη.le often 2).trans (M.ex_sq_le _)
  have pos := (pow_pos hη 2).trans_le total
  -- By Lemma 13.9, each map seldom gives low signs.
  have seldom (A) (mem : A ∈ M.support) : (gaussian J).MeanLE (fun G => afterMap ν A (low A) (w + G)) ζ := by
    have indicator (y) : |low A y| ≤ 1 := by dsimp only [low]; split_ifs <;> simp
    refine (meanLE_afterMap (small A mem) (fun _ => by positivity) indicator w).mono ((Law.pr_eq _ _).ge.trans ?_)
    exact pr_noiseOp_lt_le nonneg (fun y => le_of_abs_le (bounded y)) (fun _ => abs_tossMean_le _ _)
      (Law.ex_nonneg _ _ nonneg) le_rfl hζ.le
  have light : (gaussian J).MeanLE (fun G => lowWeight (w + G)) (M.ex weight * ζ) := by
    simpa only [← M.ex_eq_sum_support, M.ex_mul_const] using Random.MeanLE.sum M.support fun A mem =>
      ((seldom A mem).const_mul (c := weight A) (sq_nonneg _)).const_mul (M.mass_nonneg A)
  -- All other signs contribute to the alarm.
  have contributes (T : J → ℝ) : ζ * M.ex weight ≤ alarm ν M f T + ζ * lowWeight T := by
    simp only [alarm, lowWeight, afterMap_eq, ← Law.ex_const_mul, ← Law.ex_add]
    refine M.ex_mono fun A => Law.const_le_ex _ fun y => ?_
    dsimp only [low]
    split_ifs <;> linarith [noisy_nonneg nonneg y]
  -- So the alarm stays down only if low signs have half of the weight, which is rare by Markov's inequality.
  calc _ ≤ M.ex weight * ζ / (M.ex weight / 2) := light.markov (half_pos pos) fun G silent =>
        le_of_mul_le_mul_left (by linarith [contributes (w + G), mul_le_mul_of_nonneg_left total hζ.le]) hζ
    _ = 2 * ζ := by field_simp

end PlantedClique.Pca
