import ThresholdCircuits.Geometry.Average
import ThresholdCircuits.Geometry.Norm

/-!
# Averaging metrics on a grid

The root mean square of the distance that a translation moves a point is an invariant metric on `ℤ²`. It inherits the
eight-point inequality, so it obeys the law of cosines. This takes the place of a derivative at a typical point.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Filter Topology Finset

variable {ρ : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ}

/-- If two basic steps have bounded length, then so has every translation. -/
theorem uniformlyBounded_steps (metric : ∀ n, IsPseudometric (ρ n)) {M M' : ℝ} (across : ∀ n P, ρ n P (P + (1, -1)) ≤ M)
    (up : ∀ n P, ρ n P (P + (0, 1)) ≤ M') (g : ℤ × ℤ) : UniformlyBounded fun n P => ρ n P (P + g) := by
  simp only [UniformlyBounded, abs_of_nonneg ((metric _).nonneg _ _)]
  induction g using grid_induction with
  | fst =>
    refine ⟨M + M', fun n P => ((metric n).triangle _ (P + (1, -1)) _).trans (add_le_add (across n P) ?_)⟩
    have := up n (P + (1, -1))
    rwa [add_assoc] at this
  | snd => exact ⟨M', up⟩
  | sub g g' hg hg' =>
    obtain ⟨M, h⟩ := hg
    obtain ⟨M', h'⟩ := hg'
    refine ⟨M + M', fun n P => ((metric n).triangle _ (P + g) _).trans (add_le_add (h n P) ?_)⟩
    rw [(metric n).symm]
    simpa only [add_assoc, sub_add_cancel] using h' n (P + (g - g'))

/-- The root mean square of the length of a step is a norm with the eight-point inequality. -/
theorem exists_averageNorm (eight : ∀ n, IsEightPoint (ρ n))
    (bounded : ∀ g, UniformlyBounded fun n P => ρ n P (P + g)) :
    ∃ ν, IsEightPointNorm ν ∧ ∀ g, HasAverage (fun n P => ρ n P (P + g) ^ 2) (ν g ^ 2) := by
  choose ν nonneg hν using fun g => (bounded g).exists_rootMeanSquare
  refine ⟨ν, IsEightPoint.of_tendsto (l := hyperfilter ℕ) (.of_forall fun n =>
    (IsEightPoint.sqrt_sum (strip n) fun P => (eight n).comp fun g : ℤ × ℤ => ((P.1 : ℤ), (P.2 : ℤ)) + g).const_mul
      (inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (strip_nonempty n).card_pos)))) fun g g' => ?_, hν⟩
  rw [← Real.sqrt_sq (nonneg _)]
  refine (Tendsto.sqrt ((hν (g' - g)).shift (bounded _).sq g)).congr fun n => ?_
  simp only [expect_eq_sum_div_card, add_add_sub_cancel]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_inv_mul]

/-- The average increment of a function is additive in the step. -/
theorem exists_averageSlope {α : ℕ → ℤ × ℤ → ℝ} (metric : ∀ n, IsPseudometric (ρ n))
    (bounded : ∀ g, UniformlyBounded fun n P => ρ n P (P + g)) {L : ℝ}
    (lipschitz : ∀ n P Q, α n Q - α n P ≤ L * ρ n P Q) :
    ∃ a : ℤ × ℤ →+ ℝ, ∀ g, HasAverage (fun n P => α n (P + g) - α n P) (a g) := by
  have bounded' (g : ℤ × ℤ) : UniformlyBounded fun n P => α n (P + g) - α n P := by
    obtain ⟨M, h⟩ := bounded g
    refine ⟨|L| * M, fun n P => ?_⟩
    have : L * ρ n P (P + g) ≤ |L| * M :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h n P) (abs_nonneg L)))
    exact abs_le.2 ⟨by linarith [(metric n).symm (P + g) P ▸ lipschitz n (P + g) P], (lipschitz ..).trans this⟩
  choose a ha using fun g => (bounded' g).exists_average
  exact ⟨AddMonoidHom.mk' a fun g g' => (ha _).unique ((ha g).add ((ha g').shift (bounded' g') g)) fun n P => by
    rw [add_assoc]; ring, ha⟩

/-- The law of cosines on average. The function `α` has slope at most `ω`, and attains it on the step `(0, 1)`, whose
length is `ω`. The function `β` has slope at most 1. -/
theorem average_cosines (eight : ∀ n, IsEightPoint (ρ n)) (bounded : ∀ g, UniformlyBounded fun n P => ρ n P (P + g))
    {ω α β : ℕ → ℤ × ℤ → ℝ} (hω : UniformlyBounded ω) (hα : ∀ n P Q, α n Q - α n P ≤ (ω n P + ω n Q) / 2 * ρ n P Q)
    (hβ : ∀ n P Q, β n Q - β n P ≤ ρ n P Q)
    (short : ∀ n (i k : ℕ), ρ n (i, k) (((i : ℤ), (k : ℤ)) + (0, 1)) ≤ ω n (i, k))
    (tight : ∀ n (i k : ℕ), ω n (((i : ℤ), (k : ℤ)) + (0, 1)) ^ 2 ≤ α n (((i : ℤ), (k : ℤ)) + (0, 1)) - α n (i, k))
    {A B : ℝ} (hA : HasAverage (fun n P => α n (P + (1, 0)) - α n P) A)
    (hB : HasAverage (fun n P => β n (P + (1, 0)) - β n P) B) :
    ∃ U, HasAverage (fun n P => ρ n P (P + (1, -1)) ^ 2) U ∧ B ^ 2 ≤ U + 2 * A := by
  have metric (n : ℕ) := (eight n).1
  obtain ⟨ν, norm, hν⟩ := exists_averageNorm eight bounded
  obtain ⟨M, hM⟩ := id hω
  obtain ⟨a, ha⟩ := exists_averageSlope (α := α) (L := M) metric bounded fun n P Q => (hα n P Q).trans
    (mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hM n P)).2, (abs_le.1 (hM n Q)).2]) ((metric n).nonneg P Q))
  obtain ⟨b, hb⟩ := exists_averageSlope (α := β) (L := 1) metric bounded (by simpa only [one_mul] using hβ)
  obtain ⟨W, W0, hW⟩ := hω.exists_rootMeanSquare
  -- The inequality of Cauchy and Schwarz.
  have cauchy {f w : ℕ → ℤ × ℤ → ℝ} {x W : ℝ} (g : ℤ × ℤ) (hf : HasAverage f x) (hw : HasAverage w (W ^ 2)) (W0 : 0 ≤ W)
      (le : ∀ t, 0 ≤ t → ∀ n P, 2 * t * f n P ≤ t ^ 2 * w n P + ρ n P (P + g) ^ 2) : x ≤ W * ν g := by
    refine le_of_not_gt fun gt => ?_
    have nonneg := mul_nonneg W0 (norm.isGauge.nonneg g)
    have : discrim (W ^ 2) (-2 * x) (ν g ^ 2) ≤ 0 := discrim_le_zero fun t => by
      have := (hf.const_mul (2 * |t|)).le ((hw.const_mul (t ^ 2)).add (hν g))
        (.of_forall fun n _ _ _ => sq_abs t ▸ le |t| (abs_nonneg t) n _)
      linarith [mul_le_mul_of_nonneg_right (le_abs_self t) (nonneg.trans gt.le)]
    rw [discrim] at this
    linarith [pow_lt_pow_left₀ gt nonneg two_ne_zero]
  refine ⟨_, hν _, ?_⟩
  rw [hA.unique (ha _) fun _ _ => rfl, hB.unique (hb _) fun _ _ => rfl]
  refine norm.cosines a b (W := W) (v := (0, 1)) (fun g => ?_) (fun g => ?_) (le_of_sq_le_sq ?_ W0) ?_ (1, 0)
  · have mean := (hW.add (hW.shift hω.sq g)).const_mul (1 / 2)
    rw [show 1 / 2 * (W ^ 2 + W ^ 2) = W ^ 2 by ring] at mean
    refine cauchy g (ha g) mean W0 fun t ht n P => ?_
    linarith [mul_le_mul_of_nonneg_left (hα n P (P + g)) ht, sq_nonneg (t * ω n P - ρ n P (P + g)),
      sq_nonneg (t * ω n (P + g) - ρ n P (P + g))]
  · rw [← one_mul (ν g)]
    refine cauchy (w := fun _ _ => 1) g (hb g) (hasAverage_of_sum 0 (by simp)) zero_le_one fun t ht n P => ?_
    linarith [mul_le_mul_of_nonneg_left (hβ n P (P + g)) ht, sq_nonneg (t - ρ n P (P + g))]
  · exact (hν _).le hW (.of_forall fun n i _ k => pow_le_pow_left₀ ((metric n).nonneg _ _) (short n i k) 2)
  · exact (hW.shift hω.sq (0, 1)).le (ha _) (.of_forall fun n i _ k => tight n i k)

end ThresholdCircuits.Geometry
