import Bisection.Background.Balls
import Bisection.Transfer.Cover
import Shared.Probability.Concentration.Chebyshev

/-! # Why the halves come out even

If vertices at distance more than `2R` have independent colors, the number of red vertices has variance at most `4^R N`.
A finite graph has finitely many colorings, so we work with a finite `Law`, whose means are `μ.ex` and whose
probabilities are `μ.pr`. -/

open Finset MeasureTheory

namespace Bisection

/-- A random variable with finitely many values has a finite law. -/
theorem exists_law {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → α} (hf : Measurable f) :
    ∃ μ : Law α, ∀ A, μ.pr A = P.real {ω | A (f ω)} := by
  classical
  have sum (s : Finset α) : ∑ a ∈ s, P.real (f ⁻¹' {a}) = P.real (f ⁻¹' s) :=
    sum_measureReal_preimage_singleton s fun a _ => hf (.singleton a)
  refine ⟨.ofMass (fun a => P.real (f ⁻¹' {a})) (fun _ => measureReal_nonneg) (by simp [sum]), fun A => ?_⟩
  simp [Law.pr_eq_sum, sum]

variable {V E : Type} [Fintype E] {G : Multigraph V E}

/-- A ball in a cubic multigraph is no larger than a ball in the tree. -/
theorem exists_ball (cubic : G.IsRegularOfDegree 3) (w : V) (r : ℕ) :
    ∃ ball : Finset V, #ball ≤ 3 * 2 ^ r ∧ ∀ w', G.toSimpleGraph.edist w w' ≤ r → w' ∈ ball := by
  classical
  obtain ⟨π, rfl⟩ := exists_cover cubic w
  refine ⟨(root.ball r).image π.vertex, card_image_le.trans (root.card_ball_le r), fun w' near => ?_⟩
  simpa using (π.image_ball root r).ge near

variable [Fintype V]

/-- The red vertices of a coloring. -/
def reds (c : V → Bool) : Finset V := {w | c w = true}

variable (cubic : G.IsRegularOfDegree 3) (μ : Law (V → Bool)) {p : ℝ} {R : ℕ} (red : ∀ w, μ.pr (· w = true) = p)
  (independent : ∀ w w', ¬G.toSimpleGraph.edist w w' ≤ (2 * R : ℕ) → (μ.pr fun c => c w = true ∧ c w' = true) = p * p)

include cubic red independent

/-- Each color is correlated with at most `3 · 4^R` others, and each covariance is at most 1/4. -/
theorem variance_reds_le : (μ.variance fun c => #(reds c)) ≤ (2 ^ R) ^ 2 * Fintype.card V := by
  let isRed (w : V) (c : V → Bool) : ℝ := if c w = true then 1 else 0
  have covariance (w w' : V) :
      μ.covariance (isRed w) (isRed w') = (μ.pr fun c => c w = true ∧ c w' = true) - p * p := by
    simp only [Law.covariance_eq, isRed, ite_zero_mul_ite_zero, mul_one, ← Law.pr_eq, red]
  have row (w : V) : ∑ w', μ.covariance (isRed w) (isRed w') ≤ (2 ^ R) ^ 2 := by
    obtain ⟨ball, small, near⟩ := exists_ball cubic w (2 * R)
    calc ∑ w', μ.covariance (isRed w) (isRed w') = ∑ w' ∈ ball, μ.covariance (isRed w) (isRed w') :=
          (sum_subset (subset_univ _) fun w' _ far => by
            rw [covariance, independent w w' (mt (near w') far), sub_self]).symm
      _ ≤ ∑ _w' ∈ ball, (1 / 4 : ℝ) := sum_le_sum fun w' _ => by
          have both : (μ.pr fun c => c w = true ∧ c w' = true) ≤ p := red w ▸ μ.pr_mono fun _ => And.left
          linarith [covariance w w', sq_nonneg (p - 1 / 2)]
      _ ≤ (2 ^ R) ^ 2 := by
          have size : (#ball : ℝ) ≤ 3 * (2 ^ R) ^ 2 := by rw [← pow_mul']; exact_mod_cast small
          rw [sum_const, nsmul_eq_mul]
          linarith [sq_nonneg ((2 : ℝ) ^ R)]
  calc (μ.variance fun c => #(reds c)) = μ.variance fun c => ∑ w, isRed w c := by simp [reds, isRed]
    _ ≤ ∑ _w : V, ((2 : ℝ) ^ R) ^ 2 := (μ.variance_sum _ _).trans_le (sum_le_sum fun w _ => row w)
    _ = (2 ^ R) ^ 2 * Fintype.card V := by simp [mul_comm]

/-- On average, the number of red vertices misses `N/2` by the bias and at most one standard deviation. -/
theorem ex_imbalance_le : (μ.ex fun c => |(#(reds c) : ℝ) - Fintype.card V / 2|) ≤
    |p - 1 / 2| * Fintype.card V + 2 ^ R * √(Fintype.card V) := by
  have mean : (μ.ex fun c => #(reds c)) = p * Fintype.card V := by simp [reds, Law.ex_card_filter, red, mul_comm]
  have deviation : (μ.ex fun c => |(#(reds c) : ℝ) - p * Fintype.card V|) ≤ 2 ^ R * √(Fintype.card V) := by
    refine le_of_sq_le_sq ((μ.ex_sq_le _).trans ?_) (by positivity)
    simpa [Law.variance, mean, mul_pow] using variance_reds_le cubic μ red independent
  have triangle (x : ℝ) : |x - Fintype.card V / 2| ≤ |p - 1 / 2| * Fintype.card V + |x - p * Fintype.card V| := by
    rw [show x - Fintype.card V / 2 = (p - 1 / 2) * Fintype.card V + (x - p * Fintype.card V) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, Nat.abs_cast])
  refine (μ.ex_mono fun c => triangle _).trans ?_
  rw [Law.ex_add, Law.ex_const]
  linarith

end Bisection
