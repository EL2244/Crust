import AddingPhases.LowerBound.Arcsine
import AddingPhases.LowerBound.Drift
import AddingPhases.LowerBound.RandomBox
import AddingPhases.Statements

/-!
# Section 5: superposition is necessary

A random function with a slight bias on syndromes is a distinguisher (`biased_box_distinguishes`). A reduction decodes with it,
and not with an unbiased function, so it detects the bias. But the probability of any event moves slowly with the bias
(`abs_drift_le`).

As in Appendix B, the values of the box are kept in qubits, the state is differentiated with respect to the bias, and the number
of disturbed qubits is followed through the run. There are two differences. The sums over the tree are replaced by one invariant
and an induction (`Insensitive`). And the terms with `a*` are treated like those with `a`, by following the number of disturbed
qubits backwards from the end of the run.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Real LowerBound

/-- Below the bias `π/4` every function occurs. -/
theorem LowerBound.mem_support_biasedFunction {X : Type} [Fintype X] [DecidableEq X] (Ω : Finset X) {θ : ℝ} (lo : 0 ≤ θ)
    (hi : θ < π / 4) (f : X → F2) : f ∈ (biasedFunction Ω θ).support := by
  have nonneg : 0 ≤ sin (2 * θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have lt : sin (2 * θ) < 1 := sin_pi_div_two ▸ sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  refine Law.mem_support_pi.2 fun x => Law.mem_support_iff_pos.2 ?_
  rw [mass_bernoulliBit] <;> split_ifs <;> linarith

/-- **Lemma 5.2.** -/
theorem bias_is_hard_to_detect : BiasIsHardToDetect := by
  intro X Out Data _ _ Ω c q data A E θ lo hi p u
  let F (f : X → F2) : ℝ := data.ex fun ω => (A ω).prob f (E ω)
  have hp (s : ℝ) : p s = (biasedFunction Ω s).ex F := rfl
  -- An event that does not depend on the box has a constant probability. Any other has one strictly between 0 and 1.
  by_cases constant : ∃ k, ∀ f, F f = k
  · obtain ⟨k, hk⟩ := constant
    rw [hp, hp, funext hk, Law.ex_const, Law.ex_const, sub_self, abs_zero]
    positivity
  push Not at constant
  have inside (s : ℝ) (hs : s ∈ Set.Icc 0 θ) : 0 < p s ∧ p s < 1 := by
    have occurs := mem_support_biasedFunction Ω hs.1 (hs.2.trans_lt hi)
    have nonneg (f : X → F2) : 0 ≤ F f := data.ex_nonneg _ fun _ => prob_nonneg ..
    have le_one (f : X → F2) : F f ≤ 1 := data.ex_le_const fun _ => prob_le_one ..
    rw [← (biasedFunction Ω s).ex_const 0, ← (biasedFunction Ω s).ex_const 1]
    exact ⟨Law.ex_lt_ex _ (fun f _ => nonneg f) ((constant 0).imp fun f h => ⟨occurs f, (nonneg f).lt_of_ne' h⟩),
      Law.ex_lt_ex _ (fun f _ => le_one f) ((constant 1).imp fun f h => ⟨occurs f, (le_one f).lt_of_ne h⟩)⟩
  have speed (s : ℝ) (hs : s ∈ Set.Icc 0 θ) :
      |drift Ω s F / (√(p s) * √(1 - p s)) / 2| ≤ 2 * q + √u + √(2 * u) + √(2 * u + c) := by
    have limit : |drift Ω s F| / (√(p s) * √(1 - p s)) ≤ _ := abs_drift_le Ω s data A E rfl (inside s hs).1 (inside s hs).2
    have : √(c * (q + 1)) ≤ √(2 * u + c) := sqrt_le_sqrt (by linarith [show u = c * q from rfl, show 0 ≤ u by positivity])
    rw [show (q * c : ℝ) = u from mul_comm _ _] at limit
    rw [abs_div, abs_div, abs_two, abs_of_nonneg (a := √(p s) * _) (by positivity)]
    linarith [sqrt_nonneg (2 * u)]
  have moved := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => arcsin √(p s))
    (fun s hs => (hasDerivAt_arcsin_sqrt (hasDerivAt_drift Ω s F) (inside s hs).1 (inside s hs).2).hasDerivWithinAt)
    (fun s hs => speed s (Set.Ico_subset_Icc_self hs)) θ ⟨lo, le_rfl⟩
  rwa [sub_zero, mul_comm _ θ] at moved

/-- The `Γ` of Lemma 5.2, in terms of the quantity in Theorem 5.1. -/
theorem LowerBound.speed_sq_le (c q : ℕ) :
    (2 * q + √(c * q) + √(2 * (c * q)) + √(2 * (c * q) + c)) ^ 2 ≤ 4.61 ^ 2 * ((c + q) * max (q : ℝ) 1) := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  rcases q.eq_zero_or_pos with rfl | pos
  · simp only [Nat.cast_zero, mul_zero, sqrt_zero, zero_add, add_zero, sq_sqrt hc, max_eq_right (zero_le_one' ℝ)]
    linarith
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 pos
  have le : (c : ℝ) ≤ c * q := le_mul_of_one_le_right hc hq
  have root := sq_sqrt (hc.trans le)
  have two : √(2 * (c * q)) ≤ 1.415 * √(c * q) := sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have three : √(2 * (c * q) + c) ≤ 1.735 * √(c * q) := sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  calc _ ≤ (2 * q + 4.15 * √(c * q)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ _ := by rw [max_eq_left hq]; linarith [sq_nonneg (4.15 * q - 2 * √(c * q)), sq_nonneg (q : ℝ)]

/-- **Theorem 5.1.** -/
theorem superposition_is_necessary : SuperpositionIsNecessary := by
  intro n r r' t c q ε htn pos small sparse large Coins coins R reduction
  let Ω := (withSyndrome n r t).support
  let finds (f : Instance n r → F2) : ℝ := success t fun I y => coins.ex fun ω => (R ω I).prob f (· = y)
  -- The reduction decodes with the biased box,
  have biased : 0.4999 ≤ (biasedFunction Ω (1.01 * ε)).ex finds := by
    have nonneg (f : Instance n r → F2) : 0 ≤ finds f := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => prob_nonneg ..
    have fails := (biasedFunction Ω (1.01 * ε)).ex_le_add_pr (φ := fun f => 1 - finds f) (c := 1 / 2) (by norm_num)
      (fun f => sub_le_self _ (nonneg f)) fun f h => by linarith [show 1 / 2 ≤ finds f from reduction.decodes f (not_not.1 h)]
    rw [Law.ex_sub, Law.ex_const] at fails
    linarith [biased_box_distinguishes htn pos small sparse large]
  -- but not with the unbiased one,
  have unbiased : (biasedFunction Ω 0).ex finds ≤ 1 / 8 := biasedFunction_zero Ω ▸ reduction.needs_the_box
  -- so it has detected the bias.
  have slow : |arcsin √((biasedFunction Ω (1.01 * ε)).ex finds) - arcsin √((biasedFunction Ω 0).ex finds)| ≤
      1.01 * ε * (2 * q + √(c * q) + √(2 * (c * q)) + √(2 * (c * q) + c)) :=
    bias_is_hard_to_detect _ _ _ Ω c q ((syndromeDecoding r' (fixedWeight n t)).prod coins) (fun ((I, _), ω) => R ω I)
      (fun ((_, e), _) y => y = e) (1.01 * ε) (by positivity) (by linarith [pi_gt_three])
  have speed := speed_sq_le c q
  generalize 2 * q + √(c * q) + √(2 * (c * q)) + √(2 * (c * q) + c) = Γ at slow speed
  have far : (0.4233 : ℝ) ^ 2 ≤ (1.01 * ε * Γ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [(abs_le.1 slow).2, le_arcsin_sqrt biased, arcsin_sqrt_le unbiased]) 2
  have nonneg : 0 ≤ ε ^ 2 * ((c + q) * max (q : ℝ) 1) := by positivity
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left speed (sq_nonneg ε)]

end AddingPhases
