import Bisection.Wave
import FiveNGates.FullCut
import FiveNGates.HardLanguage
import FiveNGates.Moves
import FiveNGates.PlainCut

/-!
# From a rule on the cubic tree to a bound on circuits

A local rule gives every cubic graph a random cut (`RandomCuts`), and a rule with selected stars and pairs gives it
moved regions (`Moves`). The plain cut needs the first of these, and the full cut needs both.

Nothing here rests on the long computation that analyzes the best rule. Its results are hypotheses.
-/

namespace FiveNGates

theorem decompositions_do_not_predict : DecompositionsDoNotPredict :=
  fun _ pos _ _ _ _ decomposition extractor => decomposition.agreement_le extractor pos

/-! ## The plain cut -/

/-- **Theorem 8.1.** -/
theorem plain_cut : PlainCut := fun _ _ _ _ _ rule narrow fair pos one large reach =>
  plain_cut_of_randomCuts (hasRandomCuts_of_rule rule le_rfl narrow fair) (by positivity) ⟨pos, one⟩ (by linarith) reach

/-- The majority rule has no bias and a cut probability below `0.0936`, and `1 + 1 / (3 · 0.0936) > 4.56`. -/
theorem by_hand : ByHand := by
  obtain ⟨rules, R, narrow⟩ := Bisection.majority_bound
  refine plain_cut _ _ 0.0936 0 _ (rules R).1 (by linarith [narrow R le_rfl]) (rules R).2.le ?_ ?_ ?_ ?_ <;> norm_num

/-- With the rule of Proposition 7.4, `1 + 0.99998 / (3 · 0.08012) > 5.16`. -/
theorem by_computer_of_rule (h : Bisection.GoodRuleExists) : ByComputer := by
  obtain ⟨_, rule, narrow, fair⟩ := h
  refine plain_cut _ _ _ _ _ rule narrow fair ?_ ?_ ?_ ?_ <;> norm_num

/-! ## The full cut -/

/-- The starting length is about the square of the size of the rule's balls. -/
theorem ball_le_sqrt {r m n : ℕ} (exponent : (r + 49) * 2 ≤ m) (large : 2 ^ m ≤ n) : 10 ^ 14 * (3 * 2 ^ r) ≤ √n := by
  have root : (2 : ℝ) ^ (r + 49) ≤ √n := Real.le_sqrt_of_sq_le <| by
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right two_pos exponent).trans large
  rw [pow_add] at root
  linarith [pow_pos (two_pos (α := ℝ)) r]

/-- Theorem 5.2, from Propositions 7.4 and 9.5. -/
theorem small_circuits_decompose_of_rule (h : Bisection.StarsAndPairs) : SmallCircuitsDecompose := by
  obtain ⟨Q⟩ := nonempty_randomPicture h
  obtain ⟨_, -, ⟨rule, narrow, fair⟩, -⟩ := h
  exact fun n large f => full_cut (hasRandomCuts_of_rule rule (by norm_num) narrow fair) Q.hasMovedRegions
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one_le_two)) (ball_le_sqrt (by norm_num) large)

/-- Theorem 1.1, from Theorem 5.2. -/
theorem SmallCircuitsDecompose.extractorsNeedManyGates (h : SmallCircuitsDecompose) : ExtractorsNeedManyGates :=
  fun n large _ _ extractor f small =>
    (h n large f small).agreement_le (by rwa [one_div_mul_eq_div]) ((Nat.two_pow_pos _).trans_le large)

theorem from_the_best_rule : FromTheBestRule := fun best =>
  have ⟨rule, _, good, _⟩ := best
  have decompose := small_circuits_decompose_of_rule best
  have hard := decompose.extractorLanguagesAreHard
  ⟨decompose.extractorsNeedManyGates, decompose, by_computer_of_rule ⟨rule, good⟩, hard, hard.hardLanguageInP⟩

end FiveNGates
