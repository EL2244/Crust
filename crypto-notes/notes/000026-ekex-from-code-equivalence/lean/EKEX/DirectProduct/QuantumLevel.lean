import EKEX.DirectProduct.Bounds
import EKEX.DirectProduct.Verdicts

/-! # Tests against a batch of eKEX -/

noncomputable section
namespace EKEX
open Finset
variable {P : Protocol} {R : RunModel P} {O : Observers} {U V Γ : ℝ} {K : P.Messages × P.String → Law Bool}

/-- The runs of eKEX: its numbers, and the bound for one run that the assumption gives. -/
structure RunModel.OfEKEX (R : RunModel P) (O : Observers) : Prop extends R.HasNumbers where
  efficient : R.Efficient
  oneRun : R.OneRun O (2 ^ 135) 0.00101 (0.00059 / 2 ^ 154)

namespace RunModel.OfEKEX
variable (N : R.OfEKEX O)
include N

theorem hides (hU : 2 ^ 80 ≤ U) (hV : 2 ^ 135 ≤ V) : R.Hides O (2 ^ 135) 0.00101 (0.00059 / 2 ^ 154) U V :=
  ⟨one_pos, N.efficient, N.oneRun, by norm_num, by norm_num, by linarith, by linarith, hV,
    by linarith [pow_le_pow_left₀ (by positivity) hU 2]⟩

/-- Conditioning on almost balanced coins costs a factor 1 / 0.449. -/
theorem le_of_balanced_mul_le {x b : ℝ} (nonneg : 0 ≤ b) (le : (unif P.String).pr R.Balanced * x ≤ 0.449 * b) : x ≤ b :=
  le_of_mul_le_mul_left (le.trans (mul_le_mul_of_nonneg_right N.balanced nonneg)) (by linarith [N.balanced])

/-- **Quantum guesses**, with all hidden runs of the batch. -/
theorem test_le (A : O.AmplifiesTest K U V) (hU : 2 ^ 80 ≤ U ∧ U ≤ 2 ^ 138) (hV : 2 ^ 135 ≤ V ∧ V ≤ 2 ^ 148) (nonneg : 0 ≤ Γ)
    (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) :
    (P.batch.ex fun B => if P.Accepts B then (K (B.messages, B.bobString)).pr (· = true) else 0) ≤
      Γ / (2 ^ 91) ^ 3 + √Γ / 2 ^ 168 + 0.243 * (U / 2 ^ 154) ^ 2 := by
  have general := (N.hides hU.1 hV.1).test_le (ε := 0.0006) (τ' := 0.0014) (n := 22) (by norm_num)
    (by unfold leak; linarith [hU.2, hV.2]) (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) A nonneg total N.impartial N.exists_balanced 379
  have guessing := mul_le_mul_of_nonneg_left N.guessing nonneg
  rw [Law.ex_congr (R.verdicts.iid _) (ψ := fun v => if P.AcceptsVerdicts v then 0.5014 ^ #{i | v i = .hidden} else 0) fun v =>
    ite_congr rfl (fun accepted => by
      rw [min_eq_left ((card_le_card fun i => by simp +contextual).trans (accepted.2.1.trans_eq N.most))]
      exact congrArg (· ^ _) (by norm_num)) fun _ => rfl] at general
  refine N.le_of_balanced_mul_le (by positivity) (general.trans ?_)
  have leaks : (0.0014 / 0.29 : ℝ) ^ 22 ≤ 0.449 / 2 ^ 168 := by norm_num
  have growth : (1 + 0.0014 : ℝ) ^ 379 ≤ 1.7 := by
    rw [show (1 + 0.0014 : ℝ) = (10014 / 10000 : ℚ) by norm_num, show (1.7 : ℝ) = (17 / 10 : ℚ) by norm_num, ← Rat.cast_pow, Rat.cast_le]
    decide +kernel
  generalize (1 + 0.0014 : ℝ) ^ 379 = g at growth
  clear general
  linear_combination guessing + √Γ * leaks + 0.29 * (0.00059 / 2 ^ 154 * U) ^ 2 / 0.0006 * 379 * growth +
    (U / 2 ^ 154) ^ 2 * (by norm_num : (0.29 * 0.00059 ^ 2 / 0.0006 * 379 * 1.7 : ℝ) ≤ 0.449 * 0.243)

/-- The same with at most 200 hidden runs. This is better for an Eve with many gates and few queries. -/
theorem test_le_of_few_queries (A : O.AmplifiesTest K U V) (hU : 2 ^ 80 ≤ U ∧ U ≤ 2 ^ 140) (hV : 2 ^ 135 ≤ V ∧ V ≤ 2 ^ 153)
    (nonneg : 0 ≤ Γ) (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) :
    (P.batch.ex fun B => if P.Accepts B then (K (B.messages, B.bobString)).pr (· = true) else 0) ≤
      Γ / 2 ^ 190 + √Γ / 2 ^ 120 + 0.04 * (U / 2 ^ 154) ^ 2 := by
  have general := (N.hides hU.1 hV.1).test_le (ε := 0.0045) (τ' := 0.006) (n := 22) (by norm_num)
    (by unfold leak; linarith [hU.2, hV.2]) (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) A nonneg total N.impartial N.exists_balanced 200
  refine N.le_of_balanced_mul_le (by positivity) (general.trans ?_)
  clear general
  have guessing : ((R.verdicts.iid (Fin P.runs)).ex fun v =>
      if P.AcceptsVerdicts v then (1 / 2 + 0.006) ^ min #{i | v i = .hidden} 200 else 0) ≤ 1 / 2 ^ 240 + (1 / 2 + 0.006) ^ 200 := by
    refine le_trans ?_ (add_le_add (N.guessing_roughly (r := 1 / 2 + 0.006) (by norm_num) (by norm_num))
      ((R.verdicts.iid (Fin P.runs)).ex_const _).le)
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun v => ?_
    rw [min_def]
    split_ifs
    exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity), by positivity]
  grw [guessing]
  ring_nf
  linarith [Real.sqrt_nonneg Γ, sq_nonneg U]

end RunModel.OfEKEX
end EKEX
