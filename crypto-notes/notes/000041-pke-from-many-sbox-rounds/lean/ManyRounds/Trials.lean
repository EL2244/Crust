import Foundations.Math.ExpBounds
import Foundations.Prob.Independent
import Foundations.Prob.Part

/-! # Repeated trials, and fixing the coins -/

noncomputable section
namespace ManyRounds.Trials
open Pke Finset Function Classical

variable {Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]

/-- If random coins rarely fail, whatever the outcome, then some fixed coins rarely fail for a random outcome. -/
theorem fix_coins {fail : Ξ → Ω → Prop} {ε : ℝ} (h : ∀ ω, (unif Ξ).pr (fail · ω) ≤ ε) : ∃ ξ, (unif Ω).pr (fail ξ) ≤ ε := by
  obtain ⟨ξ, hξ⟩ := (unif Ξ).exists_le_ex fun ξ => (unif Ω).pr (fail ξ)
  exact ⟨ξ, hξ.trans ((Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ h))⟩

theorem one_sub_pow_le_exp {p : ℝ} (le : p ≤ 1) (n : ℕ) : (1 - p) ^ n ≤ 1 / Real.exp (n * p) :=
  (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) n).trans
    (by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div])

/-- If k successes are expected, then there is none with probability at most 2^(-k). -/
theorem one_sub_pow_le {p : ℝ} (le : p ≤ 1) {n k : ℕ} (expected : k ≤ n * p) : (1 - p) ^ n ≤ 1 / 2 ^ k :=
  (one_sub_pow_le_exp le n).trans
    (one_div_le_one_div_of_le (by positivity) ((two_pow_le_exp k).trans (Real.exp_le_exp.2 expected)))

/-- The first trial that lies in X is uniform in X. -/
theorem pr_first_le {X U : Ω → Prop} {c : ℝ} (nonneg : 0 ≤ c) (share : (unif Ω).pr U ≤ c * (unif Ω).pr X) (n : ℕ) :
    (unif (Fin n → Ω)).pr (fun ω => ∃ k, U (ω k) ∧ ∀ l < k, ¬X (ω l)) ≤ c := by
  induction n with
  | zero => exact (Law.pr_exists_le _ _).trans (by simpa using nonneg)
  | succ n ih =>
    rw [← law_id, law_finCons, Law.pr_bind]
    refine (Law.ex_mono _ (ψ := fun a => (if U a then 1 else 0) + c * if ¬X a then 1 else 0) fun a => ?_).trans ?_
    · rw [pr_law]
      by_cases hU : U a
      · rw [ite_eq_left hU]
        exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (mul_nonneg nonneg (by split <;> norm_num)))
      refine (Law.pr_mono _ (E' := fun ω : Fin n → Ω => ¬X a ∧ ∃ k, U (ω k) ∧ ∀ l < k, ¬X (ω l)) ?_).trans ?_
      · rintro ω ⟨k, mem, first⟩
        induction k using Fin.cases with
        | zero => exact absurd mem hU
        | succ k => exact ⟨first 0 k.succ_pos, k, mem, fun l hl => first l.succ (Fin.succ_lt_succ_iff.2 hl)⟩
      · by_cases hX : X a
        · simp [hU, hX, Law.pr, Law.ex_const]
        · simpa only [hU, hX, not_false_eq_true, true_and, ite_true, ite_false, mul_one, zero_add] using ih
    · rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq, Law.pr_not]
      linarith

end ManyRounds.Trials
