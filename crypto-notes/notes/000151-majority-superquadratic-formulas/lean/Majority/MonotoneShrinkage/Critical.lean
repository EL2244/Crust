import Majority.SensitivityMoment
import Majority.MonotoneShrinkage.LowSensitivity
import Majority.Background.Restrictions

/-!
# A restricted function is rarely both small and sensitive

Step 3 of Theorem 7.1. Such a function has three sensitive variables at a constant fraction of the points. The chance
that three of s sensitive variables stay free is at most (p s)^2.51, and the mean of s^2.51 is at most the monotone
size.
-/

namespace Majority.Pieces
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : BoolFn ι} {p : ℝ}

private theorem pr_three_free_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) {q : ℝ} (q0 : 0 ≤ q) (q3 : q ≤ 3) :
    ((randomSubset ι p).pr fun J => 3 ≤ #(J ∩ S)) ≤ (p * #S) ^ q := by
  obtain large | small := le_total 1 (p * #S)
  · exact (Law.pr_le_one _ _).trans (one_le_rpow large q0)
  calc _ ≤ (#S).choose 3 * p ^ 3 := by simpa only [inter_comm S] using pr_le_card_inter h0 h1 S 3
    _ ≤ (p * #S) ^ 3 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    _ ≤ _ := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge' (by positivity) small q0 (by simpa)

theorem pr_small_and_sensitive_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : Monotone f) (k : ℕ) :
    ((ℛ ι p).pr fun ρ => Lmon (f ↾ ρ) ≤ k ∧ ¬Insensitive (f ↾ ρ)) ≤ 2 ^ k * (p ^ (251 / 100 : ℝ) * Lmon f) := by
  let three (s : ℕ) : ℝ := if 3 ≤ s then 1 else 0
  have nonneg (s) : 0 ≤ three s := ite_nonneg zero_le_one le_rfl
  have often (ρ) (h : Lmon (f ↾ ρ) ≤ k ∧ ¬Insensitive (f ↾ ρ)) :
      1 ≤ 2 ^ k * (unif (ι → Bool)).ex fun x => three (sensitivity (f ↾ ρ) x) := by
    obtain ⟨x, hx⟩ := not_forall.1 h.2
    have one : three (sensitivity (f ↾ ρ) x) = 1 := ite_eq_left (by omega)
    exact one.ge.trans (le_ex_sensitivity (monotone_restrict hf ρ) h.1 three nonneg x)
  refine (Law.pr_le_ex _ (fun ρ => mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => nonneg _)) often).trans ?_
  rw [Law.ex_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ = (unif (ι → Bool)).ex fun x =>
        (randomSubset ι p).pr fun J => 3 ≤ #(J ∩ ({i | f (flipAt i x) ≠ f x} : Finset ι)) := by
        simp only [sensitivity_restrict, Law.pr_eq, inter_filter, inter_univ]
        exact (ex_free_fill fun J x => three #{i ∈ J | f (flipAt i x) ≠ f x}).trans (Law.ex_comm _ _ _)
    _ ≤ (unif (ι → Bool)).ex fun x => (p * sensitivity f x) ^ (251 / 100 : ℝ) :=
      Law.ex_mono _ fun x => pr_three_free_le h0 h1 _ (by norm_num) (by norm_num)
    _ = p ^ (251 / 100 : ℝ) * score (2 + 51 / 100) f := by
      simp only [mul_rpow h0 (Nat.cast_nonneg _), Law.ex_const_mul, score, show 2 + 51 / 100 = (251 / 100 : ℝ) by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_le_Lmon Moment.admissible_beyond_half hf) (by positivity)

end Majority.Pieces
