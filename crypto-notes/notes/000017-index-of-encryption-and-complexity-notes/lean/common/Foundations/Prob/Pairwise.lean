import Mathlib
import Foundations.Prob.XorLemma

/-! Proves a Chebyshev bound on the probability that a sum of pairwise independent samples is nonpositive, for a
variable bounded by 1 with mean at least γ > 0. -/

noncomputable section

namespace Pke

open Finset

section Samples
variable {ι Ξ Ω : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω]

variable [Fintype ι] {X : ι → Ξ → Ω} {γ : ℝ}

/-- Chebyshev's inequality: for a variable bounded by 1 with mean at least `γ > 0`, a sum of pairwise independent
samples is nonpositive with probability at most `1 / (|ι| γ ^ 2)`. -/
theorem PairwiseUniform.pr_sum_nonpos_le [Nonempty ι] (h : PairwiseUniform X) {u : Ω → ℝ} (hu : ∀ a, |u a| ≤ 1)
    (hγ : 0 < γ) (mean : γ ≤ (unif Ω).ex u) :
    ((unif Ξ).pr fun ξ => ∑ i, u (X i ξ) ≤ 0) ≤ 1 / (Fintype.card ι * γ ^ 2) := by
  have card : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set c := (unif Ω).ex u
  calc _ ≤ (unif Ξ).pr fun ξ => (Fintype.card ι * γ) ^ 2 ≤ (∑ i, (u (X i ξ) - c)) ^ 2 := by
        refine Law.pr_mono _ fun ξ hξ => ?_
        rw [← neg_sq (∑ _, _), sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left mean card.le]) 2
    _ ≤ (Fintype.card ι * (unif Ω).ex fun a => (u a - c) ^ 2) / (Fintype.card ι * γ) ^ 2 := by
        rw [← h.ex_sum_sq (by rw [Law.ex_sub, Law.ex_const, sub_self])]
        exact Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)
    _ ≤ (Fintype.card ι * 1) / (Fintype.card ι * γ) ^ 2 := by
        gcongr
        exact Law.ex_sub_ex_sq_le _ hu
    _ = _ := by field_simp

end Samples

end Pke
