import Foundations.Math.ExpBounds
import Foundations.Prob.Rare

/-! Lower tail for how many among independent events of small probability occur. -/

noncomputable section

namespace Pke

open Finset

/-- Chernoff bound: given at least `2 Q (T + t)` independent events, each of probability at least `1 / Q`,
it is rare that no more than `t` of them occur. -/
theorem rare_card_le {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] {E : Ω → Prop} [DecidablePred E] {Q T t : ℕ}
    (hQ : 0 < Q) (hE : 1 / (Q : ℝ) ≤ (unif Ω).pr E) (hι : 2 * Q * (T + t) ≤ Fintype.card ι) :
    Rare T fun ω : ι → Ω => #{i | E (ω i)} ≤ t := by
  let φ (ω : Ω) : ℝ := if E ω then 1 / 2 else 1
  have nonneg (ω) : 0 ≤ φ ω := by simp only [φ]; split_ifs <;> positivity
  have factor : (unif Ω).ex φ ≤ Real.exp (-(1 / (2 * Q))) := by
    have affine : φ = fun ω => 1 - 1 / 2 * if E ω then 1 else 0 := by
      funext ω
      simp only [φ]
      split_ifs <;> norm_num
    have half : (1 : ℝ) / (2 * Q) = 1 / 2 * (1 / Q) := by field_simp
    rw [affine, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    linarith [Real.add_one_le_exp (-(1 / (2 * Q)))]
  have moment : ((unif (ι → Ω)).ex fun ω => ∏ i, φ (ω i)) ≤ 1 / 2 ^ (T + t) :=
    calc ((unif (ι → Ω)).ex fun ω => ∏ i, φ (ω i)) = (unif Ω).ex φ ^ Fintype.card ι := by
          rw [ex_unif_prod (Ω := fun _ : ι => Ω) fun _ => φ, prod_const, card_univ]
      _ ≤ Real.exp (-(1 / (2 * Q))) ^ Fintype.card ι := pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) factor _
      _ ≤ Real.exp (-(T + t : ℕ)) := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff, mul_one_div,
            le_div_iff₀ (by positivity), mul_comm]
          exact_mod_cast hι
      _ ≤ 1 / 2 ^ (T + t) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (two_pow_le_exp _)
  calc _ ≤ (unif (ι → Ω)).pr fun ω => (1 / 2) ^ t ≤ ∏ i, φ (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω
    _ ≤ 1 / 2 ^ (T + t) / (1 / 2) ^ t :=
        (Law.pr_ge_le _ (fun ω => prod_nonneg fun i _ => nonneg (ω i)) (by positivity)).trans (by gcongr)
    _ = 1 / 2 ^ T := by
        rw [pow_add, one_div_pow]
        field_simp

end Pke
