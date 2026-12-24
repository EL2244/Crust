import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding
import Superquadratic.Messages.Bits
/-!
# Sampling

The bound (12.1) is Occam's razor: a short hypothesis that errs rarely on a random sample errs rarely overall, even if it
was chosen with the sample in view.
-/
namespace Superquadratic

/-- The arithmetic behind a union bound over 2^ℓ exponentially unlikely events. -/
theorem two_pow_mul_exp_neg_le {ℓ D : ℕ} {x : ℝ} (pos : 0 < D) (h : ℓ + D ≤ x) : 2 ^ ℓ * Real.exp (-x) ≤ 1 / D := by
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have self : (D : ℝ) ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  rw [le_div_iff₀ (Nat.cast_pos.2 pos)]
  calc 2 ^ ℓ * Real.exp (-x) * D ≤ Real.exp 1 ^ ℓ * Real.exp (-x) * Real.exp D := by gcongr
    _ = Real.exp (ℓ * 1 + -x + D) := by rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- **The bound (12.1).** A hypothesis of ℓ bits is chosen after seeing at least D³ (ℓ + 1) independent samples. On
average, its probability of error exceeds its rate of error on the samples by at most 2/D. -/
theorem sampling_bound {α ι Y : Type*} [Finite α] [Nonempty α] [Fintype ι] [Nonempty ι] {ℓ D : ℕ} (Errs : Y → α → Prop)
    {y : (ι → α) → Y} (short : HasBits y ℓ) (pos : 0 < D) (many : D ^ 3 * (ℓ + 1) ≤ Fintype.card ι) :
    ((unif (ι → α)).ex fun x => (unif α).pr (Errs (y x))) ≤
      ((unif (ι → α)).ex fun x => (unif ι).pr fun t => Errs (y x) (x t)) + 2 / D := by
  classical
  obtain ⟨values, card, mem⟩ := short
  have one : (1 : ℝ) ≤ D := by exact_mod_cast pos
  let Misleads (h : Y) (x : ι → α) : Prop := ((unif ι).pr fun t => Errs h (x t)) ≤ (unif α).pr (Errs h) - 1 / D
  have hoeffding (h : Y) : (unif (ι → α)).pr (Misleads h) ≤ Real.exp (-(2 * Fintype.card ι * (1 / D) ^ 2)) := by
    have := Law.hoeffding_mean_lower (μ := unif α) (ι := ι) (X := fun a => if Errs h a then 1 else 0) (l := 0) (u := 1)
      (ε := 1 / D) (fun a => by split <;> norm_num) (by positivity)
    simpa only [← unif_fun, ← ex_unif, ← Law.pr_eq, sub_zero, one_pow, div_one] using this
  have exponent : (ℓ : ℝ) + D ≤ 2 * Fintype.card ι * (1 / D) ^ 2 :=
    calc (ℓ : ℝ) + D ≤ 2 * D * (ℓ + 1) := by nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
      _ = 2 * ((D : ℝ) ^ 3 * (ℓ + 1)) * (1 / D) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; exact_mod_cast many
  have union : ((unif (ι → α)).pr fun x => ∃ h ∈ values, Misleads h x) ≤ 1 / D :=
    (Law.pr_exists_mem_le_card_mul _ _ fun h _ => hoeffding h).trans <|
      le_trans (by gcongr; exact_mod_cast card) (two_pow_mul_exp_neg_le pos exponent)
  have := (unif (ι → α)).ex_le_add_pr (c := 1 / D) (bad := fun x => ∃ h ∈ values, Misleads h x)
    (φ := fun x => (unif α).pr (Errs (y x)) - (unif ι).pr fun t => Errs (y x) (x t)) (by positivity)
    (fun x => (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.pr_le_one _ _))
    (fun x h => sub_le_comm.1 (le_of_not_ge fun misleads => h ⟨_, mem x, misleads⟩))
  rw [Law.ex_sub] at this
  linarith [show (2 : ℝ) / D = 1 / D + 1 / D by ring]

end Superquadratic
