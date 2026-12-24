import Shared.Probability.Part
import Shared.LinearAlgebra.Estimates

/-! # Independent tries at a set -/

noncomputable section
namespace ShortCollisions.Attack
open Real Fintype

variable {V : Type} [Fintype V] [Nonempty V] {k D : ℕ}

/-- For independent tries the union bound is tight, up to a factor of two. -/
theorem le_pr_some_mem (le : k ≤ D) (covered : Finset V) :
    min 1 (k * (covered.card / card V : ℝ)) / 2 ≤ (unif (Fin D → V)).pr fun x => ∃ i, x (Fin.castLE le i) ∈ covered := by
  have none := pr_unif_forall (ι := Fin k) fun v : V => ¬v ∈ covered
  simp only [← not_exists, Law.pr_not, card_fin] at none
  rw [pr_unif_comp (law_restrict (Fin.castLE_injective le)) fun x => ∃ i, x i ∈ covered, ← pr_unif_mem]
  have p0 := (unif V).pr_nonneg (· ∈ covered)
  have p1 := (unif V).pr_le_one (· ∈ covered)
  generalize (unif V).pr (· ∈ covered) = p at *
  have : (1 - p) ^ k ≤ 1 - min 1 (k * p) / 2 :=
    calc _ ≤ exp (-(k * p)) := one_sub_pow_le_exp_neg_mul p1 k
      _ ≤ exp (-min 1 (k * p)) := exp_le_exp.2 (neg_le_neg (min_le_right _ _))
      _ ≤ _ := exp_neg_le_one_sub_half (le_min zero_le_one (by positivity)) (min_le_left _ _)
  linarith

end ShortCollisions.Attack
