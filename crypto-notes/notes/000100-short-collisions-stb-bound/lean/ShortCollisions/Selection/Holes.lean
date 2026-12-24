import ShortCollisions.Runs.Tails
import Shared.Probability.Concentration.Chernoff

/-!
# Random holes

Each entry `x` of the table is a hole with probability `p x`, independently. The compression lemma compares holes that are placed
evenly with holes that are tilted towards the selector's favourites.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real

variable {X : Type} [Fintype X] {p : X → ℝ} {ρ : ℝ}

/-- The law of the holes. -/
def holes (p : X → ℝ) : Law (X → Bool) := Law.pi fun x => coin (p x)

variable (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
include h0 h1

theorem ex_sum_holes (w : X → ℝ) : ((holes p).ex fun z => ∑ x, ind (z x) * w x) = ∑ x, p x * w x := by
  rw [holes, Law.ex_pi_sum (fun x => coin (p x)) Finset.univ fun x (a : Bool) => ind a * w x]
  simp [ex_coin (h0 _) (h1 _)]

/-- Conditioning on one hole. -/
theorem ex_ind_hole [DecidableEq X] (x : X) (φ : (X → Bool) → ℝ) :
    ((holes p).ex fun z => ind (z x) * φ z) = p x * (holes (Function.update p x 1)).ex φ := by
  have sure : (fun y => coin (Function.update p x 1 y)) = Function.update (fun y => coin (p y)) x (Law.pure true) :=
    funext fun y => by by_cases h : y = x <;> simp [Function.update_apply, h, coin_one]
  rw [holes, holes, sure, Law.pi_update, Law.ex_bind, Law.ex_pi_update _ x, ← Law.ex_const_mul]
  simp [ex_coin (h0 _) (h1 _)]

/-- **Gibbs' inequality.** Tilting the holes costs their relative entropy. In the paper this is the difference between the bits that
mark the holes and the bits that the choice of holes gives back. -/
theorem gibbs (pos : 0 < ρ) (le : ∀ x, ρ ≤ p x) (ψ : (X → Bool) → ℝ) :
    exp ((holes p).ex ψ - ∑ x, p x * log (p x / ρ)) ≤ (holes fun _ : X => ρ).ex fun z => exp (ψ z) := by
  classical
  rw [← ex_sum_holes h0 h1, ← Law.ex_sub]
  refine (Law.jensen_exp _ _).trans ?_
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [holes, holes, Law.mass_pi, Law.mass_pi, sub_eq_neg_add, exp_add, ← Finset.sum_neg_distrib, exp_sum, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Law.mass_nonneg _ _) (exp_pos _).le) fun x _ => ?_) (exp_pos _).le
  rw [mass_coin (h0 x) (h1 x), mass_coin pos.le ((le x).trans (h1 x))]
  have px := pos.trans_le (le x)
  cases z x
  · simp only [Bool.false_eq_true, ite_false, ind_false, zero_mul, neg_zero, exp_zero]; linarith [le x]
  · simp only [ite_true, ind_true, one_mul, exp_neg, exp_log (div_pos px pos)]
    exact le_of_eq (by field_simp)

/-- Chernoff's bound for the number of holes in a set, from either side. -/
theorem pr_count_holes_le (B : X → Prop) (c t : ℝ) :
    ((holes p).pr fun z => t ≤ c * count fun x => z x ∧ B x) ≤ exp ((exp c - 1) * (∑ x, ind (B x) * p x) - t) := by
  have mean (x : X) : ((coin (p x)).ex fun a => ind (a ∧ B x)) = ind (B x) * p x := by simp [ex_coin (h0 x) (h1 x), mul_comm]
  have moment := Law.subPoisson_sum (fun x => coin (p x)) .univ (fun x a => ind (a ∧ B x))
    (fun _ _ _ _ => ⟨ind_nonneg _, ind_le_one _⟩) c
  simp only [mean, mul_comm _ (exp c - 1)] at moment
  simpa only [one_mul] using (holes p).pr_ge_le_of_ex_exp_le (X := fun z => c * count fun x => z x ∧ B x) zero_le_one
    (by simpa only [one_mul, holes, count] using moment) t

end ShortCollisions.Selection
