import Shared.Probability.Bernoulli
import Shared.Probability.Concentration.Moments

/-!
# Rare events seldom happen many times
-/

noncomputable section
namespace BeyondAlekhnovich
open Finset

variable {ι α : Type} [Finite ι] {μ : Law α} {E : α → Prop} [DecidablePred E] {p : ℝ}

/-- The union bound over the sets of `m` samples. -/
theorem pr_many_le_choose (h : μ.pr E ≤ p) (s : Finset ι) (m : ℕ) :
    ((μ.iid ι).pr fun x => m ≤ #{i ∈ s | E (x i)}) ≤ (#s).choose m * p ^ m := by
  refine Law.pr_le_card_le_choose_mul _ s (fun i (x : ι → α) => E (x i)) fun T _ card => ?_
  rw [Law.iid, Law.pr_pi_forall_mem _ T fun _ => E, prod_const, card]
  exact pow_le_pow_left₀ (μ.pr_nonneg E) h m

/-- If at most half a success is expected, then `m` successes have probability at most `2 ^ (-m)`. -/
theorem pr_many_le (h : μ.pr E ≤ p) (s : Finset ι) (rare : #s * p ≤ 1 / 2) (m : ℕ) :
    ((μ.iid ι).pr fun x => m ≤ #{i ∈ s | E (x i)}) ≤ 1 / 2 ^ m := by
  have hp : 0 ≤ p := (μ.pr_nonneg E).trans h
  calc _ ≤ (#s).choose m * p ^ m := pr_many_le_choose h s m
    _ ≤ (#s : ℝ) ^ m * p ^ m := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ m) (by positivity)
    _ = (#s * p) ^ m := (mul_pow ..).symm
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) rare m
    _ = 1 / 2 ^ m := by rw [div_pow, one_pow]

theorem pr_error_le (h : 0 ≤ p) : (bernoulliBit p).pr (· ≠ 0) ≤ p := by
  rcases le_total p 1 with le | ge
  · rw [Law.pr_eq, ex_bernoulliBit h le]
    simp
  · exact (Law.pr_le_one ..).trans ge

end BeyondAlekhnovich
