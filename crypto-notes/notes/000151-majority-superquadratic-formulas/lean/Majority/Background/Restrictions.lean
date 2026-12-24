import Majority.Background.Cube
import Shared.Complexity.Boolean.Switching
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Concentration.Moments

/-!
# Random restrictions

Fact 7.6: a random point of a random subcube is uniform, and is independent of the set of free variables.
-/

namespace Majority
open Complexity Finset

@[inherit_doc] scoped infixl:80 " ↾ " => restrict
@[inherit_doc] scoped notation "ℛ" => randomRestriction

variable {ι : Type}

@[simp] theorem restrict_gate (c : Bool) (f g : BoolFn ι) (ρ : Restriction ι) : gate c f g ↾ ρ = gate c (f ↾ ρ) (g ↾ ρ) := rfl

variable [Fintype ι] {p : ℝ}

/-- The free variables of a restriction. -/
def free (ρ : Restriction ι) : Finset ι := {i | ρ i = none}

theorem mem_free {ρ : Restriction ι} {i : ι} : i ∈ free ρ ↔ ρ i = none := by simp [free]

/-- **Fact 7.6.** -/
theorem ex_free_fill (φ : Finset ι → (ι → Bool) → ℝ) :
    ((ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex fun x => φ (free ρ) (ρ.fill x)) =
      (randomSubset ι p).ex fun J => (unif (ι → Bool)).ex (φ J) := by
  classical
  rw [randomRestriction_eq_bind, Law.ex_bind]
  refine Law.ex_congr _ fun J => ?_
  conv_rhs => rw [unif_fun, Law.iid, ← Law.pi_resample _ (· ∈ J)]
  simp only [unif_fun, Law.ex_map, Law.ex_bind]
  refine Law.ex_congr _ fun y => Law.ex_congr _ fun x => congrArg₂ φ ?_ (funext fun i => ?_)
  · simp [free]
  · by_cases h : i ∈ J <;> simp [Restriction.fill, h]

variable [DecidableEq ι]

/-- The union bound for keeping `k` elements of `S`. -/
theorem pr_le_card_inter (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) (k : ℕ) :
    ((randomSubset ι p).pr fun J => k ≤ #(S ∩ J)) ≤ (#S).choose k * p ^ k := by
  simpa only [filter_mem_eq_inter] using (randomSubset ι p).pr_le_card_le_choose_mul S (· ∈ ·) (k := k)
    fun T _ card => card ▸ (pr_randomSubset_superset h0 h1 T).le

/-- A pattern in the directions `S` survives with probability p^|S|. -/
theorem ex_subset_free (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset ι) (φ : (ι → Bool) → ℝ) :
    ((ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex fun x => if S ⊆ free ρ then φ (ρ.fill x) else 0) =
      p ^ #S * (unif (ι → Bool)).ex φ := by
  rw [ex_free_fill fun J x => if S ⊆ J then φ x else 0, ← pr_randomSubset_superset h0 h1, Law.pr_eq, ← Law.ex_mul_const]
  exact Law.ex_congr _ fun J => by split_ifs <;> simp

theorem fill_flipAt (ρ : Restriction ι) (i : ι) (x : ι → Bool) :
    ρ.fill (flipAt i x) = if i ∈ free ρ then flipAt i (ρ.fill x) else ρ.fill x := by
  funext j
  by_cases e : j = i
  · subst e; cases h : ρ j <;> simp [Restriction.fill, mem_free, h]
  · split_ifs <;> simp [Restriction.fill, e]

theorem sensitivity_restrict (f : BoolFn ι) (ρ : Restriction ι) (x : ι → Bool) :
    sensitivity (f ↾ ρ) x = #{i ∈ free ρ | f (flipAt i (ρ.fill x)) ≠ f (ρ.fill x)} := by
  refine congrArg card (Finset.ext fun i => ?_)
  by_cases h : i ∈ free ρ <;> simp [Majority.restrict, fill_flipAt, h]

/-- **Fact 7.6.** The total influence shrinks by the factor p. -/
theorem ex_totalInfluence_restrict (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : BoolFn ι) :
    ((ℛ ι p).ex fun ρ => totalInfluence (f ↾ ρ)) = p * totalInfluence f := by
  simp only [totalInfluence, sensitivity_eq_sum, Law.ex_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := ex_subset_free h0 h1 {i} fun x => if f (flipAt i x) ≠ f x then 1 else 0
  rw [card_singleton, pow_one] at h
  refine (Law.ex_congr _ fun ρ => Law.ex_congr _ fun x => ?_).trans h
  by_cases h : i ∈ free ρ <;> simp [Majority.restrict, fill_flipAt, h]

end Majority
