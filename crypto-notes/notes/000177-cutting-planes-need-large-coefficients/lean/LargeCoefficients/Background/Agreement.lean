import Shared.Probability.Basic
import Shared.Probability.Part
/-!
# Partial rows and partial columns

A partial function is represented by a set `I` and any total function `x` that extends it. The functions that extend it are
those that agree with `x` on `I`.
-/
noncomputable section
namespace LargeCoefficients
open Finset
variable {V A : Type} [Fintype V]

theorem pr_eqOn [Fintype A] [Nonempty A] (I : Finset V) (x : V → A) :
    (unif (V → A)).pr (Set.EqOn · x I) = (1 / Fintype.card A) ^ #I := by
  rw [unif_fun]
  exact (Law.pr_pi_forall_mem _ I fun u a => a = x u).trans (by simp only [pr_unif_eq, prod_const])

/-- The sets with at most `w` members. -/
def smallSets (V : Type) [Fintype V] (w : ℕ) : Finset (Finset V) := {I | #I ≤ w}

@[simp] theorem mem_smallSets {w : ℕ} {I : Finset V} : I ∈ smallSets V w ↔ #I ≤ w := by simp [smallSets]

/-- There are at most `(cN + 1) ^ w` ways to choose at most `w` of `N` things and to give each one of `c` marks. -/
theorem sum_smallSets_le (c w : ℕ) : ∑ I ∈ smallSets V w, c ^ #I ≤ (c * Fintype.card V + 1) ^ w := by
  rw [← sum_fiberwise_of_maps_to' (t := range (w + 1)) (g := card) (by simp), add_pow]
  refine sum_le_sum fun i hi => ?_
  have few : #{I ∈ smallSets V w | #I = i} ≤ Fintype.card V ^ i := calc
    _ ≤ #(powersetCard i (univ : Finset V)) := card_le_card fun I hI => by simp [(mem_filter.1 hI).2]
    _ ≤ _ := by rw [card_powersetCard]; exact Nat.choose_le_pow _ _
  calc _ ≤ Fintype.card V ^ i * c ^ i := by rw [sum_const, smul_eq_mul]; gcongr
    _ = (c * Fintype.card V) ^ i * 1 ^ (w - i) * 1 := by rw [mul_pow, one_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hi)))

end LargeCoefficients
