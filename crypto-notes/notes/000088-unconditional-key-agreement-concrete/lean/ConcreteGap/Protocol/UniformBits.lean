import ConcreteGap.Extraction.Field
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # Prescribing bits of a uniform string -/

namespace ConcreteGap
open Complexity Finset

variable {n : ℕ}

/-- Given bits of a uniform string have given values with the obvious probability. -/
theorem pr_pad_eq {S : Finset ℕ} (inside : ∀ i ∈ S, i < n) (w : ℕ → F2) :
    (unif (Fin n → F2)).pr (fun r => ∀ i ∈ S, pad r i = w i) = 1 / 2 ^ #S := by
  have restricted := pr_eq_of_unif (law_restrict (Ω := F2) (e := fun i : S => (⟨i, inside i i.2⟩ : Fin n))
    fun i k h => Subtype.ext (Fin.mk.inj h)) fun i => w i
  refine .trans (Law.pr_congr _ fun r => ?_) (restricted.trans (by simp))
  rw [funext_iff, Subtype.forall]
  exact forall₂_congr fun i hi => by rw [pad_of_lt r (inside i hi)]

/-- An event that determines some bits is no more likely. -/
theorem pr_le_of_determines {S : Finset ℕ} (inside : ∀ i ∈ S, i < n) {E : (ℕ → F2) → Prop}
    (determines : ∀ v w, E v → E w → ∀ i ∈ S, v i = w i) : (unif (Fin n → F2)).pr (fun r => E (pad r)) ≤ 1 / 2 ^ #S := by
  by_cases possible : ∃ w, E w
  · obtain ⟨w, hw⟩ := possible
    exact (Law.pr_mono _ fun r hr => determines _ w hr hw).trans (pr_pad_eq inside w).le
  · rw [Law.pr_eq_zero _ fun r hr => possible ⟨_, hr⟩]; positivity

/-- The rest of a uniform string is independent of its beginning. -/
theorem pr_prefix_and {k m : ℕ} (length : n = k + m) (w : ℕ → F2) (E : (ℕ → F2) → Prop) :
    (unif (Fin n → F2)).pr (fun r => (∀ i < k, pad r i = w i) ∧ E (skip k (pad r))) =
      1 / 2 ^ k * (unif (Fin m → F2)).pr fun r => E (pad r) := by
  subst length
  have front := pr_pad_eq (n := k) (S := range k) (fun _ => mem_range.1) w
  rw [card_range] at front
  rw [← front, ← Law.pr_prod_and, unif_prod_unif, ← pr_unif_equiv (Fin.appendEquiv k m).symm]
  refine Law.pr_congr _ fun r => and_congr (forall_congr' fun i => ?_) (iff_of_eq (congrArg E (funext fun i => ?_)))
  · rw [mem_range]
    exact forall_congr' fun hi => by rw [pad_of_lt _ hi, pad_of_lt r (by omega)]; rfl
  · rcases lt_or_ge i m with hi | hi
    · rw [skip, pad_of_lt _ hi, pad_of_lt r (by omega)]; rfl
    · rw [skip, pad_of_le _ hi, pad_of_le r (by omega)]

end ConcreteGap
