import Mathlib

/-!
# A flow from smaller sets to larger ones

Neither the amount that passes through a set nor the total absorbed can exceed the total that enters.
-/

namespace RealLDC

open Finset

variable {q : ℕ} {φ : Finset (Fin q) → Finset (Fin q) → ℝ} {enters through absorbed : Finset (Fin q) → ℝ}

/-- An amount `φ I K` runs from `I` up to `K`. Compare (7.6) and (7.7). -/
structure IsFlow (φ : Finset (Fin q) → Finset (Fin q) → ℝ) (enters through absorbed : Finset (Fin q) → ℝ) : Prop where
  nonneg : ∀ I K, 0 ≤ φ I K
  enters_nonneg : ∀ I, 0 ≤ enters I
  absorbed_nonneg : ∀ I, 0 ≤ absorbed I
  inflow : ∀ K, through K ≤ enters K + ∑ I with I ⊂ K, φ I K
  outflow : ∀ I, through I = absorbed I + ∑ K with I ⊂ K, φ I K

namespace IsFlow

/-- What passes through the sets of `s` either enters from outside, or is passed on by the sets `t` below them. -/
theorem sum_le (h : IsFlow φ enters through absorbed) {s t : Finset (Finset (Fin q))} (below : ∀ K ∈ s, ∀ I ⊂ K, I ∈ t) :
    ∑ K ∈ s, through K ≤ ∑ K, enters K + ∑ I ∈ t, (through I - absorbed I) := by
  refine (sum_le_sum fun K _ => h.inflow K).trans (sum_add_distrib.trans_le (add_le_add
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun K _ _ => h.enters_nonneg K) ?_))
  rw [sum_comm' (t' := t) (s' := fun I => {K ∈ s | I ⊂ K}) fun K I => by simpa using fun hK hI => below K hK I hI]
  refine sum_le_sum fun I _ => ?_
  rw [h.outflow, add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ s)) fun K _ _ => h.nonneg I K

theorem sum_absorbed_le (h : IsFlow φ enters through absorbed) : ∑ I, absorbed I ≤ ∑ I, enters I := by
  have := h.sum_le (s := univ) fun _ _ I _ => mem_univ I
  rw [sum_sub_distrib] at this
  linarith

theorem through_le (h : IsFlow φ enters through absorbed) (K) : through K ≤ ∑ I, enters I := by
  have := h.sum_le (s := K.powerset) (t := K.powerset.erase K) fun L hL I hI => by
    simpa [and_comm] using Finset.ssubset_iff_subset_ne.1 (Finset.ssubset_of_ssubset_of_subset hI (mem_powerset.1 hL))
  rw [← add_sum_erase _ _ (mem_powerset_self K), sum_sub_distrib] at this
  linarith [sum_nonneg fun I (_ : I ∈ K.powerset.erase K) => h.absorbed_nonneg I]

end IsFlow

end RealLDC
