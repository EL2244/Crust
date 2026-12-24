import Mathlib

/-!
# The number of nondecreasing sequences

This count gives both the number of paddings and the factor that the ties in Sample cost.
-/

namespace OneInstance
open Finset

/-- A nondecreasing sequence is determined by the multiset of its terms. -/
theorem card_nondecreasing_le {N M : ℕ} (S : Finset (Fin N → Fin M)) (nondecreasing : ∀ f ∈ S, Monotone f) :
    #S ≤ (M + N - 1).choose N := by
  let terms (f : Fin N → Fin M) : Sym (Fin M) N := ⟨List.ofFn f, by simp⟩
  have injective : Set.InjOn terms S := fun f hf g hg same => List.ofFn_injective <|
    (Multiset.coe_eq_coe.1 (congrArg Subtype.val same)).eq_of_sortedLE (nondecreasing f hf).sortedLE_ofFn
      (nondecreasing g hg).sortedLE_ofFn
  simpa [Sym.card_sym_eq_choose] using card_le_card_of_injOn (t := univ) terms (by simp) injective

end OneInstance
