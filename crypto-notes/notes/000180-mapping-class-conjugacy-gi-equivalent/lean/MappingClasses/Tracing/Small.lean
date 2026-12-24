import MappingClasses.Compute.Triangulations

/-!
# Short inputs give short outputs

An arc, a curve or a class that has been traced from its coordinates has a short code simply because it is the output of
a fast algorithm on a short input.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {A β γ : Type} [Coded β] [Coded γ] {e : A → Tree} {P : A → β → Prop}

/-- A polynomial-time algorithm takes short inputs to short outputs. -/
theorem smallIf_image {f : β → γ} (h : SmallIf e P) (hf : PolyTime f) :
    SmallIf e fun a (y : γ) => ∃ x, P a x ∧ y = f x := by
  obtain ⟨b, hb, small⟩ := h
  obtain ⟨c, le⟩ := exists_codeLength_le hf
  simp only [codeLength_eq] at le
  exact ⟨_, (hb.add (.const 1)).pow c, fun a _ ⟨x, hx, eq⟩ => eq ▸ le x _ (small a x hx)⟩

theorem pbound_unary : PBound (enc : ℕ → Tree) fun n => n := PTime.pbound (by polytime)

/-- A bound that is polynomial in one number, written out. -/
theorem exists_exponent_of_smallIf {P : ℕ → β → Prop} (h : SmallIf (enc : ℕ → Tree) P) :
    ∃ c, ∀ n x, P n x → codeLength x ≤ (n + 2) ^ c := by
  obtain ⟨b, ⟨c, hc⟩, small⟩ := h
  refine ⟨2 * c, fun n x hx => (codeLength_eq x).trans_le ((small n x hx).trans ((hc n).trans ?_))⟩
  rw [pow_mul, size_enc_nat]
  exact Nat.pow_le_pow_left (by nlinarith) c

end MappingClasses
