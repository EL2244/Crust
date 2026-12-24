import Foundations.Math.AtMost
import Foundations.Math.CardPow

/-! Further facts on finite types of cardinality at most a power of a fixed number. -/

noncomputable section

namespace Pke

variable {α β : Type} {U a n : ℕ}

theorem AtMost.cardLe {s : Set α} (h : AtMost s (U ^ a)) (hU : 2 ≤ U) : CardLe U s a := ⟨hU, h.finite, h.card_le⟩

namespace CardLe

theorem fin (hU : 2 ≤ U) (h : n ≤ U ^ a) : CardLe U (Fin n) a := ⟨hU, inferInstance, (Nat.card_fin n).trans_le h⟩

theorem of_imp {p q : α → Prop} (h : CardLe U {x // q x} a) (hp : ∀ x, p x → q x) : CardLe U {x // p x} a :=
  h.of_injective (Subtype.map_injective hp Function.injective_id)

/-- There is a map whose restriction to the elements satisfying a property is injective. -/
theorem exists_injOn {p : α → Prop} (h : CardLe U {x // p x} a) (hβ : U ^ a ≤ Nat.card β) :
    ∃ f : α → β, Set.InjOn f {x | p x} := by
  obtain ⟨e⟩ := h.nonempty_embedding hβ
  obtain ⟨b⟩ := (Nat.card_pos_iff.1 ((Nat.pow_pos (by have := h.two_le; omega)).trans_le hβ)).1
  refine ⟨Function.extend Subtype.val e fun _ => b, fun x hx y hy e' => ?_⟩
  exact congrArg Subtype.val <| e.injective <| (Subtype.val_injective.extend_apply e _ ⟨x, hx⟩).symm.trans <|
    e'.trans (Subtype.val_injective.extend_apply e _ ⟨y, hy⟩)

end CardLe

end Pke
