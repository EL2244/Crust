import Mathlib
import Foundations.Math.CardList

/-! Proves cardinality bounds for the predicate `CardLe`: one for finite types with at most 2^a elements, and
one on the number of lists with at most n entries. -/

noncomputable section

namespace Pke.CardLe

variable {α : Type} {U a b : ℕ} {p : α → Prop}

theorem of_le_two_pow [Fintype α] (hU : 2 ≤ U) (h : Fintype.card α ≤ 2 ^ a) : CardLe U α a :=
  ⟨hU, inferInstance, Nat.card_eq_fintype_card.trans_le (h.trans (Nat.pow_le_pow_left hU a))⟩

/-- A bound on the number of lists with at most `n` entries. -/
theorem lists' (h : CardLe U α a) (n : ℕ) : CardLe U {l : List α // l.length ≤ n} ((a + 1) * n) :=
  ((h.subtype fun _ => True).lists n).of_imp fun _ hl => ⟨fun _ _ => trivial, hl⟩

end Pke.CardLe
