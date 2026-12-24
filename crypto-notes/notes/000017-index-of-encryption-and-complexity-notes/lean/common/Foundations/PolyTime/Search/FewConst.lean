import Foundations.PolyTime.Search.Few

/-! Proves two closure rules for listed properties (`UFew`): selecting from a finite family by a polynomial-time
computed index, and taking the value, if any, held by a polynomial-time computed option. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

namespace UFew

variable {P Q : ∀ a, β a → Prop} {I : Type}

/-- From a finite family of listed properties, the one selected by a computed index is listed. -/
theorem constCases [Coded I] [Finite I] {R : ∀ a, I → β a → Prop} {i : α → I}
    (h : ∀ i, UFew e fun a => R a i) (hi : PTime e i) : UFew e fun a => R a (i a) :=
  (anyConst (R := fun a j y => i a = j ∧ R a j y) fun j =>
    .cond (P := fun a => R a j) (.eq hi (.const j)) (h j).restrict).congr fun _ _ => by simp

/-- The value that a computed option holds, if any, is listed. -/
theorem ofOption {o : ∀ a, Option (β a)} (ho : PTime e o) : UFew e fun a y => o a = some y :=
  (memList (l := fun a => (o a).elim [] fun y => [y]) (by ptime)).congr fun a _ => by
    cases o a <;> simp [eq_comm]

end UFew

end Pke.Unif
