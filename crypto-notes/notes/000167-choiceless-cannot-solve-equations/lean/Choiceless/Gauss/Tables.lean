import Choiceless.Model.Structures
import Shared.Complexity.PolyTime.Search.Elimination
/-! Two rules that let the tactic `polytime` work with the tables of a structure. -/
namespace Choiceless
open Complexity

variable {τ : Vocabulary} [Finite τ.Symbols] {j : ℕ}

/-- A Turing machine can find a symbol in a finite family, -/
theorem polyTime_symbol {I : Type} [Coded I] [Finite I] (R : I → τ.Relations j) : PolyTime R :=
  (PTime.finiteCases (f := fun _ => R) (i := id) (by polytime) fun _ => .const _).polyTime

/-- and it can look up whether a relation holds of a tuple. -/
@[ptime] theorem pdec_rel [τ.IsRelational] {α : Type} {e : α → Complexity.Tree} {T : α → Tables τ}
    {R : α → τ.Relations j} {x : ∀ a, Fin j → Fin (T a).1} (hT : PTime e T) (hR : PTime e R) (hx : PTime e x) :
    PDec e fun a => (T a).toStructure.rel (R a) (x a) :=
  have table : PTime e fun a => (T a).2 ⟨j, R a⟩ := .app _ (fun a => ⟨j, R a⟩) hT.sigmaSnd (by polytime)
  PDec.eq (.app _ x table hx) (.const true)

end Choiceless
