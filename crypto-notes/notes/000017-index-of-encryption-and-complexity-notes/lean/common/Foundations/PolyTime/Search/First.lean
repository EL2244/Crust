import Mathlib
import Foundations.PolyTime.Calculus.Types

/-! Computing the value at the first index for which a test succeeds. -/

noncomputable section

namespace Pke.Unif

theorem PDec.exists_ptime_first {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {n : α → ℕ}
    {p : ∀ a, Fin (n a) → Prop} {f : ∀ a, Fin (n a) → β a} {b : ∀ a, β a} (hn : PTime e n)
    (hp : PDec (ext e fun a => Fin (n a)) fun q => p q.1 q.2) (hf : PTime (ext e fun a => Fin (n a)) fun q => f q.1 q.2)
    (hb : PTime e b) : ∃ g : ∀ a, β a, PTime e g ∧ ∀ a j, p a j → (∀ l < j, ¬p a l) → g a = f a j := by
  classical
  refine ⟨fun a => ((List.finRange (n a)).find? fun j => decide (p a j ∧ ∀ l, l < j → ¬p a l)).elim (b a) (f a),
    by ptime, fun a j pass least => ?_⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun j => decide (p a j ∧ ∀ l, l < j → ¬p a l))).2
      ⟨j, List.mem_finRange j, decide_eq_true ⟨pass, least⟩⟩)
  obtain ⟨pass', least'⟩ : p a i ∧ ∀ l, l < i → ¬p a l := by simpa using List.find?_some hi
  obtain rfl : i = j := le_antisymm (not_lt.1 fun h => least' j h pass) (not_lt.1 fun h => least i h pass')
  simp only [hi, Option.elim_some]

end Pke.Unif
