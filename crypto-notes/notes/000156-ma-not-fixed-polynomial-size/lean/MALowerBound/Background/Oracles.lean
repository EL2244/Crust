import MALowerBound.Definitions.Oracles
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.Classes.OracleClasses

/-! # Polynomial time with an oracle, for typed data -/

noncomputable section

namespace MALowerBound

open Complexity

variable {O : Lang} {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)]

open Classical in
/-- Given the code `e a`, the value `f a` is computed in polynomial time with the oracle `O`. -/
abbrev PTimeWith (O : Lang) (e : α → Tree) (f : ∀ a, β a) : Prop := OTime e f fun _ (q : List Bool) => decide (q ∈ O)

instance (O : Lang) : Robust (NPWith O) := inferInstanceAs (Robust (withWitness _))

theorem pIn_iff_ptimeWith {p : α → Prop} [∀ a, Decidable (p a)] :
    PIn e p (PWith {O}) ↔ PTimeWith O e fun a => decide (p a) := by
  rw [pIn_PWith]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h.congr fun _ => decide_eq_decide.2 .rfl
  · exact fun h => ⟨O, rfl, OTime.congr h fun _ => decide_eq_decide.2 .rfl⟩

/-- A table is computed entry by entry. -/
theorem PTimeWith.table {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {f : ∀ a, ι a → β a} (hι : Listed e ι)
    (hf : PTimeWith O (ext e ι) fun p => f p.1 p.2) : PTimeWith O e f :=
  OTime.map (f := fun a i => (⟨i, f a i⟩ : Σ _ : ι a, β a)) hι (PTime.var.oTime.pair hf)

/-- A test of a value that is computed with the oracle. -/
theorem PTimeWith.test {f : ∀ a, β a} (hf : PTimeWith O e f) (r : ∀ a, β a → Prop)
    (hr : PDec (ext e β) fun p => r p.1 p.2 := by ptime) : PIn e (fun a => r a (f a)) (PWith {O}) := by
  classical
  exact pIn_iff_ptimeWith.2 (OTime.apply hf (fun a b => decide (r a b)) hr)

/-- The strings `x` that are in `U` when they are padded with the number `|x| ^ k` in unary. -/
def padded (U : Lang) (k : ℕ) : Lang := {x | encode (x, x.length ^ k) ∈ U}

theorem padded_reduces (U : Lang) (k : ℕ) : padded U k ≤ₚ U :=
  ⟨fun x => encode (x, x.length ^ k), by polytime, fun _ => .rfl⟩

end MALowerBound
