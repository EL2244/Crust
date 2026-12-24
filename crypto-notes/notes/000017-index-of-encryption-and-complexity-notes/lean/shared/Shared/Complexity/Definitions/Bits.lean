import Mathlib

/-!
# The circuit size of a map between types of bit strings

Circuits here have gates with two arguments, and a gate may be any function of these. A circuit is described by the
set of functions of the input that appear on its wires.
-/

noncomputable section

namespace Complexity

/-- The field with two elements. -/
abbrev F2 : Type := ZMod 2

/-- A type with elements interpreted as bit strings: there is a finite set of positions, each holding a bit. The bits
need not determine the element (`Faithful` says that they do), and a circuit reads them at no cost, so the instance is part
of every statement that uses it. -/
class Bits (α : Type) : Type 1 where
  /-- The type of positions. -/
  Idx : Type
  [finite : Finite Idx]
  /-- The bit of an element at a given position. -/
  bit : Idx → α → F2

export Bits (Idx bit)
attribute [instance] Bits.finite

instance : Bits F2 := ⟨Unit, fun _ b => b⟩
instance : Bits Bool := ⟨Unit, fun _ b => if b then 1 else 0⟩
instance {α β : Type} [Bits α] [Bits β] : Bits (α × β) :=
  ⟨Idx α ⊕ Idx β, Sum.elim (fun i x => bit i x.1) (fun i x => bit i x.2)⟩
/-- A function is its table of values, each at a fixed place. -/
instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Bits (α i)] : Bits (∀ i, α i) :=
  ⟨Σ i, Idx (α i), fun p x => bit p.2 (x p.1)⟩
instance : Bits Unit := ⟨Empty, fun i => i.elim⟩
instance {m n α : Type} [Finite m] [Finite n] [Bits α] : Bits (Matrix m n α) := inferInstanceAs (Bits (m → n → α))

/-- The length in bits. -/
def len (α : Type) [Bits α] : ℕ := Nat.card (Idx α)

/-- A circuit's input wires: the input bits together with the two constants. -/
def inputs (α : Type) [Bits α] : Set (α → F2) := Set.range bit ∪ Set.range fun c _ => c

/-- `AddGates A n S`: the set of wires `S` arises from the wires `A` by adding `n` gates of fan-in two. -/
inductive AddGates {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : AddGates A 0 A
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      AddGates A n S → a ∈ S → b ∈ S → AddGates A (n + 1) (insert (fun x => op (a x) (b x)) S)

/-- A Boolean circuit with at most `s` gates computes `f`: each output bit is one of its wires. Its inputs are the bits
of elements of `α`, and on each of them it writes the bits of an element of `β`. -/
def HasCirc {α β : Type} [Bits α] [Bits β] (f : α → β) (s : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, AddGates (inputs α) n S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

end Complexity
