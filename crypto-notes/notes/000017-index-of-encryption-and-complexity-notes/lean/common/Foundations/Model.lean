import Foundations.Math.F2

/-! The working model: types interpreted as bit strings, and Boolean circuits and layered circuits described as
sets of wires. -/

noncomputable section

namespace Pke

/-- A type with elements interpreted as bit strings: there is a finite set of positions, each holding a bit. -/
class Bits (α : Type) : Type 1 where
  /-- The type of positions. -/
  Idx : Type
  [finite : Finite Idx]
  /-- The bit of an element at a given position. -/
  bit : Idx → α → F2

export Bits (Idx bit)
attribute [instance] Bits.finite

instance : Bits F2 := ⟨Unit, fun _ b => b⟩
instance {α β : Type} [Bits α] [Bits β] : Bits (α × β) :=
  ⟨Idx α ⊕ Idx β, Sum.elim (fun i x => bit i x.1) (fun i x => bit i x.2)⟩
instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Bits (α i)] : Bits (∀ i, α i) :=
  ⟨Σ i, Idx (α i), fun p x => bit p.2 (x p.1)⟩

/-- The length in bits. -/
noncomputable def len (α : Type) [Bits α] : ℕ := Nat.card (Idx α)

/-- A circuit's input wires: the input bits together with the two constants. -/
def inputs (α : Type) [Bits α] : Set (α → F2) := Set.range bit ∪ Set.range fun c _ => c

/-- `Circuit A n S`: the set of wires `S` arises from the wires `A` by adding `n` gates of fan-in two. -/
inductive Circuit {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : Circuit A 0 A
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      Circuit A n S → a ∈ S → b ∈ S → Circuit A (n + 1) (insert (fun x => op (a x) (b x)) S)

/-- A Boolean circuit with at most `s` gates computes `f`: each output bit is one of its wires. -/
def HasCirc {α β : Type} [Bits α] [Bits β] (f : α → β) (s : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, Circuit (inputs α) n S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

/-- `Layers G n A r S`: the wires `S` arise from the wires `A` by `r` layers of `n` gates each.
Here `G T g` means that `g` is a gate over the wires `T`. -/
inductive Layers {X : Type} (G : Set (X → F2) → (X → F2) → Prop) (n : ℕ) (A : Set (X → F2)) :
    ℕ → Set (X → F2) → Prop
  | start : Layers G n A 0 A
  | layer {r : ℕ} {S : Set (X → F2)} (g : Fin n → X → F2) :
      Layers G n A r S → (∀ i, G S (g i)) → Layers G n A (r + 1) (S ∪ Set.range g)

/-- The bit telling whether `θ` or more of the literals `y i + neg i` equal 1. -/
def threshold {ι : Type} [Fintype ι] (neg : ι → F2) (θ : ℕ) (y : ι → F2) : F2 :=
  if θ ≤ (Finset.univ.filter fun i => y i + neg i = 1).card then 1 else 0

/-- A threshold gate of fan-in `m`: it tells whether `θ` or more of `m` literals (wires, possibly negated)
equal 1. -/
def ThresholdGate {X : Type} (m : ℕ) (S : Set (X → F2)) (g : X → F2) : Prop :=
  ∃ (w : Fin m → X → F2) (neg : Fin m → F2) (θ : ℕ), (∀ i, w i ∈ S) ∧ ∀ x, g x = threshold neg θ fun i => w i x

/-- `f` is computed by a depth-`d` threshold circuit whose layers each consist of `s` gates of fan-in `s`. -/
def HasThr {α β : Type} [Bits α] [Bits β] (f : α → β) (d s : ℕ) : Prop :=
  ∃ S, Layers (ThresholdGate s) s (inputs α) d S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

end Pke
