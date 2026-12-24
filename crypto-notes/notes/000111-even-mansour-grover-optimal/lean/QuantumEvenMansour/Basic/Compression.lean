import QuantumEvenMansour.Basic.Points

/-! # The compressed permutation oracle

A vector of the database register is a real function of the database. Sets of entries that are not disjoint never occur,
and compression leaves them alone. -/

noncomputable section
namespace QuantumEvenMansour
open Finset Matrix
open Fintype (card)
variable {ρ X ι : Type} [Fintype X] [DecidableEq X]

/-- Removes the entry at `x`, if there is one. The tables with the same image form a *block*. -/
def forget (x : Bool × X) (I : Table X) : Table X := {e ∈ I | side x.1 e ≠ x.2}

/-- On the block of `J` at `x`, this is the vector |J⟩ − |+⟩, where |+⟩ is the uniform superposition of the extensions. -/
def mirror (x : Bool × X) (I : Table X) : ℝ :=
  if IsMatching I then if Recorded I x then -1 / √(card X - #(forget x I)) else 1 else 0

/-- The reflection that exchanges |J⟩ and |+⟩ on each block at `x`. -/
def compressTable (x : Bool × X) (g : Table X → ℝ) (I : Table X) : ℝ :=
  g I - mirror x I * ∑ I' with forget x I' = forget x I, mirror x I' * g I'

/-- `φ` of the value that the table holds at `x`. -/
def read (x : Bool × X) (φ : X → ℝ) (I : Table X) : ℝ := if h : Recorded I x then φ h.choose else 0

variable [DecidableEq ρ]

/-- The compression operator pC_x. -/
def compress (x : Point ρ X) (g : Database ρ X → ℝ) (I : Database ρ X) : ℝ :=
  compressTable x.2 (fun J => g (Function.update I x.1 J)) (I x.1)

/-- Compression controlled by the attacker's registers: the basis state `i` compresses at `x i`, if that is a point. -/
def compressAt (x : ι → Option (Point ρ X)) (h : Database ρ X → ι → ℝ) : Database ρ X → ι → ℝ :=
  fun I i => (x i).elim (h I i) fun x => compress x (h · i) I

/-- The states of a compressed oracle experiment with at most `t` compressions. Between two compressions the database
may be read freely, but not changed. -/
inductive Reachable [Fintype ρ] : (t : ℕ) → {ι : Type} → [Fintype ι] → (Database ρ X → ι → ℝ) → Prop
  | start (t : ℕ) {ι : Type} [Fintype ι] (v : ι → ℝ) :
    sqLen v ≤ 1 → Reachable t fun I => if I = fun _ => ∅ then v else 0
  | map {t : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {h : Database ρ X → ι → ℝ} (M : Database ρ X → Matrix κ ι ℝ) :
    (∀ I, IsContraction (M I)) → Reachable t h → Reachable t fun I => M I *ᵥ h I
  | compress {t : ℕ} {ι : Type} [Fintype ι] {h : Database ρ X → ι → ℝ} (x : ι → Option (Point ρ X)) :
    Reachable t h → Reachable (t + 1) (compressAt x h)

end QuantumEvenMansour
