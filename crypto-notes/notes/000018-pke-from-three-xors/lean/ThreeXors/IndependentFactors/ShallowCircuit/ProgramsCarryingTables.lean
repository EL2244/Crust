import Mathlib
import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! # Tables selected by hidden bits

Definitions 16.17 and 16.19. The reductions need a circuit that outputs whichever of four known tables two hidden bits
select, and whose description hides the other three. Each of its gates multiplies a whole table by a bit, so the number
of gates does not grow with the number of points.

The things to be selected are the *items* `Car`, each with a window and a pair of hidden bits. A gate system is a
`Wiring`, and a program for it is a `Wiring.Coef`. `Carries` is the paper's "implements". -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {X V Car : Type}

/-- A gate system (a form of Definition 16.17): gates with ranks. A gate either belongs to an item and computes a table
blind to the window of that item, or belongs to none and computes a bit. -/
structure Wiring (Car : Type) : Type 1 where
  Gate : Type
  [fin : Fintype Gate]
  [dec : DecidableEq Gate]
  /-- A gate reads only gates of smaller rank. -/
  rank : Gate → ℕ
  /-- The item to which a gate belongs, if any. -/
  item : Gate → Option Car

attribute [instance] Wiring.fin Wiring.dec

namespace Wiring
variable (w : Wiring Car)

/-- A wire is an input wire, whose value is a product of two hidden bits, or a gate. -/
abbrev Wire (V : Type) : Type := V × V ⊕ w.Gate

/-- An affine form in the wires, with tables as coefficients. The constant term is at `none`. -/
abbrev Form (X V : Type) : Type := Option (w.Wire V) → Table X

/-- A program: a left and a right form for each gate, and an output form for each item. -/
abbrev Coef (X V : Type) : Type := (w.Gate → Fin 2 → w.Form X V) × (Car → w.Form X V)

variable {w} [Fintype X] [Fintype V]

/-- The value of a form at given values of the wires. -/
def Form.eval (f : w.Form X V) (val : w.Wire V → Table X) : Table X := f none + ∑ u, f (some u) * val u

/-- The form is admissible for the item `i` below the rank `r`: its coefficients are blind to the window of `i`, and it
reads only gates of `i` of smaller rank. For `i = none` the coefficients are constants, and the form may also read the
input wires. -/
structure Form.On (win : Car → Finset X) (f : w.Form X V) (i : Option Car) (r : ℕ∞) : Prop where
  /-- The coefficients are blind to the window. -/
  mem : ∀ u, f u ∈ Bl (i.elim Finset.univ win)
  /-- Only a form without an item reads input wires. -/
  input : ∀ p, f (some (.inl p)) ≠ 0 → i = none
  /-- The form reads only earlier gates of its item. -/
  gate : ∀ γ, f (some (.inr γ)) ≠ 0 → w.item γ = i ∧ (w.rank γ : ℕ∞) < r

/-- The program `κ` is well formed, and at the hidden bits `c` its wires have the values `val` and its items the outputs
`out`. The value of a gate is that of its left form, a table, times that of its right form, a bit. -/
structure Runs (win : Car → Finset X) (κ : w.Coef X V) (c : V → F2) (val : w.Wire V → Table X)
    (out : Car → Table X) : Prop where
  /-- The left form of a gate belongs to the item of the gate. -/
  left : ∀ γ, (κ.1 γ 0).On win (w.item γ) (w.rank γ)
  /-- The right form of a gate belongs to no item, so its value is a bit. -/
  right : ∀ γ, (κ.1 γ 1).On win none (w.rank γ)
  /-- The output form of an item may read all gates of the item. -/
  last : ∀ i, (κ.2 i).On win (some i) ⊤
  input : ∀ p, val (.inl p) = fun _ => c p.1 * c p.2
  gate : ∀ γ, val (.inr γ) = (κ.1 γ 0).eval val * (κ.1 γ 1).eval val
  out : ∀ i, out i = (κ.2 i).eval val

end Wiring

variable [Fintype X] [Fintype V] [Fintype Car]

/-- Four tables for each item: `live i` at the active value of its two hidden bits, and those of `idle` at the other
three. -/
def plantPair (pair : Car → V × V) (c : V → F2) (live : Car → Table X) (idle : Car → F2 × F2 → Table X) :
    Car → F2 × F2 → Table X := fun i b => if b = (c (pair i).1, c (pair i).2) then live i else idle i b

/-- The gate system `w` implements the windows `win` and the pairs `pair` for the labels `φ` (a form of Definition
16.19). A small circuit maps an instance of the hint problem to a well-formed program and four selection tables for each
item. Even next to the values of the wires, these look like a program whose outputs are the active tables, with the
inactive tables uniform in their spaces. -/
def Carries {R P : Type} [Bits R] [Bits P] [Finite P] [Nonempty P] (φ : R × (V → F2) → V → P)
    (win : Car → Finset X) (pair : Car → V × V) (w : Wiring Car) (size s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
    (make : Ω → R × (V → F2 → P) → w.Coef X V × (Car → F2 × F2 → Table X)), (∀ ω, HasCirc (make ω) size) ∧
    ∀ ρ c, ∃ (val : Ω × (V → F2 → P) → w.Wire V → Table X) (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ)
      (κ : Ξ → w.Coef X V) (val' : Ξ → w.Wire V → Table X) (live : Ξ → Car → Table X),
      (∀ p, ∃ out, Wiring.Runs win (make p.1 (ρ, plant₂ (φ (ρ, c)) c p.2)).1 c (val p) out) ∧
      (∀ ξ, Wiring.Runs win (κ ξ) c (val' ξ) (live ξ)) ∧
      (law fun p : Ω × (V → F2 → P) => (val p, make p.1 (ρ, plant₂ (φ (ρ, c)) c p.2))) ≈[s, ε]
        law fun p : Ξ × (∀ i, F2 × F2 → Bl (win i)) =>
          (val' p.1, κ p.1, plantPair pair c (live p.1) fun i b => p.2 i b)

end Pke.Keys
