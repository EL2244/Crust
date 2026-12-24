import Foundations.Bits.Degree
import Foundations.Bits.Field
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Math.MvPolyFun
import Foundations.Notions.Kdm
import Foundations.Prob.Hiding
import Foundations.Prob.Plant
import Foundations.Extra

/-! # Planted matrices and descriptions of circuits

The two ingredients of the hint problem (Definition 12.42). `Coord.plant` puts given labels at the entries of a matrix
that the hidden bits select, as in Definition 12.41, and `Coord.Finds` says that a circuit computes some function of the
hidden bits from such a matrix. `chainVal` evaluates the description of a circuit (Definition 12.10), in which every
wire is the end of a chain of gates that reads all earlier wires. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

/-! ## Planted matrices -/

/-- A label of `lam` bits. -/
abbrev Key (lam : ℕ) : Type := V lam

/-- A finite set `X` of indices for hidden bits. An index that satisfies `one` is one-sided, which means that it has a
label only for the value 1. In the hint problem no index is one-sided (`Coord.two`). -/
structure Coord : Type 1 where
  X : Type
  [fin : Fintype X]
  one : X → Prop

attribute [instance] Coord.fin

namespace Coord
variable (c : Coord)

/-- A matrix with one label for each index and each value of its bit. The main theorem does not need this
abbreviation. -/
abbrev Mat (lam : ℕ) : Type := c.X → F2 → Key lam

/-- The matrix Z with the labels G written over the entries that the hidden bits x select. Nothing is written at a
one-sided index whose bit is 0. -/
noncomputable def plant {P : Type} (G : c.X → P) (x : c.X → F2) (Z : c.X → F2 → P) : c.X → F2 → P :=
  fun a b => if b = x a ∧ ¬(c.one a ∧ x a = 0) then G a else Z a b

/-- A probabilistic circuit of size S computes the function τ of the hidden bits x, with error probability at most η for
every x and every parameter d. It is given d and a uniform matrix in which the labels `g d x` are planted. -/
def Finds {D P O : Type} [Bits D] [Bits P] [Finite P] [Nonempty P] [Bits O] (g : D → (c.X → F2) → c.X → P)
    (τ : (c.X → F2) → O) (S : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Ω → D × (c.X → F2 → P) → O), (∀ ω, HasCirc (A ω) S) ∧
    ∀ d x, ((unif (Ω × (c.X → F2 → P))).pr fun p => A p.1 (d, c.plant (g d x) x p.2) ≠ τ x) ≤ η

end Coord

/-! ## Descriptions of circuits -/

/-- The value of wire i in the circuit of Definition 12.10, with values of any type. The first n wires are the inputs x.
Any other wire i begins with `start` and, for each j < i in turn, applies `gate i j` to its current value and wire j. -/
def chain {V : Type} {n : ℕ} (start : V) (gate : ℕ → ℕ → V → V → V) (x : Fin n → V) (i : ℕ) : V :=
  if h : i < n then x ⟨i, h⟩ else Fin.foldl i (fun v j => gate i j v (chain start gate x j)) start
termination_by i

/-- The place (i, j, a, b) of one bit in a description with W wires. It holds the value of the gate (i, j) on the inputs
a and b. -/
abbrev Row (W : ℕ) : Type := Fin W × Fin W × F2 × F2

/-- The values of the wires on the input x, for the description whose truth tables are c (Definition 12.10). -/
def chainVal {W n : ℕ} (c : Row W → F2) (x : Fin n → F2) : ℕ → F2 :=
  chain 0 (fun i j a b => if h : i < W ∧ j < W then c (⟨i, h.1⟩, ⟨j, h.2⟩, a, b) else a) x

/-- **Lemma 12.11(b).** If f(c, x) has a small circuit, then for each c the map x ↦ f(c, x) has a description, and every
bit of this description is a constant or a bit of c. -/
def CircuitsHaveDescriptions : Prop :=
  ∀ {C : Type} [Bits C] {n s m T : ℕ} (f : C × (Fin n → F2) → Fin m → F2), HasCirc f T → T + len C ≤ s → 1 ≤ n →
    ∃ code : C → Notions.Description n s m, IsProj code ∧ ∀ c x, (code c).run x = f (c, x)

end Pke.Kdm
