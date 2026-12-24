import Shared.Complexity.Definitions.Netlist
import Shared.Complexity.Definitions.WordMachine
import Shared.Cryptography.Definitions.Algorithms

/-!
# Algorithms and their cost (Section 7)

A polynomial gap depends on the model of computation, so the models are concrete: Boolean circuits with gates of fan-in
two, and programs for a word RAM. Both come from the shared library. A circuit has fair coins among its inputs, and a program
can draw a uniform word in one step.

A randomized algorithm from `X` to `Y` is described by the distribution of its output on each input, which is a function
`X → Law Y`. A family has one such function for each size `n`.
-/

noncomputable section
namespace TriangleKeys
open Complexity Filter

export Complexity (F2)
export Cryptography (Str Negligible)

/-! ## How inputs and outputs are written -/

/-- The elements of a type are written as strings of bits, all of one length. In every type that the statements use,
different elements are written differently (`Sanity/Writing.lean`). -/
class Written (X : Type) where
  length : ℕ
  write : X → List F2
  length_write : ∀ x, (write x).length = length

export Written (length write length_write)
attribute [simp] length_write

section Writing
variable {I J X Y : Type} [Written I] [Written J] [Written X] [Written Y]

instance : Written Unit := ⟨0, fun _ => [], by simp⟩
instance : Written F2 := ⟨1, fun b => [b], by simp⟩
instance : Written (X × Y) := ⟨length X + length Y, fun p => write p.1 ++ write p.2, by simp⟩

/-- A number below `N` is written in binary, lowest digit first. -/
instance {N : ℕ} : Written (Fin N) :=
  ⟨Nat.clog 2 N, fun i => (List.range (Nat.clog 2 N)).map fun k => ((i.val / 2 ^ k : ℕ) : F2), by simp⟩

/-- An absent value is a string of zeros, and a value that is present follows a one. -/
instance : Written (Option X) :=
  ⟨length X + 1, fun o => o.elim (.replicate (length X + 1) 0) (1 :: write ·), by rintro (_ | _) <;> simp⟩

/-- The bits as the numbers 0 and 1. A program reads and prints one bit in each word. -/
def words (x : X) : List ℕ := (write x).map ZMod.val

/-- The number with these binary digits. -/
def number (x : X) : ℕ := Nat.ofDigits 2 (words x)

/-- All elements of a finite type, in increasing order. -/
def inOrder (I : Type) [Finite I] [Written I] : List I :=
  (@Finset.univ I (.ofFinite I)).toList.insertionSort (number · ≤ number ·)

/-- A table or a tuple is written entry by entry. -/
instance [Finite I] {X : I → Type} [∀ i, Written (X i)] : Written (∀ i, X i) :=
  ⟨((inOrder I).map fun i => length (X i)).sum, fun x => (inOrder I).flatMap fun i => write (x i), by simp⟩

/-- Writing `z` as `φ z` is written. -/
@[reducible] def Written.via {Z : Type} (φ : Z → X) : Written Z := ⟨length X, fun z => write (φ z), by simp⟩

open Classical in
instance : Written Prop := .via fun p => if p then (1 : F2) else 0
instance {p : X → Prop} : Written {x // p x} := .via Subtype.val
instance [Finite I] [Finite J] : Written (Matrix I J X) := .via fun A i j => A i j

/-! ## Circuits and programs -/

/-- A circuit reads the bits of its input and a number of coins. -/
abbrev Circuit (X Y : Type) [Written X] [Written Y] : Type :=
  Σ coins : ℕ, Netlist (Fin (length X) ⊕ Fin coins) (Fin (length Y))

/-- The number of coins and gates. -/
def Circuit.size : Circuit X Y → ℕ
  | ⟨coins, gates, _⟩ => coins + gates

/-- The distribution of the bits on the output wires. -/
def Circuit.output (C : Circuit X Y) (x : X) : Law (List F2) :=
  law fun coins : Str C.1 => List.ofFn (C.2.run (Sum.elim (fun k => (write x).getD k 0) coins))

end Writing

/-- The paper's two models are `circuits false` and `programs`. In the further model `circuits true`, all circuits are
*explicit*: one deterministic machine prints them in time polynomial in `n`. -/
inductive Model
  | circuits (explicit : Bool)
  | programs

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)]

/-- For all large `n`, the model carries out `A n` at a cost of at most `T n`, on all inputs and for all coins. A program is
given `n` and has no advice, and its words are logarithmic in `n` and in the length of its input. -/
def HasCost : Model → (ℕ → ℝ) → (∀ n, X n → Law (Y n)) → Prop
  | .circuits explicit, T, A => ∃ C : ∀ n, Circuit (X n) (Y n), (explicit → PolyTime C) ∧
      ∀ᶠ n in atTop, (C n).size ≤ T n ∧ ∀ x, (C n).output x = (A n x).map write
  | .programs, T, A => ∃ M : WordRAM.Machine,
      ∀ᶠ n in atTop, ∀ x, M.OutputsLaw (n :: words x) ((A n x).map words) ⌊T n⌋₊

/-- `T = Õ(n ^ a)`. -/
def SoftO (a : ℝ) (T : ℕ → ℝ) : Prop := ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, T n ≤ (n : ℝ) ^ a * Real.log n ^ c

/-- `A` has cost `Õ(n ^ a)`. -/
def HasExponent (m : Model) (a : ℝ) (A : ∀ n, X n → Law (Y n)) : Prop := ∃ T, SoftO a T ∧ HasCost m T A

/-- Some algorithm of cost `Õ(n ^ a)` is within negligible statistical distance of `A` on every input. The error allows for
uniform choices that fair coins cannot make exactly, and for matrix products that are computed by randomized algorithms. -/
def Implemented (m : Model) (a : ℝ) (A : ∀ n, X n → Law (Y n)) : Prop :=
  ∃ B δ, HasExponent m a B ∧ Negligible δ ∧ ∀ᶠ n in atTop, ∀ x, Close (δ n) (B n x) (A n x)

end TriangleKeys
