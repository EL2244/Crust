import Mathlib
import Shared.Complexity.Definitions.Classes

/-!
# Rigidity, algorithms with an NP oracle, and linear circuits

Turing machines, the class `NP` and polynomial time with an oracle are those of the shared library. There a natural
number is written in unary, so an algorithm whose input is `n : ℕ` has time polynomial in `n`. We call that input `1ⁿ`.
A matrix is written as its table.
-/

noncomputable section

namespace RigidMatrices

open Complexity Filter Matrix Real

variable {F : Type} [Field F] {n : ℕ}

/-! ## Rigidity -/

/-- The `n × n` matrices with entries in `F`. -/
abbrev Square (n : ℕ) (F : Type) : Type := Matrix (Fin n) (Fin n) F

open Classical in
/-- The number of entries that have to be changed to turn `M` into `L`. Here `M.vec` is the vector of all entries. -/
def changes (M L : Square n F) : ℕ := hammingDist M.vec L.vec

/-- The rigidity of `M` at rank `r` exceeds `t`: it takes more than `t` changes to bring the rank down to `r`. -/
def Rigid (M : Square n F) (r t : ℝ) : Prop := ∀ L : Square n F, L.rank ≤ r → t < changes M L

/-! ## Algorithms -/

open Classical in
/-- A deterministic polynomial-time algorithm computes `f`, given an oracle for a language in NP. -/
def PolyTimeWithNP {α β : Type} [Coded α] [Coded β] (f : α → β) : Prop :=
  ∃ O ∈ NP, PolyTimeWith (fun q => decide (q ∈ O)) f

/-- On input `1ⁿ`, such an algorithm outputs the matrix `M n`. -/
def ConstructibleWithNP [Coded F] (M : ∀ n, Square n F) : Prop :=
  PolyTimeWithNP fun n => (⟨n, M n⟩ : Σ n, Square n F)

/-! ## Linear circuits -/

/-- A linear circuit with `n` inputs and `n` outputs. Its nodes are the inputs and the gates. Each gate has two
incoming wires, and forms a linear combination of the values at their sources. Any node may serve as an output. -/
structure LinearCircuit (F : Type) (n : ℕ) where
  gates : ℕ
  source : Fin gates → Fin 2 → Fin n ⊕ Fin gates
  acyclic : ∀ g j g', source g j = .inr g' → g' < g
  coefficient : Fin gates → Fin 2 → F
  output : Fin n → Fin n ⊕ Fin gates

namespace LinearCircuit

/-- The size of a circuit is the number of its wires. -/
def size (C : LinearCircuit F n) : ℕ := 2 * C.gates

/-- No path has more than `d` wires: the nodes lie on the levels `0, …, d`, and each wire leads to a higher level. -/
def DepthAtMost (C : LinearCircuit F n) (d : ℝ) : Prop :=
  ∃ level : Fin n ⊕ Fin C.gates → ℕ, (∀ g j, level (C.source g j) < level (.inr g)) ∧ ∀ v, level v ≤ d

/-- The circuit computes `x ↦ M x`. Here `y` lists the values of the gates. -/
def Computes (C : LinearCircuit F n) (M : Square n F) : Prop :=
  ∀ x : Fin n → F, ∃ y : Fin C.gates → F,
    (∀ g, y g = ∑ j, C.coefficient g j * Sum.elim x y (C.source g j)) ∧ Sum.elim x y ∘ C.output = M *ᵥ x

end LinearCircuit

/-- Linear circuits of depth `O(log n)` for the matrices `M n` have size `Ω(s n)`. -/
def LogDepthNeedsSize (M : ∀ n, Square n F) (s : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ C : LinearCircuit F n,
    C.Computes (M n) → C.DepthAtMost (c * logb 2 n) → δ * s n ≤ C.size

end RigidMatrices
