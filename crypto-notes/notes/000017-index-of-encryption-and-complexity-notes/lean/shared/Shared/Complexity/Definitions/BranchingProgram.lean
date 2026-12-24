/-!
# Branching programs

This file uses only core Lean.
-/

namespace Complexity

variable {ι β S : Type}

/-- A node of a branching program gives a result, or reads a bit and goes on to a node that depends on it. -/
inductive BranchingProgram.Node (ι β : Type) (size : Nat)
  | sink (b : β)
  | query (i : ι) (next : Bool → Fin size)

/-- A deterministic branching program that reads bits indexed by `ι`. Its size counts the sinks too, and its space is the
logarithm of its size. It may have cycles. -/
structure BranchingProgram (ι β : Type) where
  size : Nat
  start : Fin size
  node : Fin size → BranchingProgram.Node ι β size

/-- Every edge leads to a later node. An upper bound on size that is proved, or a lower bound that is assumed, should
ask for this. -/
def BranchingProgram.IsAcyclic (B : BranchingProgram ι β) : Prop :=
  ∀ j i next, B.node j = .query i next → ∀ b, j < next b

/-- The node reached after `t` steps on the input `x`. -/
def BranchingProgram.run (B : BranchingProgram ι β) (x : ι → Bool) : Nat → Fin B.size
  | 0 => B.start
  | t + 1 =>
    match B.node (B.run x t) with
    | .sink _ => B.run x t
    | .query i next => next (x i)

/-- On the input `x`, the program reaches a sink with the result `b` after reading at most `t` bits. -/
def BranchingProgram.Outputs (B : BranchingProgram ι β) (x : ι → Bool) (b : β) (t : Nat) : Prop :=
  B.node (B.run x t) = .sink b

/-- An oblivious branching program is a list of layers. Each names an input bit and says how the state changes for each
value of that bit. Its width is the number of states, the elements of `S`. -/
abbrev ObliviousProgram (ι S : Type) := List (ι × (Bool → S → S))

/-- The final state on the input `x`, from the initial state `s`. -/
def ObliviousProgram.run (B : ObliviousProgram ι S) (x : ι → Bool) (s : S) : S :=
  B.foldl (fun s layer => layer.2 (x layer.1) s) s

/-- Every layer permutes the states, if there are finitely many. -/
def ObliviousProgram.IsPermutation (B : ObliviousProgram ι S) : Prop := ∀ layer ∈ B, ∀ b, Function.Injective (layer.2 b)

end Complexity
