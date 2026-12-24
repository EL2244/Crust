import CipherToDecoding.Scale.Easy
import Shared.Algebra.Hamming

/-!
# Branching programs

The programs of Section 10.2, in the form of algebraic branching programs over `F₂`. A program is an acyclic graph whose
edges carry affine functions of the input, and the value of a node is the sum, over the paths that reach it from the
source, of the product of their labels. There may be very many nodes, as long as few of them are non-zero on any input.

In the paper a program reads a secret input in cyclic order, and is itself computed from a public text. Here one fixed
program reads both the secret and the text, in no particular order.
-/

namespace CipherToDecoding
open Complexity Filter Matrix

/-- A program with at most `width` nodes. Its depth, and its number of non-zero nodes, are at most `cost`. -/
structure Program (X : Type) [Bits X] (cost width : ℕ) where
  Node : Type
  [fintype : Fintype Node]
  /-- The label of the edge into a node from another node, or from the source `none`. -/
  label : Node → Option Node → X → F2
  value : X → Node → F2
  depth : Node → ℕ
  affine : ∀ v u, IsAffine (label v u)
  acyclic : ∀ v u x, depth v ≤ depth u → label v (some u) x = 0
  value_eq : ∀ x v, value x v = label v none x + ∑ u, label v (some u) x * value x u
  depth_lt : ∀ v, depth v < cost
  sparse : ∀ x, hammingNorm (value x) ≤ cost
  card_le : Fintype.card Node ≤ width

attribute [instance] Program.fintype

/-- Each bit of `f` is a sum of nodes of one program. -/
def HasProgram {X K : Type} [Bits X] (f : X → K → F2) (cost width : ℕ) : Prop :=
  ∃ (P : Program X cost width) (out : Matrix K P.Node F2), ∀ x, f x = out *ᵥ P.value x

/-- `f` has programs of small cost and feasible width. (The paper's small programs also have small width.) -/
def SmallProgram {X K : ℕ → Type} [∀ s, Bits (X s)] (f : ∀ s, X s → K s → F2) : Prop :=
  ∃ cost width, Small cost ∧ Feasible width ∧ ∀ᶠ s in atTop, HasProgram (f s) (cost s) (width s)

end CipherToDecoding
