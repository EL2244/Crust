import QuantumIdealCipher.Definitions.Ciphers
import Shared.Complexity.Definitions.DecisionTree

/-! # Test circuits, and their two meanings

A test circuit has a control register with values in `C`, on which it computes freely, and word registers with names in
`W`. It can only add words to one another and test them. It can be run on quantum states, where a word has `n` qubits,
and it can be run symbolically, where a word is a sum of formal variables. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
export Complexity (DecisionTree)
variable {C W V T L : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]

/-- A choice of some of the word registers. -/
abbrev Form (W : Type) : Type := W → F2

/-- `combine x a` is the sum of the words that `a` chooses. -/
def combine (x : W → V) : Form W →ₗ[F2] V := Fintype.linearCombination F2 x

open Classical in
/-- The leaf that a decision tree reaches, if `passes` says which tests are passed. -/
def _root_.Complexity.DecisionTree.leafAt (passes : T → Prop) (tree : DecisionTree T L) : L := tree.eval (passes ·)

inductive TestKind : Type
  | equality
  | uniformity
  deriving DecidableEq

/-- **Definition 8.1.** A step of a test circuit. -/
inductive Step (C W : Type) [Fintype W] [DecidableEq W] : Type
  /-- Applies to the words an invertible matrix that the control value selects, and permutes the control values. -/
  | linear (π : Equiv.Perm C) (M : C → (Matrix W W F2)ˣ)
  /-- Makes tests of one kind, and permutes the control values according to the outcomes. The control values that share
  a tree form a block, and stay in it. -/
  | test (kind : TestKind) (tree : C → DecisionTree (Form W) (Equiv.Perm C))
      (stays : ∀ c passes, tree ((tree c).leafAt passes c) = tree c)

/-- The first step of the list acts first. -/
abbrev TestCircuit (C W : Type) [Fintype W] [DecidableEq W] : Type := List (Step C W)

/-- The effect of a step, given a rule that says which tests the words pass. -/
def Step.run (passes : TestKind → (W → V) → Form W → Prop) : Step C W → C × (W → V) → C × (W → V)
  | .linear π M, (c, x) => (π c, fun i => combine x ((M c).val i))
  | .test kind tree _, (c, x) => ((tree c).leafAt (passes kind x) c, x)

/-! ## Quantum execution -/

section Quantum
variable [Fintype C] [DecidableEq C] (n : ℕ)

/-- A Hadamard gate on every qubit of every word. -/
def fourier : Op (W → Word n) :=
  tensorPi fun _ => tensorPi fun _ => of fun a b : F2 => (if a * b = 0 then 1 else -1) / (√2 : ℝ)

/-- An equality test asks whether a sum of words is zero. A uniformity test asks the same in the Hadamard basis, so for
a single word it asks whether that word is in the uniform superposition. -/
def Step.op (S : Step C W) : Op (C × (W → Word n)) :=
  let P := basisMap (S.run fun _ (x : W → Word n) a => combine x a = 0)
  match S with
  | .test .uniformity _ _ => (1 : Op C) ⊗ₖ fourier n * P * (1 : Op C) ⊗ₖ fourier n
  | _ => P

def TestCircuit.op : TestCircuit C W → Op (C × (W → Word n))
  | [] => 1
  | S :: rest => TestCircuit.op rest * S.op n

end Quantum

/-! ## Symbolic execution (Definition 8.2) -/

/-- The sums of countably many formal variables. -/
abbrev FormalSum : Type := ℕ →₀ F2

/-- The outcomes of tests on formal sums, where `K` is the span of the words known outside the circuit. A single word is
uniform if it is linearly independent of `K` and of the other words. -/
def Passes (K : Submodule F2 V) : TestKind → (W → V) → Form W → Prop
  | .equality, x, a => combine x a = 0
  | .uniformity, x, u => ∃ f : V →ₗ[F2] F2, (∀ v ∈ K, f v = 0) ∧ ∀ i, f (x i) = u i

def TestCircuit.run (T : TestCircuit C W) (K : Submodule F2 V) (state : C × (W → V)) : C × (W → V) :=
  T.foldl (fun state S => S.run (Passes K) state) state

/-- A symmetry permutes the control values and the word registers. -/
abbrev Symmetry (C W : Type) : Type := Equiv.Perm C × Equiv.Perm W

def Symmetry.apply {A : Type} (σ : Symmetry C W) (state : C × (W → A)) : C × (W → A) := (σ.1 state.1, state.2 ∘ σ.2)

/-- **Definition 8.4.** `T` returns every symbolic input with control value in `C₀` unchanged, up to a symmetry in `G`
and a change of variables that fixes `K`. -/
def TestCircuit.SymbolicallyTrivial (T : TestCircuit C W) (C₀ : Set C) (G : Set (Symmetry C W)) : Prop :=
  ∀ K : Submodule F2 FormalSum, K.FG → ∀ c ∈ C₀, ∀ x : W → FormalSum,
    ∃ σ ∈ G, ∃ φ : FormalSum ≃ₗ[F2] FormalSum, (∀ v ∈ K, φ v = v) ∧ T.run K (c, x) = σ.apply (c, φ ∘ x)

/-- The largest number of tests of one kind that a step makes from the control value `c`. -/
def Step.depth (kind : TestKind) (c : C) : Step C W → ℕ
  | .linear _ _ => 0
  | .test kind' tree _ => if kind' = kind then (tree c).depth else 0

/-- **Definition 8.5.** A step costs `√d` if `d` bounds the depth of every tree of the given kind that it uses in a
symbolic execution from `C₀`. -/
def TestCircuit.CostAtMost (T : TestCircuit C W) (C₀ : Set C) (kind : TestKind) (cost : ℝ) : Prop :=
  ∃ d : Fin T.length → ℕ, ∑ j, √(d j) ≤ cost ∧
    ∀ K : Submodule F2 FormalSum, K.FG → ∀ c ∈ C₀, ∀ (x : W → FormalSum) (j : Fin T.length),
      T[j].depth kind (TestCircuit.run (T.take j) K (c, x)).1 ≤ d j

end QuantumIdealCipher
