import LogDepthKeys.Definitions
import Shared.Complexity.Definitions.BranchingProgram
import Shared.Complexity.Circuit.Majority

/-!
# Classes of eavesdroppers (Section 6)

An eavesdropper reads a transcript whose length is polynomial in `n`. So these classes consist of families of functions
with polynomially many inputs, and not of languages. Theorem 1.1 does not use them.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real Matrix

/-- A parity branching program on the nodes `0, …, size`. For `i < j`, the edge from `i` to `j` is labelled by an
affine function of the input, which is zero if there is no edge. -/
structure ParityProgram (ℓ : ℕ) where
  size : ℕ
  linear : ℕ → ℕ → Str ℓ
  constant : ℕ → ℕ → F2

/-- The sum, over all paths from the node 0 to a given node, of the product of the labels. -/
def ParityProgram.paths {ℓ : ℕ} (B : ParityProgram ℓ) (x : Str ℓ) : ℕ → F2
  | 0 => 1
  | j + 1 => ∑ i : Fin (j + 1), B.paths x i * (B.linear i (j + 1) ⬝ᵥ x + B.constant i (j + 1))

/-- A Boolean function for each `n`. -/
structure Family where
  inputs : ℕ → ℕ
  fn : ∀ n, Str (inputs n) → F2

namespace Family

/-- `NCᵉ`, for real `e`: circuits of polynomial size and depth `O(logᵉ n)`. -/
protected def NC (e : ℝ) : Set Family :=
  {g | ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, HasCircuit (g.fn n) (n ^ C) (C * logb 2 n ^ e)}

/-- `AC¹`: circuits of polynomial size and depth `O(log n)`, with AND and OR of any number of arguments. -/
protected def AC1 : Set Family := {g | ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, HasCircuit (g.fn n) (n ^ C) (C * logb 2 n) .andOr}

/-- `L/poly`: branching programs of polynomial size. -/
protected def L : Set Family :=
  {g | ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : BranchingProgram (Fin (g.inputs n)) F2,
    g.inputs n + B.size ≤ n ^ C ∧ B.IsAcyclic ∧ ∀ x, B.Outputs (fun i => x i = 1) (g.fn n x) B.size}

/-- `⊕L/poly`: parity branching programs of polynomial size. -/
protected def ParityL : Set Family :=
  {g | ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ParityProgram (g.inputs n),
    g.inputs n + B.size ≤ n ^ C ∧ ∀ x, B.paths x B.size = g.fn n x}

/-- An affine majority reduction: `g` is the majority of polynomially many values of `E`, at affine images of the
input and with fixed bits added. The majority is 1 if more than half of the bits are 1. -/
def ReducesTo (g E : Family) : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, g.inputs n ≤ n ^ C ∧ ∃ n' ≤ n ^ C, ∃ m ≤ n ^ C,
    ∃ (A : Fin m → Matrix (Fin (E.inputs n')) (Fin (g.inputs n)) F2) (b : Fin m → Str (E.inputs n')) (γ : Fin m → F2),
      ∀ z, g.fn n z = majority fun i => E.fn n' (A i *ᵥ z + b i) + γ i

open Classical in
/-- The functions that decide whether a word of `n` letters is in `L`. Each letter is given by a block of `k` bits. -/
def ofLanguage {T : Type} (L : Language T) {k : ℕ} (letter : Str k → T) : Family where
  inputs n := n * k
  fn n x := if (List.ofFn fun i : Fin n => letter fun j => x (finProdFinEquiv (i, j))) ∈ L then 1 else 0

end Family

/-- The class is closed under affine majority reductions. -/
def ClosedUnderReductions (𝒞 : Set Family) : Prop := ∀ E ∈ 𝒞, ∀ g : Family, g.ReducesTo E → g ∈ 𝒞

/-- Every eavesdropper in the class has an advantage below any inverse polynomial, infinitely often. -/
def InfinitelyOftenSecure (P : ℕ → Protocol) (𝒞 : Set Family) : Prop :=
  ∀ E : ∀ n, Str (P n).length → F2, Family.mk _ E ∈ 𝒞 →
    ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, advantage (P n).session (E n) < 1 / n ^ K

end LogDepthKeys
