import Mathlib
import Shared.Probability.Fourier.Definitions
import Shared.Complexity.Definitions.BooleanMeasures

/-!
# Hyperplanes, sliced edges and threshold circuits

An edge of the hypercube is given by one of its ends `x` and its direction `i`. Its other end is `flipAt i x`, the
vertex `x` with its `i`th coordinate flipped.
-/

noncomputable section

namespace HypercubeSlicing

open Finset Cube Complexity

/-! ## Slicing (Section 1) -/

/-- A vertex of the hypercube whose coordinates are indexed by `ι`. The bits `false` and `true` stand for 0 and 1. -/
abbrev Vertex (ι : Type) := ι → Bool

/-- The hyperplane `⟨w, x⟩ = c`. We do not exclude `w = 0`, which slices nothing. -/
structure Hyperplane (ι : Type) where
  w : ι → ℝ
  c : ℝ

variable {ι γ : Type} [Fintype ι] [DecidableEq ι]

/-- The number `ℓ(x) = ⟨w, x⟩ - c`, whose sign tells on which side of the hyperplane the vertex `x` lies. -/
def Hyperplane.eval (ℓ : Hyperplane ι) (x : Vertex ι) : ℝ := (∑ i, if x i then ℓ.w i else 0) - ℓ.c

/-- A hyperplane *slices* an edge if the two ends lie strictly on opposite sides of it. -/
def Hyperplane.Slices (ℓ : Hyperplane ι) (x : Vertex ι) (i : ι) : Prop := ℓ.eval x * ℓ.eval (flipAt i x) < 0

/-- An edge is *sliced* by a family of hyperplanes if at least one of them slices it. -/
def Sliced (ℓ : γ → Hyperplane ι) (x : Vertex ι) (i : ι) : Prop := ∃ g, (ℓ g).Slices x i

open Classical in
/-- The number of sliced edges incident to the vertex `x`. -/
def slicedEdgesAt (ℓ : γ → Hyperplane ι) (x : Vertex ι) : ℕ := #{i | Sliced ℓ x i}

/-- The family slices every edge of the hypercube. -/
def SlicesEveryEdge (ℓ : γ → Hyperplane ι) : Prop := ∀ x i, Sliced ℓ x i

/-- The least number of hyperplanes that slice every edge of `{0,1}ⁿ`. -/
def slicingNumber (n : ℕ) : ℕ := sInf {m | ∃ ℓ : Fin m → Hyperplane (Fin n), SlicesEveryEdge ℓ}

/-! ## Threshold circuits (Section 4) -/

/-- A *threshold function* is 1 exactly when `⟨w, x⟩ ≥ c`, for some real weights `w` and threshold `c`. -/
def IsThreshold (f : Vertex ι → Bool) : Prop := ∃ ℓ : Hyperplane ι, ∀ x, f x = true ↔ 0 ≤ ℓ.eval x

/-- `f` depends on its `i`th bit: it is not a function of the other bits alone. -/
def DependsOnBit (f : Vertex ι → Bool) (i : ι) : Prop := ¬DependsOn f {i}ᶜ

/-- `C` is a circuit of depth at most two that computes parity, and each of its gates is a threshold function of its
arguments. Any gate, the output gate included, may read input bits and constants. -/
structure IsDepthTwoParityCircuit (C : Circuit ι Unit) : Prop where
  threshold : C.Over fun gate => IsThreshold gate.fn
  depth : C.DepthAtMost 2
  correct : ∀ x, C.eval x () = parityOf x

/-! ## Random exponents (Sections 3.1 and 5)

The proof looks for its vertex with a random polynomial `∏ g, ℓ_g ^ k g`. These definitions are needed only for the
statements about that method. -/

variable {m : ℕ}

/-- All exponents are positive. -/
def AllPositive (k : Fin m → ℕ) : Prop := ∀ g, 0 < k g

/-- The `g`th unit vector. -/
abbrev e (g : Fin m) : Fin m → ℕ := Pi.single g 1

/-- The two properties (3.2) of a distribution of exponent vectors. A `Law` has finite support, so `ν` is a distribution
on `{0, …, A}ᵐ` for some `A`. -/
structure Admissible (ν : Law (Fin m → ℕ)) : Prop where
  positive : 63 / 64 ≤ ν.pr AllPositive
  mass_le : ∀ k, AllPositive k → ∀ g, ν.mass k ≤ 2 * ν.mass (k - e g)

/-- The expected degree of the random polynomial as a product of affine functions, which is the sum of its exponents. -/
def expectedDegree (ν : Law (Fin m → ℕ)) : ℝ := ν.ex fun k => ∑ g, (k g : ℝ)

end HypercubeSlicing
