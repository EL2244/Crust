import Mathlib
import Shared.Cryptography.Definitions.NoisyEquations
/-!
# Problems

The problems of Section 3 of the paper. As there, `n` is the number of unknowns and `m` is the number of samples.

Distributions are the shared library's `Law`: they have finite support, and an experiment is written as a `do` block.
`μ.pr` and `μ.ex` are probabilities and means, `unif X` is uniform, and `μ.iid ι` draws from `μ` once for each index in `ι`.

A solver is any map `X → Law Y` from instances to distributions on answers, so it may be randomized or quantum.
-/
noncomputable section
open Cryptography Matrix
open scoped Classical

namespace Toolkit

/-! ## Decision and search -/

section
variable {X Y S : Type}

/-- A decision problem: distinguish the real instance from the random one. -/
@[ext] structure Decision (X : Type) where
  real : Law X
  random : Law X

/-- The advantage of the solver `D` on a decision problem. -/
def Decision.adv (P : Decision X) (D : X → Law Bool) : ℝ :=
  |(P.real >>= D).pr (· = true) - (P.random >>= D).pr (· = true)|

/-- Distinguish a draw from `μ` from a uniform value. -/
def vsUniform [Finite X] [Nonempty X] (μ : Law X) : Decision X := ⟨μ, unif X⟩

/-- A search problem: an instance `x : X` is drawn with a hidden value `s : S`; find an answer `y : Y` that wins. -/
structure Search (X S Y : Type) where
  gen : Law (X × S)
  win : X → S → Y → Prop

/-- The advantage of the solver `A` on a search problem is its probability of success. -/
def Search.adv (P : Search X S Y) (A : X → Law Y) : ℝ :=
  P.gen.ex fun p => (A p.1).pr (P.win p.1 p.2)
end

/-!
## Noisy linear equations (Definition 3.1)

The paper's `Noisy(𝒜, σ, χ)` is the shared library's `NoisyEquations`, a structure with the fields `matrix`, `secret` and
`error`. Its `sample` is the distribution of `(A, A s + e)`, and its `planted` is that of the sample together with `s`.
-/

/-- A matrix over `R` and its labels. The rows are indexed by `m` and the columns by `n`. -/
abbrev Samples (R m n : Type) := Matrix m n R × (m → R)

end Toolkit

namespace Cryptography.NoisyEquations
open Toolkit
variable {R m n : Type} [Ring R] [Finite R] [Fintype m] [Fintype n] (P : NoisyEquations R m n)

/-- Distinguish `(A, A s + e)` from `(A, b)`, for an independent uniform `b`. -/
def decision : Decision (Samples R m n) where
  real := P.sample
  random := P.matrix.prod (unif (m → R))

/-- Find `s` from `(A, A s + e)`. -/
def search : Search (Samples R m n) (n → R) (n → R) where
  gen := P.planted
  win _ s y := y = s

/-- We mean the decision problem unless we say otherwise. -/
abbrev adv := P.decision.adv

end Cryptography.NoisyEquations

namespace Toolkit

/-- The plain problem: a uniform matrix, a uniform secret, and an error from `χ`. -/
abbrev Plain (R : Type) [Ring R] [Finite R] (n m : ℕ) (χ : Law (Fin m → R)) : NoisyEquations R (Fin m) (Fin n) :=
  { matrix := unif _, secret := unif _, error := χ }

/-! ## Error distributions -/

/-- Zero with probability `1 - τ`, and otherwise uniform among the nonzero elements (for `0 ≤ τ ≤ 1`). -/
def lpnError (R : Type) [Zero R] [Finite R] (τ : ℝ) : Law R := do
  if ← coin τ then (unif R).cond (· ≠ 0) else pure 0

/-- Uniform among the vectors of Hamming weight `t` (for `t ≤ card m`). -/
def exactWeight (R m : Type) [Zero R] [Finite R] [Fintype m] (t : ℕ) : Law (m → R) :=
  (unif (m → R)).cond (hammingNorm · = t)

/-- Uniform on the `w` consecutive integers `a, …, a + w - 1`. -/
def interval (a : ℤ) (w : ℕ) [NeZero w] : Law ℤ := (unif (Fin w)).map fun k => a + (k.val : ℤ)

/-- The centered binomial distribution: the sum of `2η` fair bits, minus `η`. -/
def Bin (η : ℕ) : Law ℤ := (unif (Fin (2 * η) → ZMod 2)).map fun v => (hammingNorm v : ℤ) - η

/-- A distribution on the integers, read in `R` (for `R = ZMod q`, reduced modulo `q`). -/
def inRing (R : Type) [IntCast R] (ψ : Law ℤ) : Law R := ψ.map Int.cast

/-- The sum of two independent draws, written `μ * ν` in the paper. -/
def conv {α : Type} [Add α] (μ ν : Law α) : Law α := do
  let x ← μ
  let y ← ν
  pure (x + y)

/-- A matrix whose columns are drawn independently from `χ`. -/
def columns {R m : Type} (n : Type) [Fintype n] (χ : Law (m → R)) : Law (Matrix m n R) :=
  (χ.iid n).map fun E => (Matrix.of E)ᵀ

/-! ## The three named plain problems -/

/-- LWE modulo `q`, with independent errors from `ψ`. -/
abbrev LWE (n m q : ℕ) [NeZero q] (ψ : Law ℤ) := Plain (ZMod q) n m ((inRing _ ψ).iid _)

/-- LPN over a finite field, with error rate `τ`. -/
abbrev LPN (F : Type) [Field F] [Finite F] (n m : ℕ) (τ : ℝ) := Plain F n m ((lpnError F τ).iid _)

/-- Decoding a random linear code with exactly `t` errors. -/
abbrev Dec (F : Type) [Field F] [Finite F] (n m t : ℕ) := Plain F n m (exactWeight F _ t)

/-! ## Local rings -/

/-- `R` is a local ring whose residue field has `ρ` elements. -/
def LocalWithResidue (R : Type) [CommRing R] (ρ : ℕ) : Prop :=
  ∃ _ : IsLocalRing R, ENat.card (IsLocalRing.ResidueField R) = ρ

/-- `q` is a power of the prime `ρ`. -/
def PrimePower (q ρ : ℕ) : Prop := ρ.Prime ∧ ∃ e, q = ρ ^ (e + 1)

/-- The paper's `π_ρ(n, g)`. By `SpanProbability`, it is the probability that `n + g` uniform vectors span `R ^ n`. -/
def spanProbability (ρ n g : ℕ) : ℝ := ∏ i ∈ Finset.range n, (1 - (ρ : ℝ)⁻¹ ^ (g + i + 1))

/-- A uniform invertible matrix. -/
def uniformGL (R : Type) [CommRing R] [Finite R] (n : Type) [Fintype n] [DecidableEq n] : Law (Matrix n n R) :=
  (unif (Matrix n n R)).cond fun M => IsUnit M.det

end Toolkit
