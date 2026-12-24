import Shared.Probability.Definitions
import Shared.Complexity.Definitions.Bits

/-!
# Sumsets, sumset extractors and sumset decompositions

Circuits and probability come from the shared library. `HasCirc f s` says that `f` is computed by a circuit with at most
`s` gates, each of which applies any function of two bits to inputs, constants or earlier gates. A `Law α` is a
probability distribution with finite support, and `unif` and `unifOn` are the uniform ones.
-/

noncomputable section

namespace FiveNGates

open Finset

export Complexity (F2 HasCirc)

/-- The strings of `n` bits. Addition is XOR. -/
abbrev BitString (n : ℕ) : Type := Fin n → F2

variable {n : ℕ}

/-- The fraction of the inputs on which two functions agree. -/
def agreement (f g : BitString n → F2) : ℝ := (unif (BitString n)).pr fun x => f x = g x

/-- A sumset `A + B`, given by its two nonempty summands. -/
@[ext] structure Sumset (n : ℕ) where
  A : Finset (BitString n)
  B : Finset (BitString n)
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty

/-- The distribution of `a + b`, for independent uniform `a ∈ A` and `b ∈ B`. -/
def Sumset.source (S : Sumset n) : Law (BitString n) := do
  let a ← unifOn S.A S.A_nonempty
  let b ← unifOn S.B S.B_nonempty
  return a + b

/-- Both summands have at least `2 ^ k` elements. -/
def Sumset.HasEntropy (S : Sumset n) (k : ℝ) : Prop := (2 : ℝ) ^ k ≤ #S.A ∧ (2 : ℝ) ^ k ≤ #S.B

/-- A sumset extractor for entropy `k` with error `δ` is nearly unbiased on every large sumset. -/
def IsSumsetExtractor (g : BitString n → F2) (k δ : ℝ) : Prop :=
  ∀ S : Sumset n, S.HasEntropy k → |(S.source.pr fun x => g x = 1) - 1 / 2| ≤ δ

/-- Definition 5.1. A sumset decomposition of `f` of rate `ε` is a random sumset with three properties. -/
structure IsSumsetDecomposition (f : BitString n → F2) (ε : ℝ) (μ : Law (Sumset n)) : Prop where
  /-- (a) The function is constant on it. -/
  const : ∀ S ∈ μ.support, ∃ c, ∀ a ∈ S.A, ∀ b ∈ S.B, f (a + b) = c
  /-- (b) It covers all inputs evenly. -/
  even : μ.bind Sumset.source = unif (BitString n)
  /-- (c) It is almost always large. -/
  large : (μ.pr fun S => ¬S.HasEntropy (ε * n)) ≤ 2 ^ (-√n)

/-- The function has a sumset decomposition of rate `ε`. -/
def HasSumsetDecomposition (f : BitString n → F2) (ε : ℝ) : Prop := ∃ μ, IsSumsetDecomposition f ε μ

/-- A rectangle, written as a sumset: Red holds the positions in `red` and Blue the others, and each fills the other's
positions with zeros. -/
def Sumset.IsRectangle (S : Sumset n) (red : Set (Fin n)) : Prop :=
  (∀ a ∈ S.A, ∀ i ∉ red, a i = 0) ∧ ∀ b ∈ S.B, ∀ i ∈ red, b i = 0

/-- For some way of dividing the input bits, the function has a sumset decomposition that consists of rectangles. -/
def HasRectangleDecomposition (f : BitString n → F2) (ε : ℝ) : Prop :=
  ∃ red μ, IsSumsetDecomposition f ε μ ∧ ∀ S ∈ μ.support, S.IsRectangle red

end FiveNGates
