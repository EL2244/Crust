import ThreeXors.Paper.General.Pads
import ThreeXors.Paper.StatementsInFull
import Shared.Algebra.MvPolynomial.Defs

/-! # The hypothesis of the general construction

The security proof needs three things from a hard problem: pads, a shallow weak pseudorandom function, and the hardness
of the hint problem. They only have to exist. The schemes never use them. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography

/-! ## Shallow weak pseudorandom functions -/

section
variable {X : Type} [Bits X] (f : X → F2)

/-- f is a polynomial of degree at most d in the bits of its input. -/
abbrev HasBitDegreeLE (d : ℕ) : Prop := HasDegreeLEIn (flip bit) f d

/-- **Definition 12.6.** f has multiplicative depth D and width B: level 0 consists of B affine functions of the input,
each further level of B quadratic polynomials in the level before, and f is on level D. -/
def HasDepthAndWidth (D B : ℕ) : Prop := ∃ v : ℕ → Fin B → X → F2,
  (∀ i, HasBitDegreeLE (v 0 i) 1) ∧ (∀ e i, HasDegreeLEIn (flip (v e)) (v (e + 1) i) 2) ∧ f ∈ Set.range (v D)

/-- **Definition 12.4.** f has an algebraic branching program of size B, with the edge labels A and the nodes p. -/
def HasBranchingProgram (B : ℕ) : Prop := ∃ (A : ℕ → ℕ → X → F2) (p : ℕ → X → F2),
  (∀ u v, HasBitDegreeLE (A u v) 1) ∧ p 0 = 1 ∧ (∀ v > 0, p v = ∑ u ∈ Finset.range v, p u * A u v) ∧ p B = f

end

/-- **Definition 12.31.** f is a generalized weak pseudorandom function of a key and a point: its values at q random
points look uniform, given the points. The points may have any distribution, and once their coins are fixed, each of
their bits may still depend on one bit of the key. -/
def IsGeneralizedWeakPRF {a b : ℕ} (f : Str a × Str b → F2) (q S : ℕ) (ε : ℝ) : Prop :=
  ∃ (Coins : Type) (_ : Finite Coins) (_ : Nonempty Coins) (H : Coins → Str a → Fin q → Str b),
    (∀ ρ i c, ∃ s : Set (Fin a), s.Subsingleton ∧ DependsOn (H ρ · i c) s) ∧
    PseudorandomGiven (law fun ((ρ, k) : Coins × Str a) => (H ρ k, fun i => f (k, H ρ k i))) S ε

/-- There is such a function for 2^(4n + 3) points that is *shallow*. It has depth D, and its keys, its points, its
width and a branching program for it have size at most 2^w. -/
def ShallowWeakPRFExists (n w D S : ℕ) (ε : ℝ) : Prop := ∃ a ≤ 2 ^ w, ∃ b ≤ 2 ^ w, ∃ f : Str a × Str b → F2,
  HasDepthAndWidth f D (2 ^ w) ∧ HasBranchingProgram f (2 ^ w) ∧ IsGeneralizedWeakPRF f (2 ^ (4 * n + 3)) S ε

/-! ## The hint problem -/

/-- The hint problem with n hidden bits is hard: every circuit of size S has an instance on which it finds the first
hidden bit with probability below 1/2 + 1/S. This is `HintProblemIsHard` at one length. -/
def HintIsHardAt (n : ℕ) [NeZero n] (S : ℕ) : Prop :=
  ∀ A, circuits.Computes A S → ∃ (g : Description n (n ^ 3) (n * n)) (x : Str n),
    ((law (hintInstance g x)).bind A).pr (· = x 0) < 1 / 2 + 1 / S

/-! ## Settings -/

/-- **Definition 29.3.** A setting consists of the depth W of the weak pseudorandom function and a number ω = 2^j that
is large in comparison. The constant c₀ says how large, and the constant κ is the one of the tree. -/
@[ext] structure Setting (κ c₀ : ℕ) where
  (W j : ℕ)
  large : 0 < W ∧ 0 < j ∧ c₀ ^ 2 * (j + 2) ≤ 2 ^ j ∧ 4 * c₀ ^ 2 * (W + 12) ^ 2 ≤ 2 ^ j

namespace Setting
variable {κ c₀ : ℕ} (s : Setting κ c₀)

/-- U = ω^E. At the scale z, tables have U z coordinates. -/
def U : ℕ := (2 ^ s.j) ^ exponent κ

/-- The tree of scale z. -/
def tree (z : ℕ) : PadTree := { κ, j := s.j, z, n := s.U * z }

/-- **Definition 29.5.** The hypothesis at the scale z, for the size S and the advantage 1/S. The paper's H(z; L) has
S = 2^L. -/
structure Hypothesis (z S : ℕ) : Prop where
  pads : (s.tree z).HasPads S (1 / S)
  shallow : ShallowWeakPRFExists (s.U * z) (s.W * z) s.W S (1 / S)
  hint : HintIsHardAt (2 ^ ((s.W + 1) * z)) S

/-- The hypothesis holds at all large scales z, against the sizes that L allows for the length 2^z. -/
def HypothesisHolds (L : Level) : Prop := AtPowersOfTwo L fun N _ S => s.Hypothesis (Nat.log 2 N) S

end Setting
end ThreeXors.Paper
