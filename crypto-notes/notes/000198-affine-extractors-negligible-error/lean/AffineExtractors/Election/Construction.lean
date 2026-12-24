import AffineExtractors.Election.LightestBin
import AffineExtractors.Election.Slots
import AffineExtractors.Folded
import AffineExtractors.Ladder.Rung

/-!
# The extractor for polylogarithmic dimension

Definition 9.3 and Construction 9.5. Where the paper pads the image of a short seed with zeros, here the seed itself is
filled up, so that every seed is a list of exactly `8L` candidates.
-/

noncomputable section

namespace AffineExtractors

/-- The size of an election: there are `2 ^ χ` candidates, and a bin gets `L` of them on average. -/
structure Election where
  χ : ℕ
  L : ℕ

namespace Election

open Finset

variable (E : Election) {n : ℕ}

/-! ## Parameters -/

/-- The length of the output, and of a seed. -/
def m : ℕ := 8 * E.L * E.χ
/-- The dimension that a good candidate keeps. -/
def e : ℕ := E.m ^ 25
def T : ℕ := 6 * E.m
/-- There are `q²` slots. -/
def q : ℕ := nextPrime E.m
/-- The first round counts its degrees upwards from `R₀`. -/
def R₀ : ℕ := 8 * E.T ^ 2
/-- The second round counts its degrees downwards from `R₁`. -/
def R₁ : ℕ := E.R₀ + 2 * E.q ^ 2
/-- The length of the index of a bin. -/
def binBits : ℕ := E.χ - Nat.log 2 E.L

instance : Fact E.q.Prime := ⟨prime_nextPrime _⟩

abbrev Candidate : Type := BitString E.χ
abbrev Bin : Type := BitString E.binBits
abbrev Seed : Type := Fin (8 * E.L) → E.Candidate

/-! ## Extraction with a seed -/

/-- `Ev_ζ`: the linear maps of all the candidates in the seed, side by side. -/
def shorten (ζ : E.Seed) : BitString n →ₗ[𝔽₂] BitString (8 * E.L * (E.e * E.χ)) :=
  .pi fun j => .proj (finProdFinEquiv.symm j).2 ∘ₗ folded E.e (ζ (finProdFinEquiv.symm j).1)

/-- The first `b` bits of `B_R(ζ, x)`: shorten `x`, and apply the polynomial of degree `2R + 3`. -/
def B (b R : ℕ) (ζ : E.Seed) (x : BitString n) : BitString b := rung b E.T R (E.shorten ζ x)

/-- A string of `m` bits, as a seed. -/
def split (v : BitString E.m) : E.Seed := fun i j => v (finProdFinEquiv (i, j))

/-- A set of at most `8L` candidates, as a seed. -/
def list (C : Finset E.Candidate) : E.Seed := fun i => (Complexity.sorted C).getD i 0

/-! ## The four steps -/

/-- Round 1. The candidate `z` extracts a fresh seed for its slot `p`. The degree rises with `p`. -/
def freshSeed (z : E.Candidate) (p : ℕ) (x : BitString n) : BitString E.m := E.B E.m (E.R₀ + p) (fun _ => z) x

/-- Round 2. It extracts again, with that seed. Now the degree falls with `p`. -/
def term (z : E.Candidate) (p : ℕ) (x : BitString n) : E.Bin :=
  E.B E.binBits (E.R₁ - p) (E.split (E.freshSeed z p x)) x

/-- The sum of its terms is the bin into which the candidate jumps. -/
def jump (z : E.Candidate) (x : BitString n) : E.Bin := ∑ p ∈ slots E.q z, E.term z p x

/-- The members of the bin `β`. -/
def bin (x : BitString n) (β : E.Bin) : Finset E.Candidate := {z | E.jump z x = β}

/-- The first bin with at most `L` members wins. -/
def winner (x : BitString n) : Finset E.Candidate := firstLight E.L (E.bin x)

/-- The output is extracted with the winning bin as the seed, at a degree above that of the whole election. -/
def extractor (x : BitString n) : BitString E.m := E.B E.m (E.m ^ 5) (E.list (E.winner x)) x

end Election

end AffineExtractors
