import Mathlib
import Shared.Probability.Definitions
import Shared.Algebra.MvPolynomial.Defs

/-!
# Definitions

A point of the Boolean cube is a function `x : ι → Bool`, and `cubePoint x` is the same point with coordinates `0` and
`1` in a field. A `Law` is a probability distribution with finite support, with probabilities `pr` and means `ex`. It is
the same thing as a `PMF` with finite support (`Law.equivPMF`), and `OrDegree.Sanity` restates Definition 1.1 for `PMF`.
-/

noncomputable section

namespace OrDegree

open MvPolynomial

variable {ι : Type} {F : Type*} [Field F]

/-! ## Probabilistic degree -/

/-- The OR of the bits indexed by `ι`. The paper's `ORₙ` is `OR (Fin n)`. -/
def OR (ι : Type) [Fintype ι] (x : ι → Bool) : Bool := decide (∃ i, x i = true)

/-- A bit, as an element of a field. -/
def bit (b : Bool) : F := if b then 1 else 0

/-- **Definition 1.1.** The random polynomial `p` is an `ε`-error probabilistic polynomial of degree `d` for `f`. -/
structure IsProbabilisticPolynomial (p : Law (MvPolynomial ι F)) (ε : ℝ) (f : (ι → Bool) → Bool) (d : ℕ) : Prop where
  degree_le : ∀ P ∈ p.support, totalDegree P ≤ d
  correct : ∀ x, 1 - ε ≤ p.pr fun P => eval (cubePoint x) P = bit (f x)

variable (F) in
/-- **Definition 1.1.** The `ε`-error probabilistic degree of `f` over `F`. For `ε ≥ 0` and finitely many variables
the set is not empty, so this is a true minimum (`MinimumIsAttained`). -/
def pdeg (ε : ℝ) (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ p : Law (MvPolynomial ι F), IsProbabilisticPolynomial p ε f d}

/-- For each variable there is an input at which flipping that variable changes `f`. -/
def DependsOnAll [DecidableEq ι] (f : (ι → Bool) → Bool) : Prop :=
  ∀ i, ∃ x, f (Function.update x i (!x i)) ≠ f x

/-! ## Supports and cylinders (Section 2.1) -/

/-- The support of a polynomial: the points of the cube at which it is not zero. -/
def supp (Q : MvPolynomial ι F) : Set (ι → Bool) := Function.support fun x => eval (cubePoint x) Q

/-- The cylinder `B^R`: the points from which `B` can be reached by changing only coordinates in `R`. -/
def cylinder (B : Set (ι → Bool)) (R : Finset ι) : Set (ι → Bool) := {x | ∃ y ∈ B, ∀ i ∉ R, y i = x i}

variable [Fintype ι]

/-- The uniform measure of a subset of the cube. -/
def μ (B : Set (ι → Bool)) : ℝ := (unif (ι → Bool)).pr (· ∈ B)

/-- The random set that contains each `i` independently, with probability `p i`. When every `p i` is `η`, this is
the `η`-random subset `randomSubset ι η`. -/
def independentSubset (p : ι → ℝ) : Law (Finset ι) :=
  (Law.pi fun i => coin (p i)).map fun b => Finset.univ.filter fun i => b i

/-- The chance of an escape: a uniformly random point is a zero of `Q`, and `Q` can be made nonzero by changing
coordinates in an `η`-random subset. -/
def escapeProb (Q : MvPolynomial ι F) (η : ℝ) : ℝ :=
  (randomSubset ι η).ex fun R => μ (cylinder (supp Q) R \ supp Q)

/-! ## Inputs at many scales (Section 5) -/

/-- The fraction of the variables that is kept in a round. -/
def θ : ℝ := 1 / 2 ^ 24

variable (ι) in
/-- The distribution `νₘ`: choose a scale `j` uniformly from `1, …, m`, and then set each bit independently with
probability `θʲ / 2`. -/
def scaleMixture (m : ℕ) [NeZero m] : Law (ι → Bool) :=
  (unif (Fin m)).bind fun j => (coin (θ ^ (j.val + 1) / 2)).iid ι

end OrDegree
