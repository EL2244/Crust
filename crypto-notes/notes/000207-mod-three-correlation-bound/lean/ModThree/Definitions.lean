import Mathlib
import Shared.Algebra.MvPolynomial.Defs

/-!
# Definitions

An input is a string of bits `x : ι → Bool`, and a polynomial is given as the function that it computes on the inputs.
Three notions come from the shared library:

* `cubePoint x` is the input `x`, as a point with coordinates 0 and 1;
* `HasCubeDegreeLE P d` says that `P` agrees at these points with a polynomial of total degree at most `d`;
* `lowDegreeIn cubePoint d` is the space of all such functions.

The others are Mathlib's. In particular, `𝔼 x, F x` is the mean of `F` over all inputs.
-/

noncomputable section

namespace ModThree

open Module
open scoped BigOperators

variable {ι : Type} [Fintype ι]

/-! ## Counting -/

/-- A bit, as the number 0 or 1. -/
def bit {R : Type} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- The weight `|x|` is the number of ones in `x`. (The zero of `Bool` is `false`.) -/
def weight (x : ι → Bool) : ℕ := hammingNorm x

/-- The XOR of all the bits. -/
def parity (x : ι → Bool) : Bool := Odd (weight x)

/-- More than half of the bits are ones. -/
def majority (x : ι → Bool) : Bool := Fintype.card ι < 2 * weight x

/-- `P` counts modulo `D`: it is a function of the weight modulo `D`. In particular it is symmetric. -/
def CountsModulo {R : Type} (D : ℕ) (P : (ι → Bool) → R) : Prop := P.FactorsThrough fun x => weight x % D

/-! ## Correlation (Sections 1 and 3) -/

/-- `e(t) = exp (2πit)`, as a complex number. -/
def e (t : ℝ) : ℂ := Real.fourierChar t

/-- The correlation `|E (-1)^P(x) e(θ|x|)|` of `P` with the wave of frequency `θ`. Counting modulo 3 is `θ = 1 / 3`. -/
def correlation [DecidableEq ι] (P : (ι → Bool) → ZMod 2) (θ : ℝ) : ℝ := ‖𝔼 x, (-1) ^ (P x).val * e (θ * weight x)‖

/-- The best correlation with counting modulo 3 among the polynomials modulo 2 of degree at most `d` on `n` bits.
(The supremum is over a finite set that is not empty.) -/
def bestCorrelation (n d : ℕ) : ℝ := ⨆ P : {P : (Fin n → Bool) → ZMod 2 // HasCubeDegreeLE P d}, correlation P.1 (1 / 3)

/-- The correlation of `P` with the test whether the weight is `r` modulo 3. The test has the values `1` and `-1 / 2`, which
add up to zero over the three remainders. -/
def testCorrelation [DecidableEq ι] (P : (ι → Bool) → ZMod 2) (r : ℕ) : ℝ :=
  |𝔼 x, (-1) ^ (P x).val * if weight x ≡ r [MOD 3] then 1 else -1 / 2|

/-- The distance from `θ` to the nearest multiple of `1 / D`. -/
def mismatch (D : ℕ) (θ : ℝ) : ℝ := Metric.infDist θ (AddSubgroup.zmultiples (1 / D : ℝ))

/-! ## The first digit out of reach (Section 2) -/

/-- The elementary symmetric polynomial `σ_D` modulo 2: the sum of all the monomials of degree `D`. -/
def sigma (D : ℕ) (x : ι → Bool) : ZMod 2 := (MvPolynomial.esymm ι (ZMod 2) D).eval (cubePoint x)

/-- The integers are cut into stripes of `D` consecutive values, which are white and blue in turn, and the stripe
`(n - D) / 2 < w ≤ (n + D) / 2` is white. So `w` is blue if it is an odd number of stripes away from that one. -/
def Blue (n D w : ℕ) : Prop := ∃ k : ℤ, Odd k ∧ (n - D : ℤ) < 2 * (w - k * D) ∧ 2 * (w - k * D) ≤ (n + D : ℤ)

/-! ## The quantity `r(f)` (Section 5) -/

variable (K : Type) [Field K]

variable (ι) in
/-- `V_j`: the functions of degree at most `j`. It is zero for `j < 0`. -/
def V (j : ℤ) : Submodule K ((ι → Bool) → K) := if j < 0 then ⊥ else lowDegreeIn cubePoint j.toNat

/-- `G_j = V_j + f V_{j-D}`: the functions of degree at most `j`, once we declare that `f` has degree `D`. -/
def G (D : ℕ) (f : (ι → Bool) → Bool) (j : ℤ) : Submodule K ((ι → Bool) → K) :=
  V ι K j ⊔ (V ι K (j - D)).map (LinearMap.mulLeft K fun x => bit (f x))

/-- `r(f) = max_t (dim G_t - dim V_t) / 2^B` on a block of `B` bits: the share of new functions of low degree that
this declaration creates. (Only finitely many values occur, so the supremum is a maximum.) -/
def gain (D : ℕ) (f : (ι → Bool) → Bool) : ℝ :=
  ⨆ t : ℤ, (finrank K (G K D f t) - finrank K (V ι K t) : ℝ) / 2 ^ Fintype.card ι

end ModThree
