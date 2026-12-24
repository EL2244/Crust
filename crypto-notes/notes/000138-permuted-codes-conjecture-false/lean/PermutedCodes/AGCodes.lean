import Mathlib
import Shared.Algebra.Codes.Defs

/-!
# Algebraic-geometry codes and their binary images

Definition 6.1 of the paper. Function fields, valuations and residue fields are Mathlib's. Places, divisors and Riemann–Roch
spaces are as in Chapter 1 of Stichtenoth, *Algebraic Function Fields and Codes*. We do not ask that `K` be the full constant
field, which follows from the existence of a rational place.

The conjectures, and the statements that they are false, use none of this.
-/

noncomputable section

namespace PermutedCodes

section Places

open WithZero Valuation.IsTrivialOn

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- A place, or point of the curve, given by its normalized discrete valuation. Valuations are multiplicative: a function
with a zero of order `n` has valuation `exp (-n)`, and one with a pole of order `n` has valuation `exp n`. -/
@[ext] structure Place where
  valuation : Valuation F ℤᵐ⁰
  [isTrivialOn : valuation.IsTrivialOn K]
  surjective : Function.Surjective valuation

attribute [instance] Place.isTrivialOn

/-- A divisor is a formal integer combination of places. -/
abbrev Divisor := Place K F →₀ ℤ

variable {K F} (P : Place K F)

/-- The functions that vanish to order at least `n` at `P`. A negative `n` allows a pole. -/
def Place.atLeast (n : ℤ) : Submodule K F where
  __ := P.valuation.leAddSubgroup (exp (-n))
  smul_mem' a f hf := by simpa [Algebra.smul_def] using mul_le_of_le_one_of_le (valuation_algebraMap_le_one P.valuation a) hf

/-- `f(P) = a`. -/
def Place.HasValue (f : F) (a : K) : Prop := f - algebraMap K F a ∈ P.atLeast 1

/-- The local ring of the functions without a pole at `P`. -/
def Place.ring : ValuationSubring F := P.valuation.valuationSubring

instance : Algebra K P.ring := ((algebraMap K F).codRestrict P.ring (valuation_algebraMap_le_one P.valuation)).toAlgebra

/-- The degree of a place is the dimension of its residue field. -/
def Place.degree : ℕ := Module.finrank K (IsLocalRing.ResidueField P.ring)

/-- The degree `∑ G(P) deg P` of a divisor `G`. -/
def deg : Divisor K F →+ ℤ := Finsupp.weight fun P : Place K F => (P.degree : ℤ)

/-- The Riemann–Roch space `L(G)`: the functions whose poles are bounded by `G`. -/
def riemannRoch (G : Divisor K F) : Submodule K F := ⨅ P : Place K F, P.atLeast (-G P)

end Places

/-- The data of an evaluation code of length `N`: a function field, which is a finite extension of `K(x)`, with `N` distinct
rational places, and a divisor whose support contains none of them. -/
structure Curve (K : Type) [Field K] (N : ℕ) where
  F : Type
  [field : Field F]
  [constants : Algebra K F]
  [rationalFunctions : Algebra (RatFunc K) F]
  [isScalarTower : IsScalarTower K (RatFunc K) F]
  [functionField : FunctionField K F]
  P : Fin N → Place K F
  distinct : Function.Injective P
  rational : ∀ i, (P i).degree = 1
  G : Divisor K F
  disjoint : ∀ i, G (P i) = 0

attribute [instance] Curve.field Curve.constants Curve.rationalFunctions Curve.isScalarTower Curve.functionField

variable {K : Type} [Field K] {N b : ℕ}

/-- The evaluation code: the words `(f(P₁), …, f(P_N))` for `f ∈ L(G)`. -/
def Curve.code (X : Curve K N) : Set (Fin N → K) := {c | ∃ f ∈ riemannRoch X.G, ∀ i, (X.P i).HasValue f (c i)}

/-- **Definition 6.1.** A `(q, κ)`-AG code is a linear subcode of an evaluation code with `deg G ≤ κ N`. -/
def IsAGCode (κ : ℝ) (C : LinearCode K (Fin N)) : Prop :=
  ∃ X : Curve K N, deg X.G ≤ κ * N ∧ (C : Set (Fin N → K)) ⊆ X.code

variable [Algebra (ZMod 2) K]

/-- Writes the `i`-th symbol of a word as `b` bits, its coordinates in the basis `B i`. -/
def toBits (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) : (Fin N → K) →ₗ[ZMod 2] (Fin (N * b) → ZMod 2) :=
  .pi fun p => (B p.divNat).coord p.modNat ∘ₗ .proj p.divNat

/-- The binary image of a code over the field with `2 ^ b` elements. The basis may depend on the position. -/
def binaryImage (B : Fin N → Module.Basis (Fin b) (ZMod 2) K) (C : LinearCode K (Fin N)) :
    LinearCode (ZMod 2) (Fin (N * b)) :=
  (C.restrictScalars (ZMod 2)).map (toBits B)

end PermutedCodes
