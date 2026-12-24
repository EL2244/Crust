import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.PolyTime
import Shared.Probability.Extractors.Definitions
import Shared.Probability.Fourier.Definitions

/-!
# Definitions

The first section is all that the main theorems use. The other two define the rank `ρ` and the polynomial `P`, about
which the paper has theorems of their own.

From the shared library: a `Law` is a probability distribution, `law f` is the distribution of `f` at a uniform
argument, `Close ε` means within statistical distance `ε`, and `PolyTime` is polynomial time on a Turing machine.
-/

noncomputable section

namespace AffineExtractors

open Finset Module

scoped notation "𝔽₂" => ZMod 2

/-- The vector space of strings of `n` bits. -/
abbrev BitString (n : ℕ) : Type := Fin n → 𝔽₂

variable {n m : ℕ}

/-! ## Affine extractors -/

/-- The uniform distribution on the affine subspace `x₀ + U`. Its dimension is that of `U`. -/
def affineSource (x₀ : BitString n) (U : Submodule 𝔽₂ (BitString n)) : Law (BitString n) :=
  law fun u : U => x₀ + u.val

/-- Definition 1.1: on every affine source of dimension at least `k`, the output is `ε`-close to uniform. -/
def IsAffineExtractor (k : ℕ) (ε : ℝ) (AExt : BitString n → BitString m) : Prop :=
  ∀ (x₀ : BitString n) (U : Submodule 𝔽₂ (BitString n)), k ≤ finrank 𝔽₂ U →
    Close ε ((affineSource x₀ U).map AExt) (unif (BitString m))

/-- Definition 8.4: the output at `x` is close to uniform even given the output at `x + d`, for every `d ≠ 0`. -/
def IsDirectionalExtractor (k : ℕ) (ε : ℝ) (AExt : BitString n → BitString m) : Prop :=
  ∀ (x₀ : BitString n) (U : Submodule 𝔽₂ (BitString n)), k ≤ finrank 𝔽₂ U →
    ∀ d ≠ 0, (affineSource x₀ U).UniformGiven AExt (fun x => AExt (x + d)) ε

/-- A family of maps is explicit if one Turing machine computes all of them in polynomial time, given the length `n`,
the other parameters and the input. The parameters are numbers, written in unary, and are at most `n` wherever a
theorem makes a claim. -/
def Explicit {Param : Type} [Complexity.Coded Param] {m : ℕ → Param → ℕ}
    (AExt : ∀ n p, BitString n → BitString (m n p)) : Prop :=
  Complexity.PolyTime fun a : Σ n, Param × BitString n => AExt a.1 a.2.1 a.2.2

/-! ## Bias and the rank `ρ` -/

/-- The bias of `f` on the source `X`: the absolute value of the mean of `(-1) ^ f`. -/
def bias {α : Type*} (X : Law α) (f : α → 𝔽₂) : ℝ := |X.ex fun x => bitSign (f x)|

/-- On the source `X`, the function `f` has bias at most `ε` whatever polynomial of degree at most `d` is added to it.
The paper is organized around this property. -/
def Uncorrelated (X : Law (BitString n)) (d : ℕ) (ε : ℝ) (f : BitString n → 𝔽₂) : Prop :=
  ∀ h : BitString n → 𝔽₂, HasDegreeLE h d → bias X (fun x => f x + h x) ≤ ε

section Rank

variable (σ 𝕃 : Type) [Field 𝕃]

/-- The ideal that the squares of the variables generate. -/
def squares : Ideal (MvPolynomial σ 𝕃) := Ideal.span (Set.range fun i : σ => MvPolynomial.X i ^ 2)

/-- Polynomials under the rule `y² = 0`. In characteristic 2 this is the exterior algebra. -/
abbrev Exterior : Type := MvPolynomial σ 𝕃 ⧸ squares σ 𝕃

variable {σ 𝕃}

/-- Definition 7.1: the rank of multiplication by `P` under the rule `y² = 0`, divided by the dimension. -/
def ρ [Fintype σ] (P : MvPolynomial σ 𝕃) : ℝ :=
  finrank 𝕃 (LinearMap.range (LinearMap.mulLeft 𝕃 (Ideal.Quotient.mk (squares σ 𝕃) P))) / 2 ^ Fintype.card σ

end Rank

/-! ## The polynomial

All divisions round down. -/

section Formula

variable {A : Type*} [CommSemiring A]

/-- `ℓ(R)`, the number of variables of `Ψ R`. -/
def leaves (R : ℕ) : ℕ := if R ≤ 1 then 1 else 5 * (leaves ((R + 1) / 2) + leaves (R / 2))

/-- Definition 7.6: the formula of degree `R` that reads `y 0`, `y 1`, … once each, from left to right. For `R ≥ 2` it
is a sum of five products of two such formulas, of degrees `⌈R/2⌉` and `⌊R/2⌋`. -/
def Ψ (R : ℕ) (y : ℕ → A) : A :=
  if R ≤ 1 then y 0 else
    let a := leaves ((R + 1) / 2)
    let b := leaves (R / 2)
    ∑ i ∈ range 5, Ψ ((R + 1) / 2) (fun e => y ((a + b) * i + e)) * Ψ (R / 2) fun e => y ((a + b) * i + a + e)

/-- `b(e)`, the class of variable `e` of `Ψ R`. Every monomial has one variable of each class `0, …, R - 1`. -/
def classOf (R e : ℕ) : ℕ :=
  if R ≤ 1 then 0 else
    let a := leaves ((R + 1) / 2)
    let r := e % (a + leaves (R / 2))
    if r < a then classOf ((R + 1) / 2) r else (R + 1) / 2 + classOf (R / 2) (r - a)

/-- The inner product `Q_e` of (8.1): `3T` alternatives for variable `e` of the formula, each with its own switch. -/
def alternatives (T R g : ℕ) (y : ℕ → A) (e : ℕ) : A :=
  ∑ c ∈ Ico (3 * T * e) (3 * T * (e + 1)), y (4 * g + c) * y ((5 + classOf R e) * g + c)

/-- The pattern, a form of degree `2R + 3` whose blocks of variables are `g` apart. -/
def Φ (T R g : ℕ) (y : ℕ → A) : A := y 0 * y 1 * y 3 * Ψ R (alternatives T R g y)

/-- Construction 8.1: the pattern, evaluated at the conjugates `x, x², x⁴, …` of `x`. -/
def P (n T R : ℕ) (x : A) : A := Φ T R (n / (R + 12)) fun i => x ^ 2 ^ i

end Formula

/-- `s`, the number of rotations of the pattern that survive on the slice. -/
def copies (n T R : ℕ) : ℕ := n / (R + 12) / (3 * T * leaves R)

/-- The conditions on the parameters in Construction 8.1 and Theorem 8.2. -/
structure Admissible (n T R : ℕ) : Prop where
  three_le : 3 ≤ T
  le_degree : 7 * T * (T + 1) ≤ R
  no_small_factor : ∀ p, p.Prime → p ∣ n → T < p

/-- A field with `2 ^ n` elements, identified with the strings of `n` bits by any basis. -/
structure BinaryField (n : ℕ) where
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra 𝔽₂ carrier]
  ofBits : BitString n ≃ₗ[𝔽₂] carrier

namespace BinaryField

attribute [instance] field algebra

instance : CoeSort (BinaryField n) Type := ⟨carrier⟩

instance (𝕃 : BinaryField n) : Fintype 𝕃 := .ofEquiv _ 𝕃.ofBits.toEquiv

/-- The bit `Tr(α P(x))`. -/
def traceP (𝕃 : BinaryField n) (T R : ℕ) (α : 𝕃) (x : BitString n) : 𝔽₂ :=
  Algebra.trace 𝔽₂ 𝕃 (α * P n T R (𝕃.ofBits x))

/-- The `n` coordinates of `P(x)`. -/
def bitsP (𝕃 : BinaryField n) (T R : ℕ) (x : BitString n) : BitString n := 𝕃.ofBits.symm (P n T R (𝕃.ofBits x))

end BinaryField

end AffineExtractors
