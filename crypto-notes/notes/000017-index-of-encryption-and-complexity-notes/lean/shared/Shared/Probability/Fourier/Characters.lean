import Shared.Probability.Definitions

/-!
# Characters and the Fourier transform on a finite abelian group

The Fourier transform is indexed by the characters of the group, Mathlib's `AddChar G ℂ`. On `(ℤ/q)ⁿ` these are the
`ZMod.stdAddChar.dot y`, which send `x` to `exp (2πi ⟨y, x⟩ / q)`. On `Fⁿ`, for a finite field `F`, they are the
`ψ.dot y`, where `ψ` is any one nontrivial character of `F`.
-/

noncomputable section

open ComplexConjugate

/-- The character `x ↦ ψ ⟨y, x⟩` of the vectors over a ring. -/
def AddChar.dot {R M ι : Type*} [CommMonoid M] [CommRing R] [Fintype ι] (ψ : AddChar R M) (y : ι → R) :
    AddChar (ι → R) M :=
  ⟨fun x => ψ (y ⬝ᵥ x), by simp, by simp [dotProduct_add, map_add_eq_mul]⟩

/-- The expectation of a complex function. -/
def Law.cex {α : Type*} (μ : Law α) (φ : α → ℂ) : ℂ := ⟨μ.ex fun a => (φ a).re, μ.ex fun a => (φ a).im⟩

variable {G : Type*} [AddCommGroup G]

/-- The characteristic function of a law, `E[ψ(x)]`. -/
def Law.charFun (μ : Law G) (ψ : AddChar G ℂ) : ℂ := μ.cex ψ

/-- The Fourier coefficient of `f` at the character `ψ`: the mean of `f(x)` times the conjugate of `ψ(x)`. -/
def AddChar.coeff [Fintype G] (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ := (∑ x, f x * conj (ψ x)) / Fintype.card G
