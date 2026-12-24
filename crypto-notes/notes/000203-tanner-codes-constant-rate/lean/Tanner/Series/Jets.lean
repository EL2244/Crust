import Mathlib

/-!
# Power series to a finite precision

The *jet* of order `P` of a power series is what remains when the monomials with an exponent of `P` or more are
discarded. We compare series with polynomials through their jets, because a polynomial can always be translated.
-/

noncomputable section

namespace Tanner
open Finset

variable {F : Type} [Field F] {s : ℕ}

/-- A polynomial, as a power series. -/
def toSeries : MvPolynomial (Fin s) F →ₐ[F] MvPowerSeries (Fin s) F := MvPolynomial.coeToMvPowerSeries.algHom F

@[simp] theorem coeff_toSeries (p : MvPolynomial (Fin s) F) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (toSeries p) = p.coeff m := by
  simp [toSeries]

open MvPowerSeries

variable (F s) in
/-- The series in which every monomial has an exponent of `P` or more. -/
def highTerms (P : ℕ) : Ideal (MvPowerSeries (Fin s) F) where
  carrier := {ψ | ∀ m : Fin s →₀ ℕ, (∀ j, m j < P) → coeff m ψ = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' m hm := by rw [map_add, h m hm, h' m hm, add_zero]
  smul_mem' φ ψ h m hm := by
    rw [smul_eq_mul, coeff_mul]
    refine sum_eq_zero fun x hx => mul_eq_zero_of_right _ (h _ fun j => ?_)
    have := hm j
    rw [← mem_antidiagonal.1 hx, Finsupp.add_apply] at this
    omega

/-- The jet of order `P`. -/
def jet (P : ℕ) : MvPowerSeries (Fin s) F →ₐ[F] MvPowerSeries (Fin s) F ⧸ highTerms F s P := Ideal.Quotient.mkₐ F _

variable {P : ℕ} {ψ ψ' : MvPowerSeries (Fin s) F}

theorem jet_eq_iff : jet P ψ = jet P ψ' ↔ ∀ m : Fin s →₀ ℕ, (∀ j, m j < P) → coeff m ψ = coeff m ψ' :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem ψ ψ').trans <| forall₂_congr fun m _ => by rw [map_sub, sub_eq_zero]

theorem jet_X_pow (j : Fin s) : jet P (toSeries (.X j : MvPolynomial (Fin s) F)) ^ P = 0 := by
  rw [← map_pow, ← map_pow, ← map_zero (jet P), jet_eq_iff]
  intro m hm
  rw [coeff_toSeries, MvPolynomial.coeff_X_pow, ite_eq_right, coeff_zero]
  rintro rfl
  simpa using hm j

end Tanner
