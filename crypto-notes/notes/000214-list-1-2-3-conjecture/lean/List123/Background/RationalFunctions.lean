import List123.Background.Polynomials
import Shared.Algebra.FractionRing
import Shared.Algebra.MvPolynomial.Derivative

/-!
# Rational functions and their derivatives

The field `K(y)` is a module over the ring `K[ξ]` of differential operators with constant coefficients. So `P • g` always
means the operator `P` applied to the function `g`, and `ξ v • g` is the derivative of `g` in the direction `v`.
-/

noncomputable section

open Finset MvPolynomial

namespace List123

/-- The field `K(y)` of rational functions in the variables `σ`. It has a name of its own so that polynomials can act on it
by differentiation, and not by multiplication. -/
def RatFun (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)
deriving Field, Algebra K

/-- The ring `K[ξ]` of differential operators with constant coefficients. -/
abbrev DiffOp (σ K : Type*) [Field K] := MvPolynomial σ K

variable {σ K : Type*} [Field K]

/-- A polynomial, as a rational function. -/
def ofPoly : MvPolynomial σ K →ₐ[K] RatFun σ K := IsScalarTower.toAlgHom K _ (FractionRing (MvPolynomial σ K))

theorem ofPoly_eq_zero {p : MvPolynomial σ K} : ofPoly p = 0 ↔ p = 0 :=
  IsFractionRing.to_map_eq_zero_iff (K := FractionRing (MvPolynomial σ K))

/-! ## Partial derivatives -/

/-- A partial derivative extends from polynomials to their fractions. -/
theorem exists_partialDeriv (i : σ) :
    ∃ D : Derivation K (RatFun σ K) (RatFun σ K), ∀ p, D (ofPoly p) = ofPoly (pderiv i p) := by
  obtain ⟨D, hmul, hpoly⟩ : ∃ D : Module.End K (RatFun σ K),
      (∀ g h, D (g * h) = D g * h + g * D h) ∧ ∀ p, D (ofPoly p) = ofPoly (pderiv i p) :=
    FractionRing.exists_derivation (pderiv (R := K) i).toLinearMap fun _ _ => pderiv_mul
  exact ⟨.mk' D fun g h => by simp only [hmul, smul_eq_mul]; ring, hpoly⟩

/-- `∂ / ∂y_i`. -/
def partialDeriv (i : σ) : Derivation K (RatFun σ K) (RatFun σ K) := (exists_partialDeriv i).choose

@[simp] theorem partialDeriv_ofPoly (i : σ) (p : MvPolynomial σ K) : partialDeriv i (ofPoly p) = ofPoly (pderiv i p) :=
  (exists_partialDeriv i).choose_spec p

/-- Partial derivatives commute, because their commutator is a derivation that kills the polynomials. -/
theorem partialDeriv_comm (i k : σ) (g : RatFun σ K) :
    partialDeriv i (partialDeriv k g) = partialDeriv k (partialDeriv i g) := by
  obtain ⟨p, q, -, rfl⟩ : ∃ p q : MvPolynomial σ K, q ≠ 0 ∧ g = ofPoly p / ofPoly q := FractionRing.exists_eq_div g
  rw [← sub_eq_zero, ← Derivation.commutator_apply, Derivation.leibniz_div]
  simp [Derivation.commutator_apply, pderiv_comm i k]

/-! ## Differential operators -/

/-- The operator `P(∂)`, in which the variable `ξ_i` acts as `∂ / ∂y_i`. -/
def atPartial : DiffOp σ K →+* Module.End K (RatFun σ K) :=
  evalCommuting (algebraMap K _) (fun i => (partialDeriv i).toLinearMap) (fun i k => LinearMap.ext (partialDeriv_comm i k))
    fun a _ => Algebra.commutes a _

instance : Module (DiffOp σ K) (RatFun σ K) := Module.compHom _ atPartial

@[simp] theorem C_smul (a : K) (g : RatFun σ K) : (C a : DiffOp σ K) • g = a • g :=
  show atPartial (C a) g = _ by simp [atPartial]

theorem X_smul (i : σ) (g : RatFun σ K) : (X i : DiffOp σ K) • g = partialDeriv i g :=
  show atPartial (X i) g = _ by simp [atPartial]

instance : IsScalarTower K (DiffOp σ K) (RatFun σ K) := .of_algebraMap_smul C_smul

variable [Fintype σ]

/-- The derivative in the direction `v`. -/
abbrev ξ (v : σ → K) : DiffOp σ K := linear v

variable (v : σ → K) (g h : RatFun σ K)

theorem ξ_smul : ξ v • g = ∑ i, v i • partialDeriv i g := by simp only [linear_apply, sum_smul, smul_assoc, X_smul]

@[simp] theorem ξ_smul_one : ξ v • (1 : RatFun σ K) = 0 := by simp [ξ_smul]

theorem ξ_smul_mul : ξ v • (g * h) = ξ v • g * h + g * ξ v • h := by
  rw [add_comm, mul_comm (ξ v • g)]
  simp [ξ_smul, sum_add_distrib, mul_sum]

theorem ξ_smul_zpow (k : ℤ) : ξ v • g ^ k = k * (g ^ (k - 1) * ξ v • g) := by
  simp [ξ_smul, Derivation.leibniz_zpow, mul_sum]

theorem ξ_smul_linear (a : σ → K) : ξ v • ofPoly (linear a) = algebraMap K _ (a ⬝ᵥ v) := by
  classical
  have (i : σ) : pderiv i (linear a) = a i • 1 := by simp [linear_apply, Pi.single_apply]
  simp only [ξ_smul, partialDeriv_ofPoly, this, map_smul, map_one, dotProduct_comm a, Algebra.algebraMap_eq_smul_one]
  simp only [dotProduct, sum_smul, mul_smul]

end List123
