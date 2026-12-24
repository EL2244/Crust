import DualDistance.Background.SquareField
import Shared.Algebra.MvPolynomial.Basic

/-!
# Truncated series and their top coefficient

Only the coefficient of `μ(x) = (x₁ ⋯ x_ℓ) ^ (P - 1)` is ever taken, so in place of power series we compute modulo
`x₁ ^ P, …, x_ℓ ^ P`. The paper shows that this coefficient does not depend on the coordinates. We need less: in the
coordinates `x = ξ d + ζ`, the only monomials that it sees contain `ξ ^ (P - 1)`.
-/

noncomputable section
namespace DualDistance
open Finset MvPolynomial SquareField

/-- Polynomials in the variables `xᵢ`, modulo their `P`th powers. -/
def Jet (F ι : Type) [Field F] (P : ℕ) : Type :=
  MvPolynomial ι F ⧸ Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι F) ^ P)

namespace Jet
variable {F ι : Type} [Field F] {P : ℕ}

instance : CommRing (Jet F ι P) := inferInstanceAs (CommRing (_ ⧸ _))
instance : Algebra F (Jet F ι P) := inferInstanceAs (Algebra F (MvPolynomial ι F ⧸ (_ : Ideal _)))

/-- The class of a polynomial. -/
def cut : MvPolynomial ι F →ₐ[F] Jet F ι P := Ideal.Quotient.mkₐ F _

variable (F P) in
/-- The variables. -/
def x (i : ι) : Jet F ι P := cut (X i)

theorem x_pow (i : ι) : x F P i ^ P = 0 :=
  (map_pow cut _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))

variable [Fintype ι]

/-- The monomial `μ(y) = (y₁ ⋯ y_ℓ) ^ (P - 1)`. -/
def μ {R : Type} [CommRing R] (P : ℕ) (y : ι → R) : R := ∏ i, y i ^ (P - 1)

/-- The two properties of the coefficient of `μ` that we use. -/
structure IsTop (top : Jet F ι P →ₗ[F] F) : Prop where
  mul_μ : ∀ p, top (cut (p * μ P X)) = eval 0 p
  low : ∀ p, totalDegree p < Fintype.card ι * (P - 1) → top (cut p) = 0

variable (F ι) in
theorem exists_isTop (hP : 0 < P) : ∃ top : Jet F ι P →ₗ[F] F, IsTop top := by
  classical
  let s : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => P - 1
  have s_apply (i) : s i = P - 1 := rfl
  let I : Ideal (MvPolynomial ι F) := .span (.range fun i => X i ^ P)
  have vanishes : I.restrictScalars F ≤ LinearMap.ker (lcoeff F s) := fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp
    refine (coeff_sum ..).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right (by rw [Finsupp.single_le_iff, s_apply]; omega)]
  obtain ⟨top, same⟩ : ∃ top : Jet F ι P →ₗ[F] F, ∀ p, top (cut p) = p.coeff s :=
    ⟨Submodule.liftQ _ _ vanishes ∘ₗ (Submodule.Quotient.restrictScalarsEquiv F I).symm.toLinearMap, fun _ => rfl⟩
  refine ⟨top, fun p => (same _).trans ?_, fun p hp => (same p).trans ?_⟩
  · have : μ P X = monomial s (1 : F) := by simp [μ, monomial_eq, Finsupp.prod_fintype, s_apply]
    simpa [this, constantCoeff_eq] using coeff_mul_monomial 0 s 1 p
  · refine coeff_eq_zero_of_totalDegree_lt (hp.trans_eq ?_)
    rw [sum_subset (subset_univ _) fun i _ => Finsupp.notMem_support_iff.1]
    simp [s_apply]

/-- In coordinates `x = ξ d + ζ`, a nonzero monomial in `ζ` has degree at most `(ℓ - 1)(P - 1)`, so it must be
multiplied by `ξ ^ (P - 1)` to reach the degree of `μ`. -/
theorem IsTop.exists_coordinates {r k : ℕ} [Fintype F] [SquareField F r] {top : Jet F ι P →ₗ[F] F} (h : IsTop top)
    (hP : P = (r ^ 2) ^ k) {d : ι → F} (hd : d ≠ 0) :
    ∃ (ξ : Jet F ι P) (ζ : ι → Jet F ι P), (∀ i, x F P i = ξ * algebraMap F _ (d i) + ζ i) ∧ ξ ^ P = 0 ∧
      ∀ m : ι → ℕ, ∏ i, ζ i ^ m i ≠ 0 → ∑ i, m i + (P - 1) ≤ Fintype.card ι * (P - 1) ∧
        ∀ s, s + 1 < P → top (ξ ^ s * ∏ i, ζ i ^ m i) = 0 := by
  classical
  obtain ⟨i₀, (hi₀ : d i₀ ≠ 0)⟩ := Function.ne_iff.1 hd
  let ξ : MvPolynomial ι F := (d i₀)⁻¹ • X i₀
  let ζ (i : ι) : MvPolynomial ι F := X i + -d i • ξ
  have ξ_linear : totalDegree ξ ≤ 1 := (totalDegree_smul_le ..).trans (totalDegree_X_le _)
  have ζ_linear (i) : totalDegree (ζ i) ≤ 1 :=
    (totalDegree_add ..).trans (max_le (totalDegree_X_le _) ((totalDegree_smul_le ..).trans ξ_linear))
  have ξ_pow : (cut ξ : Jet F ι P) ^ P = 0 := by rw [map_smul, smul_pow, ← x, x_pow, smul_zero]
  have ζ_pow (i) : (cut (ζ i) : Jet F ι P) ^ P = 0 := by
    have additive := add_pow_pow F (x F P i) (-d i • cut ξ) (2 * k)
    rwa [pow_mul, ← hP, smul_pow, ξ_pow, x_pow, smul_zero, add_zero, ← map_smul, x, ← map_add] at additive
  refine ⟨cut ξ, fun i => cut (ζ i), fun i => ?_, ξ_pow, fun m ne => ?_⟩
  · simp only [ζ, x, map_add, Algebra.smul_def (-d i), map_mul, AlgHom.commutes, map_neg]
    ring
  have factor (i) : (cut (ζ i) : Jet F ι P) ^ m i ≠ 0 := fun zero => ne (prod_eq_zero (mem_univ i) zero)
  have degree : ∑ i, m i + (P - 1) ≤ Fintype.card ι * (P - 1) := calc
    _ = ∑ i, (m i + if i = i₀ then P - 1 else 0) := by simp [sum_add_distrib]
    _ ≤ ∑ _i : ι, (P - 1) := sum_le_sum fun i _ => by
      have small : m i < P := lt_of_not_ge fun le => factor i (pow_eq_zero_of_le le (ζ_pow i))
      split_ifs with hi
      · have : m i = 0 := by_contra fun pos =>
          factor i (by rw [show ζ i = 0 by simp [ζ, ξ, hi, hi₀], map_zero, zero_pow pos])
        omega
      · omega
    _ = _ := by simp
  refine ⟨degree, fun s hs => ?_⟩
  simp only [← map_pow, ← map_prod, ← map_mul]
  have first : totalDegree (ξ ^ s) ≤ s := (totalDegree_pow ..).trans (mul_le_of_le_one_right' ξ_linear)
  have second : totalDegree (∏ i, ζ i ^ m i) ≤ ∑ i, m i := (totalDegree_finsetProd ..).trans <|
    sum_le_sum fun i _ => (totalDegree_pow ..).trans (mul_le_of_le_one_right' (ζ_linear i))
  exact h.low _ ((totalDegree_mul ..).trans_lt (by omega))

end Jet
end DualDistance
