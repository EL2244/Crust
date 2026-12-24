import Froberg.Background.Forms
/-!
# Homogenization

The XL matrix of a system in degree D is the Macaulay matrix of the homogenized equations x₀^dᵢ gᵢ(x / x₀), which
are forms in one more variable.
-/
noncomputable section
namespace Froberg
open Submodule
open MvPolynomial
open PowerSeries (coeff)

variable {F : Type*} [Field F] {n D : ℕ}

/-- The form x₀^D g(x / x₀), for a polynomial g of degree at most `D`. -/
def homogenize (D : ℕ) : Poly F n →ₗ[F] Poly F (n + 1) :=
  ∑ k ∈ Finset.range (D + 1),
    LinearMap.mulLeft F (X 0 ^ (D - k) : Poly F (n + 1)) ∘ₗ (rename Fin.succ).toLinearMap ∘ₗ homogeneousComponent k

/-- Setting x₀ = 1. -/
def dehomogenize : Poly F (n + 1) →ₐ[F] Poly F n := aeval (Fin.cases 1 X)

theorem homogenize_apply (g : Poly F n) :
    homogenize D g = ∑ k ∈ Finset.range (D + 1), X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k g) :=
  LinearMap.sum_apply _ _ _

theorem homogenize_isHomogeneous (g : Poly F n) : IsHomogeneous (homogenize D g) D := by
  rw [homogenize_apply]
  refine .sum _ _ _ fun k hk => ?_
  have := (isHomogeneous_X_pow 0 (D - k)).mul
    ((homogeneousComponent_isHomogeneous k g).rename_isHomogeneous (f := Fin.succ))
  rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] at this

theorem dehomogenize_term (k : ℕ) (g : Poly F n) : dehomogenize (X 0 ^ k * rename Fin.succ g) = g := by
  rw [dehomogenize, map_mul, map_pow, aeval_X, aeval_rename, Fin.cases_zero, one_pow, one_mul]
  exact aeval_X_left_apply g

/-! The two maps are inverse to each other, between polynomials of degree at most `D` and forms of degree `D`. -/

theorem dehomogenize_homogenize {g : Poly F n} (hg : totalDegree g ≤ D) : dehomogenize (homogenize D g) = g := by
  simp only [homogenize_apply, map_sum, dehomogenize_term, sum_homogeneousComponent_of_le hg]

theorem forms_le_map_homogenize : Poly.forms F (n + 1) D ≤ (restrictTotalDegree (Fin n) F D).map (homogenize D) :=
  Poly.forms_le fun μ hμ => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hμ
    have tail : IsHomogeneous (∏ j : Fin n, X j ^ μ j.succ : Poly F n) (∑ j : Fin n, μ j.succ) :=
      .prod _ _ _ fun j _ => isHomogeneous_X_pow j _
    refine ⟨_, (mem_restrictTotalDegree ..).2 (tail.totalDegree_le.trans (by omega)), ?_⟩
    rw [homogenize_apply, Finset.sum_eq_single_of_mem (∑ j : Fin n, μ j.succ) (Finset.mem_range.2 (by omega))
      fun k _ ne => by rw [homogeneousComponent_of_mem tail, ite_eq_right ne, map_zero, mul_zero],
      homogeneousComponent_of_mem tail, ite_eq_left rfl, ← hμ, Nat.add_sub_cancel]
    simp only [monomial_eq, Finsupp.prod_pow, Fin.prod_univ_succ, map_one, one_mul, map_prod, map_pow, rename_X]

/-- Hence homogenization respects products. -/
theorem homogenize_mul {a b : ℕ} {p q : Poly F n} (hp : totalDegree p ≤ a) (hq : totalDegree q ≤ b) :
    homogenize (a + b) (p * q) = homogenize a p * homogenize b q := by
  obtain ⟨g, hg, h⟩ := forms_le_map_homogenize
    ((homogenize_isHomogeneous (D := a) p).mul (homogenize_isHomogeneous (D := b) q))
  have := congrArg dehomogenize h
  rw [map_mul, dehomogenize_homogenize hp, dehomogenize_homogenize hq,
    dehomogenize_homogenize ((mem_restrictTotalDegree ..).1 hg)] at this
  rw [← this, h]

/-- The homogenized equations leave no more in degree `D` than the rows of the XL matrix do. -/
theorem hilbertSeries_homogenize_le {m : ℕ} (g : Fin m → Poly F n) :
    coeff D (hilbertSeries (Poly.forms F (n + 1)) fun i => homogenize (totalDegree (g i)) (g i)) ≤
      dimModulo (restrictTotalDegree (Fin n) F D) (xlRows g D) := by
  rw [hilbertSeries, PowerSeries.coeff_mk, Nat.cast_le]
  refine dimModulo_le_of_map (homogenize D) (fun _ _ row => mem_comap.1 (span_le.2 ?_ row))
    fun E _ h => forms_le_map_homogenize.trans (map_le_iff_le_comap.2 h)
  rintro _ ⟨i, μ, fits, rfl⟩
  have degree : totalDegree (monomial μ (1 : F)) ≤ D - totalDegree (g i) :=
    (isHomogeneous_monomial 1 rfl).totalDegree_le.trans (by omega)
  have product := homogenize_mul degree (le_refl (totalDegree (g i)))
  rw [Nat.sub_add_cancel (by omega)] at product
  rw [SetLike.mem_coe, mem_comap, product, restrictScalars_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Froberg
