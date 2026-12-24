import OrDegree.Facts
import OrDegree.Background.Projection
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Fourier.Polynomial

/-!
# Lemma 4.1: a support reveals little more than its share

The values on `B = supp Q` of a polynomial `q` of degree `j` are recorded in the product `Q q`, which has degree `j + k`
and lives on `B`. Polynomials of that degree are spread evenly over the cube, so those that live on `B` make up at most a
fraction `μ B` of their dimension.
-/

noncomputable section

namespace OrDegree

open Finset Module

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k j : ℕ} {B : Set (ι → Bool)}

variable (ι) in
/-- The space `𝒫ⱼ` of real functions of degree at most `j`. -/
abbrev 𝓟 (j : ℕ) : Submodule ℝ ((ι → Bool) → ℝ) := lowDegreeIn cubePoint j

variable (ι) in
/-- The number `Nⱼ` of monomials of degree at most `j`. -/
def numMonomials (j : ℕ) : ℕ := #{S : Finset ι | #S ≤ j}

theorem finrank_𝓟 (j : ℕ) : finrank ℝ (𝓟 ι j) = numMonomials ι j := by
  rw [finrank_lowDegreeIn_cubePoint, numMonomials,
    card_eq_sum_card_fiberwise (f := card) (t := range (j + 1)) fun S => by simp [Nat.lt_succ_iff]]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext S
  simp only [mem_powersetCard, subset_univ, mem_filter, mem_univ, true_and, mem_range] at hi ⊢
  omega

/-- Keep only the values on `B`. -/
def valuesOn (B : Set (ι → Bool)) : ((ι → Bool) → ℝ) →ₗ[ℝ] B → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val

omit [Fintype ι] [DecidableEq ι] in
theorem mem_ker_valuesOn {q : (ι → Bool) → ℝ} : q ∈ LinearMap.ker (valuesOn B) ↔ ∀ x ∈ B, q x = 0 := by
  simp [valuesOn, funext_iff]

/-- The affine Hilbert function `hⱼ` of `B`: the number of degrees of freedom of a polynomial of degree `j` that its values
on `B` determine. -/
def hilbert (B : Set (ι → Bool)) (j : ℕ) : ℕ := finrank ℝ ((𝓟 ι j).map (valuesOn B))

/-- A polynomial of degree `j` has at most a fraction `Nⱼ / 2ⁿ` of its squared length on any one point. -/
theorem sq_apply_le_of_degree {q : (ι → Bool) → ℝ} (hq : HasCubeDegreeLE q j) (x : ι → Bool) :
    q x ^ 2 ≤ numMonomials ι j / Fintype.card (ι → Bool) * ∑ y, q y ^ 2 := by
  have low := Cube.degreeLE_iff_hasCubeDegreeLE.2 hq
  calc q x ^ 2 = (∑ S with #S ≤ j, Cube.coeff q S * Cube.chi S x) ^ 2 := by
        rw [sum_filter_of_ne fun S _ ne => not_lt.1 fun h => ne (by rw [low S h, zero_mul]), Cube.sum_coeff_mul_chi]
    _ ≤ (∑ S with #S ≤ j, Cube.coeff q S ^ 2) * ∑ S with #S ≤ j, Cube.chi S x ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((unif (ι → Bool)).ex fun y => q y ^ 2) * numMonomials ι j := by
        simp only [Cube.chi_sq, sum_const, nsmul_one]
        exact mul_le_mul_of_nonneg_right (Cube.sum_coeff_sq_le q _) (Nat.cast_nonneg _)
    _ = _ := by
        rw [ex_unif]
        ring

/-- **Lemma 4.1.** For a support of degree `k`, `hⱼ ≤ μ(B) N_{j+k}`. -/
theorem hilbert_le (hB : IsSupport k B) (j : ℕ) : hilbert B j ≤ μ B * numMonomials ι (j + k) := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := hB
  -- The product `Q q` is zero exactly when `q` vanishes on `B`, so `Q 𝒫ⱼ` has dimension `hⱼ`.
  let timesQ : ((ι → Bool) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι → Bool) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ Q
  have ker : LinearMap.ker (valuesOn (Function.support Q)) = LinearMap.ker timesQ := by
    ext q
    rw [mem_ker_valuesOn]
    simp [timesQ, funext_iff, or_iff_not_imp_left]
  have dim : hilbert (Function.support Q) j = finrank ℝ ((𝓟 ι j).map timesQ) := by
    have h := (𝓟 ι j).finrank_map_add_finrank_inf_ker (valuesOn (Function.support Q))
    rw [ker, ← (𝓟 ι j).finrank_map_add_finrank_inf_ker timesQ] at h
    exact Nat.add_right_cancel h
  calc (hilbert (Function.support Q) j : ℝ)
      ≤ ∑ x, (if x ∈ Function.support Q then 1 else 0) * (numMonomials ι (j + k) / Fintype.card (ι → Bool) : ℝ) := by
        rw [dim]
        refine finrank_le_sum _ _ (fun x => by positivity) ?_
        rintro _ ⟨q, hq, rfl⟩ x
        by_cases hx : Q x = 0
        · simp [timesQ, hx]
        · rw [ite_eq_left (Function.mem_support.2 hx), one_mul, add_comm, EuclideanSpace.real_norm_sq_eq]
          exact sq_apply_le_of_degree (hQ.mul hq) x
    _ = _ := by
        rw [μ, Law.pr_eq, ex_unif, ← sum_mul]
        ring

end OrDegree
