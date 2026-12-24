import Shared.Quantum.Operators

/-! # Gram matrices

A family of vectors is determined up to a unitary by its inner products. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open WithLp (toLp)
variable {K ι κ : Type} [Fintype ι] [Fintype κ]

/-- The inner products of a family of vectors. -/
def gram (φ : K → Ket ι) (k l : K) : ℂ := braket (φ k) (φ l)

/-- It is the Gram matrix of these vectors in Euclidean space. -/
theorem of_gram (φ : K → Ket ι) : of (gram φ) = Matrix.gram ℂ fun k => toLp 2 (φ k) :=
  Matrix.ext fun _ _ => dotProduct_comm _ _

theorem braket_eq_sum_fst (φ ψ : Ket (ι × κ)) : braket φ ψ = ∑ i, braket (fun k => φ (i, k)) fun k => ψ (i, k) :=
  Fintype.sum_prod_type _

theorem braket_eq_sum_snd (φ ψ : Ket (ι × κ)) : braket φ ψ = ∑ k, braket (fun i => φ (i, k)) fun i => ψ (i, k) :=
  (Fintype.sum_prod_type _).trans sum_comm

variable [DecidableEq ι]

/-- Two families with the same inner products differ by a unitary. -/
theorem exists_unitary_of_gram_eq {φ ψ : K → Ket ι} (h : gram φ = gram ψ) : ∃ U : Op ι, IsUnitary U ∧ ∀ k, U *ᵥ φ k = ψ k := by
  -- Corresponding combinations of the two families have the same length.
  let comb (χ : K → Ket ι) : (K →₀ ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι := Finsupp.linearCombination ℂ fun k => toLp 2 (χ k)
  have same (c : K →₀ ℂ) : ‖comb ψ c‖ = ‖comb φ c‖ := by
    have (k l : K) : inner ℂ (toLp 2 (ψ k)) (toLp 2 (ψ l)) = inner ℂ (toLp 2 (φ k)) (toLp 2 (φ l)) :=
      (braket_eq_inner _ _).symm.trans ((congrFun₂ h k l).symm.trans (braket_eq_inner _ _))
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), comb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, this]
  -- So there is an isometry on the span of the first family, and it extends to the whole space.
  obtain ⟨s, hs⟩ := (comb φ).rangeRestrict.exists_rightInverse_of_surjective (comb φ).range_rangeRestrict
  have back (v) : comb φ (s v) = v.1 := congrArg Subtype.val (LinearMap.congr_fun hs v)
  let L : LinearMap.range (comb φ) →ₗᵢ[ℂ] EuclideanSpace ℂ ι := ⟨comb ψ ∘ₗ s, fun v => (same _).trans (congrArg _ (back v))⟩
  have moves (c : K →₀ ℂ) : L.extend (comb φ c) = comb ψ c := (L.extend_apply ⟨_, c, rfl⟩).trans <| by
    show comb ψ (s _) = _
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, same, map_sub, back, sub_self, norm_zero]
  obtain ⟨U, hU⟩ := toEuclideanLin.surjective L.extend.toLinearMap
  have act (χ : Ket ι) : toLp 2 (U *ᵥ χ) = L.extend (toLp 2 χ) := LinearMap.congr_fun hU (toLp 2 χ)
  refine ⟨U, isIsometry_of_normSq fun χ => ?_, fun k => WithLp.toLp_injective 2 ((act _).trans ?_)⟩
  · rw [← norm₂_sq, ← norm₂_sq, norm₂_eq_norm, norm₂_eq_norm, act, LinearIsometry.norm_map]
  · simpa [comb] using moves (Finsupp.single k 1)

end Shared.Quantum
