import MatchingSDP.Formulations.Basic

/-!
# Free variables do not help

A semidefinite program is often written with any number of free variables `w`, linear equations on them, and a *linear
matrix inequality*: an `r × r` matrix `A w` of affine functions must be psd. For a bounded set, this is no more general
than our definition. Two feasible points with the same matrix span a feasible line, whose image is bounded only if it is
a point. So the image of `w` can be read off from `A w`.
-/

namespace MatchingSDP

open Matrix

variable {W F : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup F] [Module ℝ F]

/-- An affine map on an affine subspace has an affine right inverse on its image. -/
theorem exists_section (A : W →ᵃ[ℝ] F) (L : AffineSubspace ℝ W) :
    ∃ σ : F →ᵃ[ℝ] W, ∀ w ∈ L, σ (A w) ∈ L ∧ A (σ (A w)) = A w := by
  obtain rfl | ⟨w₀, h₀⟩ := L.eq_bot_or_nonempty
  · exact ⟨0, fun _ h => h.elim⟩
  let f := A.linear ∘ₗ L.direction.subtype
  obtain ⟨g, inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  refine ⟨.mk' (fun y => (g (y -ᵥ A w₀) : W) +ᵥ w₀) (L.direction.subtype ∘ₗ g) (A w₀) (by simp),
    fun w hw => ⟨L.vadd_mem_of_mem_direction (g _).2 h₀, ?_⟩⟩
  have : A.linear (g (A.linear (w -ᵥ w₀))) = A.linear (w -ᵥ w₀) :=
    congrArg Subtype.val (LinearMap.congr_fun inverse (f.rangeRestrict ⟨_, L.vsub_mem_direction hw h₀⟩))
  rw [AffineMap.coe_mk', A.map_vadd, ← A.linearMap_vsub, this, A.linearMap_vsub, vsub_vadd]

variable {ι : Type} {K : Set (ι → ℝ)} {r : ℕ}

/-- A bounded set that is described by an `r × r` linear matrix inequality has a formulation of size `r`, however many
variables and equations the description has. -/
theorem hasFormulation_of_matrixInequality (L : AffineSubspace ℝ W) (A : W →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (ψ : W →ᵃ[ℝ] ι → ℝ) (bounded : ∀ i, ∃ b, ∀ x ∈ K, x i ≤ b) (hK : K = ψ '' {w ∈ L | (A w).PosSemidef}) :
    HasFormulation K r := by
  subst hK
  have determined {w w' : W} (hw : w ∈ L) (psd : (A w).PosSemidef) (hw' : w' ∈ L) (same : A w' = A w) : ψ w' = ψ w := by
    ext i
    obtain ⟨b, hb⟩ := bounded i
    have line (t : ℝ) : t * (ψ w' i - ψ w i) + ψ w i ≤ b := by
      have := hb _ ⟨_, ⟨AffineMap.lineMap_mem t hw hw', by simpa [same]⟩, rfl⟩
      rwa [ψ.apply_lineMap] at this
    by_contra ne
    have := line ((b + 1 - ψ w i) / (ψ w' i - ψ w i))
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 ne)] at this
    linarith
  obtain ⟨σ, inverse⟩ := exists_section A L
  refine ⟨_, ψ.comp σ, ⟨L.map A, rfl⟩, ?_⟩
  rw [show {Y ∈ L.map A | Y.PosSemidef} = A '' {w ∈ L | (A w).PosSemidef} from
    (Set.image_inter_preimage A L {Y | Y.PosSemidef}).symm, Set.image_image]
  exact Set.image_congr fun w ⟨hw, psd⟩ => (determined hw psd (inverse w hw).1 (inverse w hw).2).symm

/-- A linear formulation with `r` inequalities is the case of a diagonal matrix. -/
theorem hasFormulation_of_linearInequalities (L : AffineSubspace ℝ W) (a : W →ᵃ[ℝ] Fin r → ℝ) (ψ : W →ᵃ[ℝ] ι → ℝ)
    (bounded : ∀ i, ∃ b, ∀ x ∈ K, x i ≤ b) (hK : K = ψ '' {w ∈ L | ∀ j, 0 ≤ a w j}) : HasFormulation K r :=
  hasFormulation_of_matrixInequality L ((diagonalLinearMap (Fin r) ℝ ℝ).toAffineMap.comp a) ψ bounded
    (by simpa [posSemidef_diagonal_iff] using hK)

end MatchingSDP
