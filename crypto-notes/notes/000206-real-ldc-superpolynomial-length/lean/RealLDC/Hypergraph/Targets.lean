import RealLDC.Background.Matrices
import RealLDC.Definitions

/-!
# The two facts about targets (Section 9)

A target lies in the span of the subspaces of its edge, and it is nearly orthogonal to the other targets at each of its
vertices. The first fact gives inequality (9.1), and the second gives Step 3.
-/

noncomputable section

namespace RealLDC.TargetHypergraph

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {𝔽 V E : Type} [RCLike 𝔽] {k q D : ℕ} {μ : ℝ} (H : TargetHypergraph 𝔽 V E k q D μ)

theorem vertices_nonempty (σ : E) : (H.vertices σ).Nonempty := by
  refine nonempty_iff_ne_empty.2 fun empty => ?_
  have zero : H.target σ = 0 := by simpa [empty] using H.target_mem σ
  simpa [zero] using H.norm_target σ

/-- The vertices of each edge `σ` can be listed as `v 0 σ, …, v (q - 1) σ`, with repetitions if there are too few. -/
theorem exists_listing : ∃ v : Fin q → E → V, ∀ σ u, u ∈ H.vertices σ ↔ ∃ i, v i σ = u := by
  have onto (σ) : ∃ f : Fin q → H.vertices σ, f.Surjective :=
    have := (H.vertices_nonempty σ).to_subtype
    Function.exists_surjective_iff.2
      ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa using H.card_vertices_le σ)⟩
  choose f hf using onto
  exact ⟨fun i σ => f σ i, fun σ u =>
    ⟨fun h => (hf σ ⟨u, h⟩).imp fun _ => congrArg Subtype.val, fun ⟨i, e⟩ => e ▸ (f σ i).2⟩⟩

variable [Fintype E] {v : Fin q → E → V}

/-- Inequality (9.1). Give each vertex a large multiple `W u` of the projection onto its subspace. Then shrinking the
directions of an edge's vertices, and possibly others, takes away at least half of the squared length of its target. -/
theorem exists_vertex_matrices (hv : ∀ σ u, u ∈ H.vertices σ ↔ ∃ i, v i σ = u) :
    ∃ W : V → Mat 𝔽 k, (∀ u, (W u).PosSemidef) ∧ (∀ u, (W u).rank ≤ D) ∧
      ∀ σ (M : Mat 𝔽 k), M.PosDef → ∑ i, W (v i σ) ≤ M → quad M⁻¹ (H.target σ) ≤ 1 / 2 := by
  let coords := (WithLp.linearEquiv 2 𝔽 (Fin k → 𝔽)).toLinearMap
  choose proj isProj range using fun u => exists_isProjection_range_eq ((H.space u).map coords)
  have spanned (σ) : ∃ y : Fin q → Fin k → 𝔽, ∑ i, proj (v i σ) *ᵥ y i = H.target σ := by
    let L : (Fin q → Fin k → 𝔽) →ₗ[𝔽] Fin k → 𝔽 := ∑ i, (proj (v i σ)).mulVecLin ∘ₗ LinearMap.proj i
    have le : ⨆ u ∈ H.vertices σ, H.space u ≤ (LinearMap.range L).comap coords := iSup₂_le fun u hu x hx => by
      obtain ⟨i, rfl⟩ := (hv σ u).1 hu
      obtain ⟨y, hy⟩ := (range _).ge (Submodule.mem_map_of_mem hx)
      refine ⟨Pi.single i y, ?_⟩
      rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j ne => by simp [ne]]
      simpa using hy
    simpa [L, coords] using le (H.target_mem σ)
  choose y hy using spanned
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ => ∑ i, quad (proj (v i σ)) (y σ i)
  obtain ⟨R, pos, large⟩ : ∃ R : ℝ, 0 < R ∧ 2 * C ≤ R := ⟨max 1 (2 * C), by simp, le_max_right _ _⟩
  have psd (u) : (R • proj u).PosSemidef := (isProj u).posSemidef.smul pos.le
  refine ⟨fun u => R • proj u, psd, fun u => ?_, fun σ M hM le => ?_⟩
  · have := rank_mul_le_right (R • 1 : Mat 𝔽 k) (proj u)
    rw [Matrix.smul_mul, one_mul] at this
    exact this.trans (by rw [Matrix.rank, range]; exact (Submodule.finrank_map_le _ _).trans (H.finrank_space_le u))
  · have scale (u) (x : Fin k → 𝔽) : (R • proj u) *ᵥ (R⁻¹ • x) = proj u *ᵥ x := by
      rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ pos.ne']
    have scale' (u) (x : Fin k → 𝔽) : quad (R • proj u) (R⁻¹ • x) = R⁻¹ * quad (proj u) x := by
      rw [quad, scale, star_smul, star_trivial, smul_dotProduct, RCLike.smul_re, quad]
    have short := quad_inv_le (fun i => psd (v i σ)) hM le fun i => R⁻¹ • y σ i
    simp only [scale, scale', hy, ← Finset.mul_sum] at short
    exact short.trans ((inv_mul_le_iff₀ pos).2 (by linarith [hC σ]))

/-- Step 3. The targets of a block with a common vertex are nearly orthogonal. If the block is large, then by Bessel's
inequality little of a typical one lies in a component that is the same for the whole block. -/
theorem expect_quad_target_le (hμ : 0 ≤ μ) {P : Setoid E} {u : E → V} (hu : ∀ σ, u σ ∈ H.vertices σ)
    (cu : ConstOnBlocks P u) {F : E → Mat 𝔽 k} (hF : ∀ σ, (F σ).PosSemidef) (cF : ConstOnBlocks P F) {c : ℝ} (hc : 0 < c) :
    (𝔼 σ, if c ≤ #(block P σ) then quad (F σ) (H.target σ) else 0) ≤ (μ + 1 / c) * 𝔼 σ, tr (F σ) := by
  rw [← expect_avg P, mul_expect]
  refine expect_le_expect fun σ _ => ?_
  rw [avg_congr (g := fun τ => if c ≤ #(block P σ) then quad (F σ) (H.target τ) else 0) fun τ e => by
    rw [cF e, constOnBlocks_block P e]]
  split_ifs with large
  · have common (τ : block P σ) : u σ ∈ H.vertices τ := cu (mem_block.1 τ.2) ▸ hu τ
    have sum := bessel (x := fun τ : block P σ => H.target τ) hμ (fun τ => H.norm_target τ)
      (fun τ τ' ne => H.norm_inner_le τ τ' (u σ) (mt Subtype.ext ne) (common τ) (common τ')) (hF σ)
    rw [sum_coe_sort _ fun τ => quad (F σ) (H.target τ), Fintype.card_coe] at sum
    rw [avg_eq_smul_sum, smul_eq_mul, inv_mul_le_iff₀ (card_block_pos P σ), ← mul_assoc]
    refine sum.trans (mul_le_mul_of_nonneg_right ?_ (tr_nonneg (hF σ)))
    rw [mul_add, mul_one_div]
    linarith [(one_le_div hc).2 large]
  · rw [avg_const]
    exact mul_nonneg (by positivity) (tr_nonneg (hF σ))

end RealLDC.TargetHypergraph
