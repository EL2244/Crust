import Mathlib

/-!
# Garland's method

Three subspaces of a Euclidean space are pairwise almost orthogonal, modulo their pairwise intersections. Then a vector
that is close to each of them is close to a vector that lies in all three.

Let `Δᵢ` be the projection to the orthogonal complement of the `i`th subspace, and let `Δ = Δ₀ + Δ₁ + Δ₂`. The
hypothesis gives `(Δᵢ + Δⱼ)² ≥ (1 - λ) (Δᵢ + Δⱼ)`. The three squares add up to `Δ² + Δ`, so `Δ² ≥ (1 - 2 λ) Δ`, which is
a spectral gap. We write `l` for the paper's `λ`.
-/

noncomputable section

namespace Tanner.Twists
open Submodule
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : ℝ} {V V' : Submodule ℝ E}

/-- Modulo their intersection, the two subspaces have correlation at most `l`. -/
def CorrelationAtMost (l : ℝ) (V V' : Submodule ℝ E) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V', ∃ c ∈ V ⊓ V', 2 * ⟪a - c, b - c⟫ ≤ l * (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2)

variable [FiniteDimensional ℝ E]

private theorem inner_starProjection (W : Submodule ℝ E) (f : E) : ⟪W.starProjection f, f⟫ = ‖W.starProjection f‖ ^ 2 :=
  W.re_inner_starProjection_eq_normSq f

/-- For two of the subspaces, `(Δ + Δ')² ≥ (1 - l) (Δ + Δ')`. -/
theorem local_gap (hl : 0 ≤ l) (hV : CorrelationAtMost l V V') (f : E) :
    (1 - l) * (‖Vᗮ.starProjection f‖ ^ 2 + ‖V'ᗮ.starProjection f‖ ^ 2) ≤
      ‖Vᗮ.starProjection f + V'ᗮ.starProjection f‖ ^ 2 := by
  obtain large | small := le_total 1 l
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  obtain ⟨c, ⟨hc, hc'⟩, correlation⟩ := hV _ (V.starProjection_apply_mem f) _ (V'.starProjection_apply_mem f)
  have split (W : Submodule ℝ E) : W.starProjection f - c = f - c - Wᗮ.starProjection f := by simp
  have inner {W : Submodule ℝ E} (hc : c ∈ W) : ⟪f - c, Wᗮ.starProjection f⟫ = ‖Wᗮ.starProjection f‖ ^ 2 := by
    rw [inner_sub_left, Wᗮ.starProjection_apply_mem f c hc, sub_zero, real_inner_comm, inner_starProjection]
  rw [split, split] at correlation
  generalize f - c = g at correlation inner
  -- The claim is a combination of the bound on the correlation and a square.
  have square := sq_nonneg ‖(1 - l) • g - (Vᗮ.starProjection f + V'ᗮ.starProjection f)‖
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, real_inner_comm g (Vᗮ.starProjection f),
    inner hc, inner hc'] at correlation square ⊢
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + l by linarith)
  linarith [mul_le_mul_of_nonneg_left correlation (sub_nonneg.2 small)]

/-- If `Δ` is positive semidefinite and `Δ² ≥ γ Δ`, then `⟨Δ f, f⟩` is at least `γ` times the squared distance from `f`
to the kernel. -/
theorem exists_near_kernel {γ : ℝ} {Δ : E →ₗ[ℝ] E} (positive : Δ.IsPositive) (gap : ∀ f, γ * ⟪Δ f, f⟫ ≤ ‖Δ f‖ ^ 2)
    (f : E) : ∃ k, Δ k = 0 ∧ γ * ‖f - k‖ ^ 2 ≤ ⟪Δ f, f⟫ := by
  obtain hγ | hγ := le_total γ 0
  · exact ⟨0, map_zero Δ, (mul_nonpos_of_nonpos_of_nonneg hγ (sq_nonneg _)).trans (positive.inner_nonneg_left f)⟩
  -- The kernel is the orthogonal complement of the range.
  obtain ⟨_, ⟨g, rfl⟩, k, hk, split⟩ := (LinearMap.range Δ).exists_add_mem_mem_orthogonal f
  refine ⟨k, positive.isSymmetric.orthogonal_range.le hk, ?_⟩
  have inner : ⟪Δ g, f⟫ = ‖Δ g‖ ^ 2 := by simp [split, inner_add_right, hk (Δ g) ⟨g, rfl⟩]
  have inner' : ⟪Δ f, g⟫ = ‖Δ g‖ ^ 2 := by rw [positive.isSymmetric, real_inner_comm, inner]
  have square := positive.inner_nonneg_left (f - γ • g)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner,
    inner'] at square
  rw [sub_eq_of_eq_add split]
  linarith [mul_le_mul_of_nonneg_left (gap g) hγ]

/-- **Garland's inequality.** A vector that is close to each of the three subspaces is close to their intersection. -/
theorem garland {V₀ V₁ V₂ : Submodule ℝ E} (hl : 0 ≤ l) (h₀₁ : CorrelationAtMost l V₀ V₁)
    (h₁₂ : CorrelationAtMost l V₁ V₂) (h₂₀ : CorrelationAtMost l V₂ V₀) (f : E) {a₀ a₁ a₂ : E}
    (ha₀ : a₀ ∈ V₀) (ha₁ : a₁ ∈ V₁) (ha₂ : a₂ ∈ V₂) :
    ∃ k ∈ V₀ ⊓ V₁ ⊓ V₂, (1 - 2 * l) * ‖f - k‖ ^ 2 ≤ ‖f - a₀‖ ^ 2 + ‖f - a₁‖ ^ 2 + ‖f - a₂‖ ^ 2 := by
  let Δ : E →ₗ[ℝ] E := V₀ᗮ.starProjection.toLinearMap + V₁ᗮ.starProjection.toLinearMap + V₂ᗮ.starProjection.toLinearMap
  have apply (f : E) : Δ f = V₀ᗮ.starProjection f + V₁ᗮ.starProjection f + V₂ᗮ.starProjection f := rfl
  have inner (f : E) :
      ⟪Δ f, f⟫ = ‖V₀ᗮ.starProjection f‖ ^ 2 + ‖V₁ᗮ.starProjection f‖ ^ 2 + ‖V₂ᗮ.starProjection f‖ ^ 2 := by
    simp only [apply, inner_add_left, inner_starProjection]
  have gap (f : E) : (1 - 2 * l) * ⟪Δ f, f⟫ ≤ ‖Δ f‖ ^ 2 := by
    have g₀₁ := local_gap hl h₀₁ f
    have g₁₂ := local_gap hl h₁₂ f
    have g₂₀ := local_gap hl h₂₀ f
    rw [inner, apply]
    simp only [norm_add_sq_real, inner_add_left] at g₀₁ g₁₂ g₂₀ ⊢
    linarith [real_inner_comm (V₀ᗮ.starProjection f) (V₂ᗮ.starProjection f)]
  have positive (V : Submodule ℝ E) := Vᗮ.isSymmetricProjection_starProjection.isPositive
  obtain ⟨k, kernel, near⟩ := exists_near_kernel (Δ := Δ) (((positive V₀).add (positive V₁)).add (positive V₂)) gap f
  have nearest {V : Submodule ℝ E} {a : E} (ha : a ∈ V) : ‖Vᗮ.starProjection f‖ ≤ ‖f - a‖ := by
    simpa only [map_sub, starProjection_orthogonal_apply_eq_zero ha, sub_zero] using
      Vᗮ.norm_starProjection_apply_le (f - a)
  refine ⟨k, ?_, by grw [near, inner, nearest ha₀, nearest ha₁, nearest ha₂]⟩
  simpa (disch := positivity) only [kernel, inner_zero_left, add_eq_zero_iff_of_nonneg, sq_eq_zero_iff, norm_eq_zero,
    starProjection_apply_eq_zero_iff, orthogonal_orthogonal, mem_inf] using (inner k).symm

end Tanner.Twists
