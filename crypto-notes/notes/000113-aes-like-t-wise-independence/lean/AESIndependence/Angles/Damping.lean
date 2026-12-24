import AESIndependence.Angles.Projection

/-!
# Operators that do part of the work of a projection

An S-box between two keys does not remove the complement of a subspace, but it shrinks that complement by a factor `α`.
This file composes two such operators: when they commute, and when their subspaces meet at an angle.

The paper treats the angle with Jordan's lemma, and in Lemma 12.1 it first dilates a contraction to a projection. Here
one identity between squares covers projections and contractions alike.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A A' B P Q Y : E →ₗ[ℝ] E} {α β c Φ : ℝ} {f : E}

/-- `A` shortens every vector at least as much as `P + α (1 - P)` does, if `P` is a projection. -/
def Damps (A P : E →ₗ[ℝ] E) (α : ℝ) : Prop := ∀ f, ‖A f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2 + (1 - α ^ 2) * ‖P f‖ ^ 2

namespace Damps

theorem mono (h : Damps A P α) (hP : P.IsSymmetricProjection) (hαβ : α ^ 2 ≤ β ^ 2) : Damps A P β := fun f => by
  linarith [h f, mul_le_mul_of_nonneg_left (hP.sq_norm_le f) (sub_nonneg.2 hαβ)]

theorem sq_norm_le (h : Damps A P α) (hf : P f = 0) : ‖A f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2 := by simpa [hf] using h f

theorem norm_le (h : Damps A P α) (hα : 0 ≤ α) (hf : P f = 0) : ‖A f‖ ≤ α * ‖f‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (mul_pow α _ 2 ▸ h.sq_norm_le hf)

/-- An operator that carries the splitting by `P` to the splitting by `Q` acts on the two parts separately. -/
theorem _root_.LinearMap.IsSymmetricProjection.sq_norm_map (hQ : Q.IsSymmetricProjection)
    (comm : ∀ f, Q (A f) = A (P f)) (f : E) : ‖A f‖ ^ 2 = ‖A (P f)‖ ^ 2 + ‖A (f - P f)‖ ^ 2 := by
  rw [map_sub, ← comm, hQ.sq_norm_sub]; ring

/-- For a contraction that commutes with `P`, only the kernel of `P` has to be considered. -/
theorem of_kernel (hP : P.IsSymmetricProjection) (comm : ∀ f, P (A f) = A (P f)) (contracts : ∀ f, ‖A f‖ ≤ ‖f‖)
    (h : ∀ f, P f = 0 → ‖A f‖ ^ 2 ≤ α ^ 2 * ‖f‖ ^ 2) : Damps A P α := fun f => by
  have rest := h (f - P f) (by rw [map_sub, hP.idem, sub_self])
  rw [hP.sq_norm_sub] at rest
  linarith [hP.sq_norm_map comm f, pow_le_pow_left₀ (norm_nonneg _) (contracts (P f)) 2]

/-- Two operators that act on separate parts of the state have together the same factor as each alone. -/
theorem comp (hA : Damps A P α) (hB : Damps B Q α) (hα : α ^ 2 ≤ 1) (hP : P.IsSymmetricProjection)
    (hQ : Q.IsSymmetricProjection) (hPB : ∀ f, P (B f) = B (P f)) (hPQ : ∀ f, P (Q f) = Q (P f)) :
    Damps (A ∘ₗ B) (P ∘ₗ Q) α := fun f => by
  have both : ‖Q f‖ ^ 2 - ‖Q (P f)‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖P f‖ ^ 2 := by
    linarith [hP.sq_norm_map hPQ f, hQ.sq_norm_le (f - P f), hP.sq_norm_sub f]
  have first := hA (B f)
  have hβ := sub_nonneg.2 hα
  rw [hPB] at first
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hPQ]
  linarith [mul_le_mul_of_nonneg_left (hB f) (sq_nonneg α), mul_le_mul_of_nonneg_left (hB (P f)) hβ,
    mul_le_mul_of_nonneg_left both (mul_nonneg (sq_nonneg α) hβ)]

/-- The plane geometry behind `at_angle`. The vectors `p` and `r` are the images under a contraction of two orthogonal
vectors with squared lengths `n₁` and `n₂`. -/
private theorem sq_norm_add_smul_le {p r : E} {n₁ n₂ : ℝ} (hc : 0 < c) (hΦ : 0 < Φ) (hn : 0 ≤ n₁)
    (root : α ^ 2 + (1 - α ^ 2) * c * Φ ≤ Φ ^ 2) (small : ‖p‖ ^ 2 ≤ c ^ 2 * n₁)
    (contracts : ∀ x y : ℝ, ‖x • p + y • r‖ ^ 2 ≤ x ^ 2 * n₁ + y ^ 2 * n₂) :
    ‖p + α ^ 2 • r‖ ^ 2 ≤ c * Φ * n₁ + (c * Φ + α ^ 2) * (α ^ 2 * n₂) := by
  have h₁ := mul_le_mul_of_nonneg_left small (show 0 ≤ Φ * (c * Φ + α ^ 2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (contracts (c * α) ((Φ + c * α ^ 2) * α))
    (show 0 ≤ c * (c * Φ + α ^ 2) by positivity)
  have h₃ := mul_nonneg hΦ.le (sq_nonneg ‖(α * (1 - c ^ 2)) • p - (c * (Φ + c * α ^ 2) * α) • r‖)
  have h₄ := mul_le_mul_of_nonneg_left root (show 0 ≤ c ^ 2 * (Φ + c * α ^ 2) * n₁ by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < c * (Φ + c * α ^ 2) ^ 2 by positivity)
  simp only [norm_add_sq_real, norm_sub_sq_real, sq_norm_smul, real_inner_smul_left, real_inner_smul_right] at h₂ h₃ ⊢
  linear_combination h₁ + h₂ + h₃ + h₄

/-- **Lemma 8.2(e).** The operator `A`, with adjoint `A'`, leaves little besides what `Y` keeps, and `B` keeps little
besides the range of `P`. If the cosine between `Y` and `P` is `c`, then `B A` has norm at most the larger root `Φ` of
`Φ² = α² + (1 - α²) c Φ`. -/
theorem at_angle (hA : Damps A' Y α) (hB : Damps B P α) (adjoint : ∀ f w, ⟪A f, w⟫ = ⟪f, A' w⟫)
    (hP : P.IsSymmetricProjection) (hY : ∀ w, ‖Y w‖ ≤ ‖w‖) (hα : α ^ 2 ≤ 1) (hc : 0 < c) (hΦ : 0 < Φ)
    (root : α ^ 2 + (1 - α ^ 2) * c * Φ ≤ Φ ^ 2) (cosine : ‖Y (P (A f))‖ ≤ c * ‖P (A f)‖) :
    ‖B (A f)‖ ^ 2 ≤ Φ ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = P (A f) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = A f - P (A f) := ⟨_, rfl⟩
  have orth : ⟪u, v⟫ = 0 := hu ▸ hv ▸ hP.inner_sub _ _
  have pythagoras (x y : ℝ) : ‖x • u + y • v‖ ^ 2 = x ^ 2 * ‖u‖ ^ 2 + y ^ 2 * ‖v‖ ^ 2 := by
    simp only [norm_add_sq_real, sq_norm_smul, real_inner_smul_left, real_inner_smul_right, orth]; ring
  -- `N` bounds what `B` leaves of `A f`, and it is the inner product of `A f` with `u + α² v`.
  obtain ⟨N, hN⟩ : ∃ N, N = ‖u‖ ^ 2 + α ^ 2 * ‖v‖ ^ 2 := ⟨_, rfl⟩
  have left : ‖B (A f)‖ ^ 2 ≤ N := by rw [hN, hv, hu, hP.sq_norm_sub]; linarith [hB (A f)]
  have test : ⟪f, A' (u + α ^ 2 • v)⟫ = N := by
    rw [← adjoint, show A f = u + v by rw [hu, hv, add_sub_cancel], hN]
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm u v, orth]
    ring
  have plane := sq_norm_add_smul_le (p := Y u) (r := Y v) hc hΦ (sq_nonneg ‖u‖) root
    (by rw [← mul_pow, hu]; exact pow_le_pow_left₀ (norm_nonneg _) cosine 2)
    (fun x y => by
      rw [← pythagoras, ← map_smul, ← map_smul, ← map_add]; exact pow_le_pow_left₀ (norm_nonneg _) (hY _) 2)
  have right : ‖A' (u + α ^ 2 • v)‖ ^ 2 ≤ Φ ^ 2 * N := by
    have h := hA (u + α ^ 2 • v)
    have length := pythagoras 1 (α ^ 2)
    rw [one_smul] at length
    rw [length, map_add Y, map_smul Y] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right root ((sq_nonneg _).trans left))
    rw [hN]
    linear_combination h + mul_le_mul_of_nonneg_left plane (sub_nonneg.2 hα)
  have schwarz := (sq_inner_le f _).trans (mul_le_mul_of_nonneg_left right (sq_nonneg _))
  rw [test] at schwarz
  refine left.trans (not_lt.1 fun h => ?_)
  linarith [mul_lt_mul_of_pos_right h (lt_of_le_of_lt (by positivity) h)]

end Damps
end AESIndependence
