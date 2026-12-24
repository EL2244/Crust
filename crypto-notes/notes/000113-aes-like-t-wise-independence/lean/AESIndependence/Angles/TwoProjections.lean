import AESIndependence.Angles.CosineRules

/-!
# Two projections

These are the inequalities through which a bound on a cosine is used (Lemma 8.2). The paper checks them on the planes of
Jordan's lemma. Here they come straight from the Cauchy–Schwarz inequality.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

variable {G E : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U W X Y X' Y' : Subgroup G} {c η : ℝ} {f : E}

/-- Drop perpendiculars from `v` to two lines, with feet `p` and `p'`. If the lines are far from parallel, then the
perpendiculars are far from opposite. -/
private theorem perpendiculars {v p p' : E} (hc : 0 ≤ c) (hp : ⟪v, p⟫ = ‖p‖ ^ 2) (hp' : ⟪v, p'⟫ = ‖p'‖ ^ 2)
    (angle : |⟪p, p'⟫| ≤ c * (‖p‖ * ‖p'‖)) : -(c * (‖v - p‖ * ‖v - p'‖)) ≤ ⟪v - p, v - p'⟫ := by
  obtain rfl | hv := eq_or_ne v 0
  · obtain rfl : p = 0 := by simpa using hp.symm
    simp
  have hN : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  -- Cauchy–Schwarz for the components of `p` and `p'` orthogonal to `v`
  have cauchy := sq_inner_le (‖v‖ ^ 2 • p - ‖p‖ ^ 2 • v) (‖v‖ ^ 2 • p' - ‖p'‖ ^ 2 • v)
  have hs : (‖v - p‖ * ‖v - p'‖) ^ 2 = (‖v‖ ^ 2 - ‖p‖ ^ 2) * (‖v‖ ^ 2 - ‖p'‖ ^ 2) := by
    rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, hp, hp']; ring
  have hk := mul_pow ‖p‖ ‖p'‖ 2
  have s0 : 0 ≤ ‖v - p‖ * ‖v - p'‖ := by positivity
  have k0 : 0 ≤ ‖p‖ * ‖p'‖ := by positivity
  generalize ‖v - p‖ * ‖v - p'‖ = s at hs s0 ⊢
  generalize ‖p‖ * ‖p'‖ = k at hk k0 angle
  simp only [norm_sub_sq_real, sq_norm_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v p, real_inner_comm v p', hp, hp', real_inner_self_eq_norm_sq] at cauchy ⊢
  generalize ⟪p, p'⟫ = z at cauchy angle ⊢
  generalize ‖v‖ ^ 2 = N at cauchy hs hN ⊢
  have near : |N * z - k ^ 2| ≤ k * s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left ?_ (pow_pos hN 2))
    rw [sq_abs, mul_pow, hs, hk]
    linarith
  suffices 0 ≤ s ^ 2 - k ^ 2 + N * z + c * N * s from le_of_mul_le_mul_left (by rw [hs, hk] at this; linarith) hN
  have lower := (abs_le.1 near).1
  obtain ⟨below, above⟩ := abs_le.1 angle
  rcases le_or_gt k s with h | h
  · linarith [mul_le_mul_of_nonneg_left below hN.le, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s + k + c * N)]
  · have : k - s ≤ c * N :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left above hN.le]) (s0.trans_lt h)
    linarith [mul_le_mul_of_nonneg_left this s0]

private theorem OrthRep.avg_sub_avg_of_le (ρ : OrthRep G E) (h : X ≤ U) (f : E) :
    ρ.avg X (f - ρ.avg U f) = ρ.avg X f - ρ.avg U f := by
  rw [map_sub, ρ.avg_avg_of_le h]

theorem OrthRep.sq_norm_avg_sub_avg (ρ : OrthRep G E) (h : X ≤ U) (f : E) :
    ‖ρ.avg X (f - ρ.avg U f)‖ ^ 2 = ‖ρ.avg X f‖ ^ 2 - ‖ρ.avg U f‖ ^ 2 := by
  simpa only [ρ.avg_sub_avg_of_le h, ρ.avg_avg_of_ge h] using (ρ.isProjection U).sq_norm_sub (ρ.avg X f)

namespace CosLE

/-- **Lemma 8.2(a).** The parts of a vector that `X` and `Y` remove do not point in opposite directions. -/
theorem neg_le_inner (h : CosLE U X Y c) (ρ : OrthRep G E) (f : E) :
    -(c * (‖f - ρ.avg X f‖ * ‖f - ρ.avg Y f‖)) ≤ ⟪f - ρ.avg X f, f - ρ.avg Y f⟫ := by
  have := perpendiculars h.nonneg ((ρ.isProjection X).inner_self (f - ρ.avg U f)) ((ρ.isProjection Y).inner_self _)
    (h.abs_inner_le ρ (ρ.fixed_avg X _) (ρ.fixed_avg Y _) (by rw [ρ.avg_avg_of_ge h.left_le, ρ.avg_sub_avg]))
  simpa only [ρ.avg_sub_avg_of_le h.left_le, ρ.avg_sub_avg_of_le h.right_le, sub_sub_sub_cancel_right] using this

theorem sq_norm_avg_add_le (h : CosLE U X Y c) (ρ : OrthRep G E) (h0 : ρ.avg U f = 0) :
    ‖ρ.avg X f‖ ^ 2 + ‖ρ.avg Y f‖ ^ 2 ≤ (1 + c) * ‖f‖ ^ 2 := by
  have hc := h.nonneg
  have angle := h.inner_le ρ (ρ.fixed_avg X f) (ρ.fixed_avg Y f) (by rwa [ρ.avg_avg_of_ge h.left_le])
  have sum : ‖ρ.avg X f + ρ.avg Y f‖ ^ 2 ≤ (1 + c) * (‖ρ.avg X f‖ ^ 2 + ‖ρ.avg Y f‖ ^ 2) := by
    linarith [norm_add_sq_real (ρ.avg X f) (ρ.avg Y f), mul_nonneg hc (sq_nonneg (‖ρ.avg X f‖ - ‖ρ.avg Y f‖))]
  have cauchy := sq_inner_le f (ρ.avg X f + ρ.avg Y f)
  rw [inner_add_right, (ρ.isProjection X).inner_self, (ρ.isProjection Y).inner_self] at cauchy
  exact le_of_sq_le_mul (by positivity) (by linarith [mul_le_mul_of_nonneg_left sum (sq_nonneg ‖f‖)])

/-- **Lemma 8.2(b).** A vector that is almost fixed by `X` and by `Y` is almost fixed by `U`. -/
theorem almost_fixed (h : CosLE U X Y c) (ρ : OrthRep G E) (f : E) :
    (1 - c) * ‖f - ρ.avg U f‖ ^ 2 ≤ ‖f - ρ.avg X f‖ ^ 2 + ‖f - ρ.avg Y f‖ ^ 2 := by
  have := h.sq_norm_avg_add_le ρ (ρ.avg_sub_avg U f)
  simp only [ρ.sq_norm_avg_sub_avg h.left_le, ρ.sq_norm_avg_sub_avg h.right_le, (ρ.isProjection _).sq_norm_sub] at *
  linarith

/-- **Lemma 8.2(c)**, second inequality. -/
theorem sq_norm_avg_le (h : CosLE U X Y c) (ρ : OrthRep G E) (hf : ρ.Fixed X f) :
    ‖ρ.avg Y f‖ ^ 2 ≤ c ^ 2 * ‖f‖ ^ 2 + (1 - c ^ 2) * ‖ρ.avg U f‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (h.norm_avg_le ρ (hf.sub_avg h.left_le) (ρ.avg_sub_avg U f)) 2
  rw [ρ.sq_norm_avg_sub_avg h.right_le, mul_pow, (ρ.isProjection U).sq_norm_sub] at this
  linarith

/-- **Lemma 8.2(c)**, first inequality. The average over `Y` leaves an `X`-fixed vector almost fixed by `X`. -/
theorem norm_avg_sub_le (h : CosLE U X Y c) (ρ : OrthRep G E) (hf : ρ.Fixed X f) :
    ‖ρ.avg Y f - ρ.avg X (ρ.avg Y f)‖ ≤ c * ‖f - ρ.avg Y f‖ := by
  suffices key : ∀ f, ρ.Fixed X f → ρ.avg U f = 0 → ‖ρ.avg Y f - ρ.avg X (ρ.avg Y f)‖ ≤ c * ‖f - ρ.avg Y f‖ by
    simpa only [map_sub, ρ.avg_avg_of_le h.left_le, ρ.avg_avg_of_le h.right_le, sub_sub_sub_cancel_right] using
      key _ (hf.sub_avg h.left_le) (ρ.avg_sub_avg U f)
  intro f hf h0
  obtain rfl | ne := eq_or_ne f 0
  · simp
  have short := pow_le_pow_left₀ (norm_nonneg _) (h.norm_avg_le ρ hf h0) 2
  have cauchy := sq_inner_le (ρ.avg X (ρ.avg Y f)) f
  rw [hf.inner_avg, real_inner_comm, (ρ.isProjection Y).inner_self] at cauchy
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg h.nonneg (norm_nonneg _))
    (le_of_mul_le_mul_left ?_ (pow_pos (norm_pos_iff.2 ne) 2))
  rw [mul_pow, (ρ.isProjection X).sq_norm_sub, (ρ.isProjection Y).sq_norm_sub]
  linarith [mul_le_mul_of_nonneg_left short (sub_nonneg.2 ((ρ.isProjection Y).sq_norm_le f))]

/-- The two averages almost commute. -/
theorem norm_commutator_le (h : CosLE U X Y c) (ρ : OrthRep G E) (f : E) :
    ‖ρ.avg X (ρ.avg Y f) - ρ.avg Y (ρ.avg X f)‖ ≤ c * ‖f‖ := by
  have hc := h.nonneg
  have P := ρ.isProjection X
  have leave (v : E) : ‖ρ.avg Y (ρ.avg X v) - ρ.avg X (ρ.avg Y (ρ.avg X v))‖ ≤ c * ‖ρ.avg X v‖ :=
    (h.norm_avg_sub_le ρ (ρ.fixed_avg X v)).trans (mul_le_mul_of_nonneg_left ((ρ.isProjection Y).compl.norm_le _) hc)
  have enter : ‖ρ.avg X (ρ.avg Y (f - ρ.avg X f))‖ ≤ c * ‖f - ρ.avg X f‖ := by
    refine le_of_sq_le_mul (by positivity) ?_
    have adjoint := (real_inner_le_norm _ (f - ρ.avg X f)).trans
      (mul_le_mul_of_nonneg_right (leave (ρ.avg Y (f - ρ.avg X f))) (norm_nonneg _))
    rw [inner_sub_left, P.inner_sub, (ρ.isProjection Y).isSymmetric, real_inner_comm, P.inner_self] at adjoint
    linarith
  have split : ρ.avg X (ρ.avg Y f) - ρ.avg Y (ρ.avg X f) =
      ρ.avg X (ρ.avg Y (f - ρ.avg X f)) - (ρ.avg Y (ρ.avg X f) - ρ.avg X (ρ.avg Y (ρ.avg X f))) := by
    rw [map_sub, map_sub, sub_sub_sub_cancel_right]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have enter := pow_le_pow_left₀ (norm_nonneg _) enter 2
  rw [mul_pow, P.sq_norm_sub] at enter
  rw [split, norm_sub_sq_real, P.inner_sub]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (leave f) 2]

/-- **Lemma 8.2(d).** An angle in `U` gives an angle in a larger group `W`, if the vectors in question have little
weight among those that `U` fixes. -/
theorem climb (h : CosLE U X Y c) (hc : c ≤ 1) (hX : X ≤ X') (hY : Y ≤ Y') (left : CosLE W X' U η)
    (right : CosLE W Y' U η) : CosLE W X' Y' (c + (1 - c) * η ^ 2) := by
  have c0 := h.nonneg
  have c1 := sub_nonneg.2 hc
  refine of_inner_le left.left_le right.left_le (by positivity) fun ρ f g hf hg f0 g0 => ?_
  have P := ρ.isProjection U
  have small := mul_le_mul (left.norm_avg_le ρ hf f0) (right.norm_avg_le ρ hg g0) (norm_nonneg _)
    (mul_nonneg left.nonneg (norm_nonneg f))
  have cauchy : ‖ρ.avg U f‖ * ‖ρ.avg U g‖ + ‖f - ρ.avg U f‖ * ‖g - ρ.avg U g‖ ≤ ‖f‖ * ‖g‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, ← add_eq_of_eq_sub (P.sq_norm_sub f), ← add_eq_of_eq_sub (P.sq_norm_sub g)]
    linarith [sq_nonneg (‖ρ.avg U f‖ * ‖g - ρ.avg U g‖ - ‖f - ρ.avg U f‖ * ‖ρ.avg U g‖)]
  linarith [h.inner_le_add ρ (hf.mono hX) (hg.mono hY), real_inner_le_norm (ρ.avg U f) (ρ.avg U g),
    mul_le_mul_of_nonneg_left cauchy c0, mul_le_mul_of_nonneg_left small c1]

end CosLE
end AESIndependence
