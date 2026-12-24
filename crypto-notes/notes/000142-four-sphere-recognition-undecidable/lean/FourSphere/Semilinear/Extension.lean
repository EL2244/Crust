import FourSphere.Semilinear.Cells

/-!
# Extending a piecewise linear map

A continuous semilinear map on a compact set is Lipschitz, and McShane's formula for extending a Lipschitz function is
first order.
-/
namespace FourSphere

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {A : Set E}

/-- Let a compact semilinear set in the right half-plane meet the vertical axis only at the origin. Since it is a cone
near the origin, it lies below a line through the origin. -/
theorem IsSemilinear.exists_slope {M : Set (ℝ × ℝ)} (h : IsSemilinear M) (compact : IsCompact M)
    (right : ∀ p ∈ M, p ≠ 0 → 0 < p.1) : ∃ K : ℕ, ∀ p ∈ M, p.2 ≤ K * p.1 := by
  obtain ⟨ε, pos, cone⟩ := h.exists_starShaped 0
  have positive (p) (hp : p ∈ M ∩ {p | ε / 2 ≤ ‖p‖}) : 0 < p.1 :=
    right p hp.1 (norm_pos_iff.1 ((half_pos pos).trans_le hp.2))
  obtain ⟨B, hB⟩ := (compact.inter_right (isClosed_le continuous_const continuous_norm)).bddAbove_image
    (continuous_snd.continuousOn.div continuous_fst.continuousOn fun p hp => (positive p hp).ne')
  obtain ⟨K, hK⟩ := exists_nat_ge B
  have far (p) (hp : p ∈ M) (le : ε / 2 ≤ ‖p‖) : p.2 ≤ K * p.1 :=
    (div_le_iff₀ (positive p ⟨hp, le⟩)).1 ((hB ⟨p, ⟨hp, le⟩, rfl⟩).trans hK)
  refine ⟨K, fun p hp => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  refine (le_total (ε / 2) ‖p‖).elim (far p hp) fun near => ?_
  have norm := norm_pos_iff.2 ne
  obtain ⟨t, q, ht, le, hq, rfl⟩ : ∃ (t : ℝ) (q : ℝ × ℝ), 0 < t ∧ t ≤ 1 ∧ ‖q‖ = ε / 2 ∧ p = t • q :=
    ⟨‖p‖ / (ε / 2), (‖p‖ / (ε / 2))⁻¹ • p, by positivity, (div_le_one (half_pos pos)).2 near,
      by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp, (smul_inv_smul₀ (by positivity) p).symm⟩
  have := far q ((cone q (by simp [hq, pos]) t ht le).1 (by simpa using hp)) hq.ge
  show t * q.2 ≤ K * (t * q.1)
  nlinarith

/-- A continuous semilinear map on a compact semilinear set is Lipschitz. -/
theorem IsSemilinearMap.exists_lipschitz {f : E → F} (hf : IsSemilinearMap f) (hA : IsSemilinear A)
    (compact : IsCompact A) (cont : ContinuousOn f A) : ∃ K : ℕ, ∀ x ∈ A, ∀ y ∈ A, ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, h⟩ := IsSemilinear.exists_slope (M := (fun p : E × E => (‖p.1 - p.2‖, ‖f p.1 - f p.2‖)) '' A ×ˢ A)
    (by semilinear)
    ((compact.prod compact).image_of_continuousOn (.prodMk (Continuous.continuousOn (by fun_prop))
      (continuous_norm.comp_continuousOn ((cont.comp continuous_fst.continuousOn fun _ h => h.1).sub
        (cont.comp continuous_snd.continuousOn fun _ h => h.2)))))
    (by rintro _ ⟨p, -, rfl⟩ ne; exact norm_pos_iff.2 fun e => ne (by simp [sub_eq_zero.1 e]))
  exact ⟨K, fun x hx y hy => h _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩

/-- McShane's extension of a function is `y ↦ min (f x + K ‖y - x‖)`. -/
theorem IsSemilinearMap.exists_real_extension {f : E → ℝ} (hf : IsSemilinearMap f) (hA : IsSemilinear A)
    (compact : IsCompact A) (cont : ContinuousOn f A) : ∃ g, IsSemilinearMap g ∧ Continuous g ∧ EqOn g f A := by
  obtain rfl | ne := A.eq_empty_or_nonempty
  · exact ⟨fun _ => 0, by semilinear, continuous_const, nofun⟩
  obtain ⟨K, lipschitz⟩ := hf.exists_lipschitz hA compact cont
  obtain ⟨g, hg, least⟩ : ∃ g : E → ℝ, IsSemilinearMap g ∧ ∀ y, IsLeast ((fun x => f x + K * ‖y - x‖) '' A) (g y) := by
    refine ⟨fun y => theUnique fun t => IsLeast ((fun x => f x + K * ‖y - x‖) '' A) t, by semilinear, fun y => ?_⟩
    have cone : Continuous fun x => K * ‖y - x‖ := by fun_prop
    obtain ⟨t, ht⟩ := (compact.image_of_continuousOn (cont.add cone.continuousOn)).exists_isLeast (ne.image _)
    exact theUnique_spec ⟨t, ht, fun _ h => h.unique ht⟩
  have step (y z) : g y ≤ g z + K * dist y z := by
    obtain ⟨x, hx, eq⟩ := (least z).1
    have le : g y ≤ f x + K * ‖y - x‖ := (least y).2 ⟨x, hx, rfl⟩
    have := mul_le_mul_of_nonneg_left (dist_triangle y z x) K.cast_nonneg
    simp only [dist_eq_norm] at this eq ⊢
    linarith
  refine ⟨g, hg, (LipschitzWith.of_le_add_mul' K step).continuous, fun y hy => (least y).unique ⟨⟨y, hy, by simp⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sub_le_iff_le_add'.1 ((le_abs_self _).trans (lipschitz y hy x hx))

/-- **Tietze's theorem for PL maps.** A semilinear map that is continuous on a compact semilinear set agrees there with
a semilinear map that is continuous everywhere. -/
theorem IsSemilinearMap.exists_extension {f : E → F} (hf : IsSemilinearMap f) (hA : IsSemilinear A)
    (compact : IsCompact A) (cont : ContinuousOn f A) : ∃ g, IsSemilinearMap g ∧ Continuous g ∧ EqOn g f A := by
  choose g hg cg eq using fun i => exists_real_extension (f := fun x => Coords.coord (f x) i) (by semilinear) hA compact
    (((continuous_apply i).comp Coords.coord.continuous).comp_continuousOn cont)
  exact ⟨fun x => Coords.coord.symm fun i => g i x, by semilinear, Coords.coord.symm.continuous.comp (continuous_pi cg),
    fun x hx => Coords.coord.toEquiv.symm_apply_eq.2 (funext fun i => eq i hx)⟩

end FourSphere
