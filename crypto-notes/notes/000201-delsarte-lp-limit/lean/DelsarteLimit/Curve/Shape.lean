import DelsarteLimit.Statements
import DelsarteLimit.Curve.Distances
import DelsarteLimit.Sheet.Construction

/-! # The two branches join into a continuous decreasing curve (Section 1.2)

They meet because `R(1) = 1/2`, which is a consequence of the construction of the sheet. -/

open Set Filter Topology Real

namespace DelsarteLimit

variable {k δ : ℝ}

theorem curve_beta (hk : k ∈ Ioc 0 1) : curve (beta k) = rate k := by
  rw [curve, ite_eq_right (beta_image.subset (mem_image_of_mem beta hk)).1.not_gt,
    (beta_strictAntiOn.injOn.mono Ioc_subset_Icc_self).leftInvOn_invFunOn hk]

theorem curve_alpha (hk : k ∈ Ioc 0 1) : curve (alpha k) = 1 - rate k := by
  rcases hk.2.eq_or_lt with rfl | k1
  · rw [alpha_one, ← beta_one, curve_beta hk, rate_one]
    norm_num
  · rw [curve, ite_eq_left ((alpha_strictMonoOn (Ioc_subset_Icc_self hk) ⟨zero_le_one, le_rfl⟩ k1).trans_eq alpha_one),
      (alpha_strictMonoOn.injOn.mono Ioc_subset_Icc_self).leftInvOn_invFunOn hk]

/-- Every distance lies on one of the branches. -/
theorem exists_modulus (hδ : δ ∈ Ioo 0 (1 / 2)) : δ ∈ alpha '' Ioc 0 1 ∪ beta '' Ioc 0 1 := by
  rw [alpha_image, beta_image]
  exact (le_total δ _).imp (fun h => ⟨hδ.1, h⟩) fun h => ⟨h, hδ.2⟩

theorem rate_lt_half (hk : k ∈ Ioo 0 1) : rate k < 1 / 2 :=
  (rate_strictMonoOn (Ioo_subset_Icc_self hk) ⟨zero_le_one, le_rfl⟩ hk.2).trans_eq rate_one

theorem rate_le_half (hk : k ∈ Ioc 0 1) : rate k ≤ 1 / 2 :=
  (rate_strictMonoOn.monotoneOn (Ioc_subset_Icc_self hk) ⟨zero_le_one, le_rfl⟩ hk.2).trans_eq rate_one

theorem rate_image : rate '' Ioc 0 1 = Ioc 0 (1 / 2) := by
  rw [rate_continuousOn.image_Ioc_of_strictMonoOn zero_le_one rate_strictMonoOn, rate_zero, rate_one]

theorem branches : Branches :=
  ⟨alpha_strictMonoOn.mono Ioc_subset_Icc_self, alpha_image, beta_strictAntiOn.mono Ioc_subset_Icc_self, beta_image,
    rate_strictMonoOn.mono Ioc_subset_Icc_self, rate_image⟩

theorem curve_mem (hδ : δ ∈ Ioo 0 (1 / 2)) : curve δ ∈ Ioo 0 1 := by
  rcases exists_modulus hδ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [curve_alpha hk]
    exact ⟨by linarith [rate_le_half hk], by linarith [rate_pos hk]⟩
  · rw [curve_beta hk]
    exact ⟨rate_pos hk, by linarith [rate_le_half hk]⟩

/-- The curve takes every rate between `0` and `1`. -/
theorem exists_curve_eq {R : ℝ} (hR : R ∈ Ioo 0 1) : ∃ δ ∈ Ioo 0 (1 / 2), curve δ = R := by
  have onto := rate_image.symm.subset
  rcases le_total R (1 / 2) with h | h
  · obtain ⟨k, hk, e⟩ := onto ⟨hR.1, h⟩
    exact ⟨_, beta_mem hk, (curve_beta hk).trans e⟩
  · obtain ⟨k, hk, e⟩ := onto (⟨sub_pos.2 hR.2, by linarith⟩ : 1 - R ∈ Ioc 0 (1 / 2))
    exact ⟨_, alpha_mem hk, by linarith [curve_alpha hk]⟩

theorem curve_strictAntiOn : StrictAntiOn curve (Ioo 0 (1 / 2)) := by
  intro x hx y hy h
  rcases exists_modulus hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    rcases exists_modulus hy with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
    have hk' := Ioc_subset_Icc_self hk <;> have hl' := Ioc_subset_Icc_self hl
  · rw [curve_alpha hk, curve_alpha hl]
    linarith [rate_strictMonoOn hk' hl' ((alpha_strictMonoOn.lt_iff_lt hk' hl').1 h)]
  · rw [curve_alpha hk, curve_beta hl]
    rcases hk.2.eq_or_lt with rfl | k1
    · linarith [rate_one, rate_lt_half ⟨hl.1, hl.2.lt_of_ne fun e => h.ne (by rw [e, alpha_one, beta_one])⟩]
    · linarith [rate_lt_half ⟨hk.1, k1⟩, rate_le_half hl]
  · linarith [(beta_image.subset (mem_image_of_mem beta hk)).1, (alpha_image.subset (mem_image_of_mem alpha hl)).2]
  · rw [curve_beta hk, curve_beta hl]
    exact rate_strictMonoOn hl' hk' ((beta_strictAntiOn.lt_iff_gt hk' hl').1 h)

/-- A decreasing function that skips no value is continuous. -/
theorem curve_continuousAt (hδ : δ ∈ Ioo 0 (1 / 2)) : ContinuousAt curve δ :=
  have onto : curve '' Ioo 0 (1 / 2) ∈ 𝓝 (curve δ) :=
    mem_of_superset (isOpen_Ioo.mem_nhds (curve_mem hδ)) fun _ => exists_curve_eq
  curve_strictAntiOn.dual_right.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hδ) onto

theorem curve_shape : CurveShape := by
  refine ⟨Subset.antisymm ?_ fun _ => exists_modulus, fun _ hk => ⟨curve_beta hk, curve_alpha hk⟩,
    fun _ h => (curve_continuousAt h).continuousWithinAt, curve_strictAntiOn, ?_⟩
  · rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    exacts [alpha_mem hk, beta_mem hk]
  · rw [← beta_one, curve_beta ⟨one_pos, le_rfl⟩, rate_one]

end DelsarteLimit
