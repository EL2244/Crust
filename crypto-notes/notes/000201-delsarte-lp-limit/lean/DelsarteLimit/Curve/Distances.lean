import DelsarteLimit.Curve.Elliptic

/-! # The two distances move towards each other, and meet at `1/2 - 1/π` (Section 7.1)

The paper differentiates. It is enough that `Δ` decreases with the modulus at every angle. -/

open Set Real MeasureTheory

namespace DelsarteLimit

variable {k l θ : ℝ}

theorem Δ_lt_Δ (hk : k ∈ Icc 0 1) (hl : l ∈ Icc 0 1) (h : k < l) (hθ : θ ∈ acute) : Δ l θ < Δ k θ := by
  refine lt_of_pow_lt_pow_left₀ 2 (Δ_nonneg k θ) ?_
  rw [Δ_sq hk, Δ_sq hl]
  exact sub_lt_sub_left
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hk.1 two_ne_zero) (pow_pos (sin_pos_of_acute hθ) 2)) 1

theorem alpha_strictMonoOn : StrictMonoOn alpha (Icc 0 1) := fun k hk l hl h => by
  rw [alpha_eq, alpha_eq]
  linarith [integral_lt_integral_of_ae_lt (integrable_Δ l) (integrable_Δ k) (ae_acute.mono fun _ => Δ_lt_Δ hk hl h)]

theorem beta_strictAntiOn : StrictAntiOn beta (Icc 0 1) := fun k hk l hl h => by
  rw [beta_eq hk, beta_eq hl]
  have pos := integral_pos_of_ae_pos (integrable_density hk) (ae_acute.mono fun _ => density_pos hk)
  have le := integral_mono_ae (integrable_density hk) (integrable_density hl) <| ae_acute.mono fun θ hθ =>
    div_le_div_of_nonneg_left (sq_nonneg _) (Δ_pos hl hθ) (Δ_lt_Δ hk hl h hθ).le
  linarith [mul_lt_mul_of_pos_right h pos, mul_le_mul_of_nonneg_left le hl.1]

theorem alpha_continuousOn : ContinuousOn alpha (Icc 0 1) := by
  have : ContinuousOn (fun k => ∫ θ, Δ k θ ∂angle) (Icc 0 1) :=
    continuousOn_of_dominated (fun k _ => (integrable_Δ k).1)
      (fun k _ => .of_forall fun θ => (norm_of_nonneg (Δ_nonneg k θ)).trans_le (Δ_le_one k θ)) (integrable_const 1)
      (.of_forall fun θ => by fun_prop)
  exact ((continuousOn_const.sub this).div_const 2).congr fun k _ => alpha_eq k

theorem beta_continuousOn : ContinuousOn beta (Icc 0 1) := by
  have : ContinuousOn (fun k => ∫ θ, cos θ ^ 2 / Δ k θ ∂angle) (Icc 0 1) :=
    continuousOn_of_dominated (fun _ hk => (integrable_density hk).1)
      (fun _ hk => ae_acute.mono fun _ => norm_density_le hk) (integrable_const 1)
      (ae_acute.mono fun _ hθ => continuousOn_const.div₀ (by fun_prop) fun _ hk => (Δ_pos hk hθ).ne')
  exact ((continuousOn_const.sub (continuousOn_id.mul this)).div_const 2).congr fun _ => beta_eq

theorem alpha_zero : alpha 0 = 0 := by simp [alpha_eq, Δ]

theorem beta_zero : beta 0 = 1 / 2 := by simp [beta]

theorem alpha_one : alpha 1 = 1 / 2 - 1 / π := by
  rw [alpha_eq, mean_congr fun _ => Δ_one, mean_cos]
  ring

theorem beta_one : beta 1 = 1 / 2 - 1 / π := by
  rw [beta_eq ⟨zero_le_one, le_rfl⟩, mean_congr (g := fun θ => cos θ) fun θ hθ => ?_, mean_cos]
  · ring
  · rw [Δ_one hθ, sq, mul_div_cancel_right₀ _ (cos_pos_of_acute hθ).ne']

theorem alpha_image : alpha '' Ioc 0 1 = Ioc 0 (1 / 2 - 1 / π) := by
  rw [alpha_continuousOn.image_Ioc_of_strictMonoOn zero_le_one alpha_strictMonoOn, alpha_zero, alpha_one]

theorem beta_image : beta '' Ioc 0 1 = Ico (1 / 2 - 1 / π) (1 / 2) := by
  rw [beta_continuousOn.image_Ioc_of_strictAntiOn zero_le_one beta_strictAntiOn, beta_zero, beta_one]

/-- The two branches meet strictly between `0` and `1/2`. -/
theorem meeting_mem : 1 / 2 - 1 / π ∈ Ioo 0 (1 / 2) :=
  ⟨alpha_one ▸ alpha_zero.symm.trans_lt (alpha_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos),
    sub_lt_self _ (div_pos one_pos pi_pos)⟩

theorem alpha_mem (hk : k ∈ Ioc 0 1) : alpha k ∈ Ioo 0 (1 / 2) :=
  have h := alpha_image.subset (mem_image_of_mem alpha hk)
  ⟨h.1, h.2.trans_lt meeting_mem.2⟩

theorem beta_mem (hk : k ∈ Ioc 0 1) : beta k ∈ Ioo 0 (1 / 2) :=
  have h := beta_image.subset (mem_image_of_mem beta hk)
  ⟨meeting_mem.1.trans_le h.1, h.2⟩

end DelsarteLimit
