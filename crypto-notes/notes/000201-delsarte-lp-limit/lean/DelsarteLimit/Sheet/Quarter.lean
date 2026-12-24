import DelsarteLimit.Sheet.Geometry
import Shared.ComplexAnalysis.Integral

/-! # Elementary facts about the quarter disc and its edges -/

open Set Metric Real

namespace DelsarteLimit

variable {σ ρ x θ : ℝ} {q : ℂ}

theorem isClosed_quarter : IsClosed quarter :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const))

theorem isCompact_quarter : IsCompact quarter :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_quarter fun q hq => by simpa using hq.2.2

theorem isOpen_halfDisc : IsOpen halfDisc :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_openQuarter : IsOpen openQuarter :=
  isOpen_halfDisc.inter (isOpen_lt continuous_const Complex.continuous_im)

theorem openQuarter_subset_quarter : openQuarter ⊆ quarter := fun _ h => ⟨h.1.1.le, le_of_lt h.2, h.1.2.le⟩

theorem openQuarter_nonempty : openQuarter.Nonempty :=
  ⟨⟨1 / 3, 1 / 3⟩, ⟨by norm_num, (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by norm_num)⟩, by norm_num⟩

theorem convex_quarter : Convex ℝ quarter :=
  (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_im_ge 0).inter
    (by simpa [closedBall] using convex_closedBall (0 : ℂ) 1 : Convex ℝ {q : ℂ | ‖q‖ ≤ 1}))

theorem convex_openQuarter : Convex ℝ openQuarter :=
  ((convex_halfSpace_re_gt 0).inter (by simpa [ball] using convex_ball (0 : ℂ) 1 : Convex ℝ {q : ℂ | ‖q‖ < 1})).inter
    (convex_halfSpace_im_gt 0)

/-- A segment towards an interior point enters the interior at once. -/
theorem segment_mem_openQuarter {p : ℂ} {t : ℝ} (hp : p ∈ quarter) (hq : q ∈ openQuarter) (ht : t ∈ Ioc 0 1) :
    p + t * (q - p) ∈ openQuarter := by
  obtain ⟨p₁, p₂, p₃⟩ := hp
  obtain ⟨⟨q₁, q₃⟩, q₂ : 0 < q.im⟩ := hq
  obtain ⟨t₀, t₁⟩ := ht
  have norm := Complex.norm_segment_sub_le p q 0 ⟨t₀.le, t₁⟩
  simp only [sub_zero] at norm
  exact ⟨⟨by simp; nlinarith, by nlinarith⟩, by simp; nlinarith⟩

theorem quarter_subset_closure : quarter ⊆ closure openQuarter := fun q hq => by
  obtain ⟨c, hc⟩ := openQuarter_nonempty
  refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ q c))
  rw [openSegment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  simpa only [Complex.real_smul] using segment_mem_openQuarter hq hc (Ioo_subset_Ioc_self ht)

theorem isOpen_extendedHalfDisc : IsOpen (extendedHalfDisc ρ) := (isOpen_halfDisc.union isOpen_ball).union isOpen_ball

theorem halfDisc_subset : halfDisc ⊆ extendedHalfDisc ρ := fun _ h => .inl (.inl h)

theorem extendedHalfDisc_mono {ρ' : ℝ} (h : ρ' ≤ ρ) : extendedHalfDisc ρ' ⊆ extendedHalfDisc ρ :=
  union_subset_union (union_subset_union_right _ (ball_subset_ball h)) (ball_subset_ball h)

theorem ofReal_mem_quarter (hx : x ∈ Icc 0 1) : (x : ℂ) ∈ quarter :=
  ⟨hx.1, le_rfl, by simpa [abs_of_nonneg hx.1] using hx.2⟩

theorem ofReal_mem_halfDisc (hx : x ∈ Ioo 0 1) : (x : ℂ) ∈ halfDisc := ⟨hx.1, by simpa [abs_of_pos hx.1] using hx.2⟩

theorem ofReal_mem_extendedHalfDisc (hρ : 0 < ρ) (hx : x ∈ Icc 0 1) : (x : ℂ) ∈ extendedHalfDisc ρ := by
  rcases hx.1.eq_or_lt with rfl | h₀
  · exact .inl (.inr (by simpa using hρ))
  rcases hx.2.eq_or_lt with rfl | h₁
  · exact .inr (by simpa using hρ)
  exact halfDisc_subset (ofReal_mem_halfDisc ⟨h₀, h₁⟩)

theorem mul_I_mem_quarter (hx : x ∈ Icc 0 1) : x * Complex.I ∈ quarter :=
  ⟨by simp, by simpa using hx.1, by simpa [abs_of_nonneg hx.1] using hx.2⟩

theorem eq_mul_I (h : q.re = 0) : q = q.im * Complex.I := by apply Complex.ext <;> simp [h]

namespace Edge

variable (e : Edge)

@[simp] theorem other_other : e.other.other = e := by cases e <;> rfl

theorem other_ne : e.other ≠ e := by cases e <;> simp [other]

theorem eq_or_eq_other (e' : Edge) : e' = e ∨ e' = e.other := by cases e <;> cases e' <;> simp [other]

theorem corner_mem : e.corner ∈ Icc 0 1 := by cases e <;> simp [corner]

theorem dir_other : e.other.dir = -e.dir := by cases e <;> simp [dir, other]

theorem dir_mul_self : e.dir * e.dir = 1 := by cases e <;> simp [dir]

theorem ball_corner_subset : ball (e.corner : ℂ) ρ ⊆ extendedHalfDisc ρ := by
  cases e
  · exact fun q hq => .inr (by simpa [corner] using hq)
  · exact fun q hq => .inl (.inr (by simpa [corner] using hq))

@[simp] theorem path_zero : e.path 0 = e.corner := by cases e <;> simp [path, corner]

theorem maxFreq_pos (hσ : 0 < σ) : 0 < e.maxFreq σ := by
  cases e
  · exact half_pos pi_pos
  · exact arcsin_pos.2 (by positivity)

theorem maxFreq_le : e.maxFreq σ ≤ π / 2 := by
  cases e
  · exact le_rfl
  · exact arcsin_le_pi_div_two _

/-! ## The slit, parametrized by `tan (θ / 2)` -/

theorem cos_half_pos (hθ : θ ∈ Icc 0 (π / 2)) : 0 < cos (θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos, hθ.2]⟩

theorem strictMonoOn_tan_half : StrictMonoOn (fun θ => tan (θ / 2)) (Icc 0 (π / 2)) := fun a ha b hb h =>
  tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [pi_pos, hb.2]) (by linarith)

theorem tan_half_mem (hθ : θ ∈ Icc 0 (π / 2)) : tan (θ / 2) ∈ Icc 0 1 := by
  have h := (half_pos pi_pos).le
  have h₀ := strictMonoOn_tan_half.monotoneOn ⟨le_rfl, h⟩ hθ hθ.1
  have h₁ := strictMonoOn_tan_half.monotoneOn hθ ⟨h, le_rfl⟩ hθ.2
  have : tan (π / 2 / 2) = 1 := by norm_num [div_div]
  exact ⟨by simpa using h₀, this ▸ h₁⟩

/-- At its highest frequency the outer edge reaches the tip of the slit. -/
theorem tan_half_maxFreq (hσ : σ ∈ Ioc 0 1) : tan (outer.maxFreq σ / 2) = σ := by
  obtain ⟨h₀, h₁⟩ := hσ
  have mem : outer.maxFreq σ ∈ Icc 0 (π / 2) := ⟨(maxFreq_pos _ h₀).le, maxFreq_le _⟩
  have h := sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (outer.maxFreq σ)
  obtain ⟨t₀, t₁⟩ := tan_half_mem mem
  generalize tan (outer.maxFreq σ / 2) = t at *
  have pos : 0 < 2 * σ / (1 + σ ^ 2) := by positivity
  rw [maxFreq, sin_arcsin (by linarith) ((div_le_one (by positivity)).2 (by nlinarith)),
    div_eq_div_iff (by positivity) (by positivity)] at h
  rcases mul_eq_zero.1 (show (t - σ) * (1 - σ * t) = 0 by linarith) with h | h
  · linarith
  · apply le_antisymm <;> nlinarith

theorem path_mem_quarter (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : e.path θ ∈ quarter := by
  have mem : θ ∈ Icc 0 (π / 2) := ⟨hθ.1, hθ.2.trans e.maxFreq_le⟩
  cases e
  · refine ⟨?_, ?_, by simp [path]⟩
    · rw [path, Complex.exp_ofReal_mul_I_re]; exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, mem.1], mem.2⟩
    · rw [path, Complex.exp_ofReal_mul_I_im]; exact sin_nonneg_of_nonneg_of_le_pi mem.1 (by linarith [pi_pos, mem.2])
  · exact mul_I_mem_quarter (tan_half_mem mem)

end Edge

end DelsarteLimit
