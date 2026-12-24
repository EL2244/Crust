import DelsarteLimit.Erasing.Maximum

/-! # Just inside each edge, the sheet falls away from its ceiling

The slope with which it falls at a point of an edge is the weight that the point stands for. This is at least `α` on the
inner edge and at least `β` on the outer edge, at every frequency. We prove this for the unit circle, and then change
variables so that the imaginary axis becomes the circle. -/

noncomputable section

open Set Filter Topology Real

namespace DelsarteLimit

variable {a x : ℝ}

/-! ## Near the unit circle -/

/-- Integrate along the ray from `q` out to the unit circle. On the way, `Re ψ` grows at least as fast as `x log |z|`,
and at the end it is not positive. -/
theorem re_le_of_radial_slope {ψ ψ' : ℂ → ℂ} {q : ℂ} (cont : ContinuousOn ψ quarter)
    (deriv : ∀ q ∈ openQuarter, HasDerivAt ψ (ψ' q) q) (edge : ∀ z ∈ quarter, ‖z‖ = 1 → (ψ z).re ≤ 0)
    (hq : q ∈ openQuarter) (slope : ∀ z ∈ quarter, ‖q‖ ≤ ‖z‖ → x ≤ (z * ψ' z).re) : (ψ q).re ≤ x * log ‖q‖ := by
  -- The ray consists of the points `t q` with `1 ≤ t ≤ 1 / |q|`.
  have q0 : 0 < ‖q‖ := lt_of_lt_of_le hq.1.1 (Complex.re_le_norm q)
  have one := inv_mul_cancel₀ q0.ne'
  have last : ‖q‖⁻¹ ∈ Icc 1 ‖q‖⁻¹ := ⟨(one_le_inv₀ q0).2 hq.1.2.le, le_rfl⟩
  have pos (t : ℝ) (ht : t ∈ Icc 1 ‖q‖⁻¹) : 0 < t := one_pos.trans_le ht.1
  have norm (t : ℝ) (ht : t ∈ Icc 1 ‖q‖⁻¹) : ‖t * q‖ = t * ‖q‖ := by rw [norm_mul, Complex.norm_of_nonneg (pos t ht).le]
  have mem (t : ℝ) (ht : t ∈ Icc 1 ‖q‖⁻¹) : t * q ∈ quarter :=
    ⟨by simpa using mul_nonneg (pos t ht).le hq.1.1.le, by simpa using mul_nonneg (pos t ht).le (le_of_lt hq.2),
      (norm t ht).trans_le ((mul_le_mul_of_nonneg_right ht.2 q0.le).trans_eq one)⟩
  have along (t : ℝ) (ht : t ∈ Ioo 1 ‖q‖⁻¹) :
      HasDerivAt (fun t : ℝ => (ψ (t * q)).re - x * log t) ((ψ' (t * q) * (1 * q)).re - x * t⁻¹) t := by
    have ht' := Ioo_subset_Icc_self ht
    have inside : t * q ∈ openQuarter := ⟨⟨by simpa using mul_pos (pos t ht') hq.1.1,
      (norm t ht').trans_lt ((mul_lt_mul_of_pos_right ht.2 q0).trans_eq one)⟩, by simpa using mul_pos (pos t ht') hq.2⟩
    exact ((deriv _ inside).comp (t : ℂ) ((hasDerivAt_id' _).mul_const q)).real_of_complex.sub
      ((hasDerivAt_log (pos t ht').ne').const_mul x)
  have grows (t : ℝ) (ht : t ∈ Ioo 1 ‖q‖⁻¹) : 0 ≤ (ψ' (t * q) * (1 * q)).re - x * t⁻¹ := by
    have ht := Ioo_subset_Icc_self ht
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀' (pos t ht), ← Complex.re_ofReal_mul,
      show t * (ψ' (t * q) * (1 * q)) = t * q * ψ' (t * q) by ring]
    exact slope _ (mem t ht) ((le_mul_of_one_le_left q0.le ht.1).trans (norm t ht).ge)
  have continuous : ContinuousOn (fun t : ℝ => (ψ (t * q)).re - x * log t) (Icc 1 ‖q‖⁻¹) :=
    (Complex.continuous_re.comp_continuousOn (cont.comp (Continuous.continuousOn (by fun_prop)) mem)).sub
      (HasDerivAt.continuousOn fun t ht => (hasDerivAt_log (pos t ht).ne').const_mul x)
  have ends := le_of_hasDerivAt_nonneg' last.1 continuous along grows
  simp only [Complex.ofReal_one, one_mul, log_one, log_inv] at ends
  linarith [edge _ (mem _ last) ((norm _ last).trans one)]

/-- A strict lower bound on the unit circle holds near the circle too. -/
theorem exists_le_near_circle {u : ℂ → ℝ} (cont : ContinuousOn u quarter) (edge : ∀ q ∈ quarter, ‖q‖ = 1 → a ≤ u q)
    (hx : x < a) : ∃ s ∈ Ioo 0 1, ∀ q ∈ quarter, s < ‖q‖ → x ≤ u q := by
  obtain ⟨δ, δ0, uniform⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_quarter.uniformContinuousOn_of_continuous cont) _ (sub_pos.2 hx)
  obtain ⟨s, hs, s1⟩ := exists_between (max_lt one_pos (sub_lt_self 1 δ0))
  obtain ⟨s0, sδ⟩ := max_lt_iff.1 hs
  refine ⟨s, ⟨s0, s1⟩, fun q hq far => ?_⟩
  -- Compare `q` with its multiple `t q` on the circle.
  obtain ⟨t, ht, one⟩ : ∃ t : ℝ, 1 ≤ t ∧ t * ‖q‖ = 1 :=
    ⟨_, (one_le_inv₀ (s0.trans far)).2 hq.2.2, inv_mul_cancel₀ (s0.trans far).ne'⟩
  have t0 := zero_le_one.trans ht
  have norm : ‖t * q‖ = 1 := by rw [norm_mul, Complex.norm_of_nonneg t0, one]
  have mem : t * q ∈ quarter := ⟨by simpa using mul_nonneg t0 hq.1, by simpa using mul_nonneg t0 hq.2.1, norm.le⟩
  have near : dist (t * q) q < δ := by
    rw [dist_eq_norm, show t * q - q = (t - 1 : ℝ) * q by push_cast; ring, norm_mul,
      Complex.norm_of_nonneg (sub_nonneg.2 ht)]
    linarith
  have close := uniform _ mem _ hq near
  rw [Real.dist_eq] at close
  linarith [(abs_lt.1 close).2, edge _ mem norm]

/-- A function that is nonpositive on the unit circle, and has radial derivative at least `a` there, is about `a log r`
or less on a slightly smaller circle. -/
theorem exists_circle_le {ψ ψ' : ℂ → ℂ} (cont : ContinuousOn ψ quarter) (cont' : ContinuousOn ψ' quarter)
    (deriv : ∀ q ∈ openQuarter, HasDerivAt ψ (ψ' q) q)
    (edge : ∀ q ∈ quarter, ‖q‖ = 1 → (ψ q).re ≤ 0 ∧ a ≤ (q * ψ' q).re) (hx : x < a) :
    ∃ r ∈ Ioo 0 1, ∀ q ∈ quarter, ‖q‖ = r → (ψ q).re ≤ x * log r := by
  obtain ⟨s, hs, slope⟩ := exists_le_near_circle (u := fun q => (q * ψ' q).re)
    (Complex.continuous_re.comp_continuousOn (continuousOn_id.mul cont')) (fun q hq e => (edge q hq e).2) hx
  have inside (q : ℂ) (hq : q ∈ openQuarter) (far : s < ‖q‖) : (ψ q).re ≤ x * log ‖q‖ :=
    re_le_of_radial_slope cont deriv (fun z hz e => (edge z hz e).1) hq fun z hz le => slope z hz (far.trans_le le)
  obtain ⟨r, sr, r1⟩ := exists_between hs.2
  refine ⟨r, ⟨hs.1.trans sr, r1⟩, ?_⟩
  rintro q hq rfl
  exact le_of_openQuarter hq (Complex.continuous_re.comp_continuousOn cont)
    ((continuous_norm.continuousAt.log (hs.1.trans sr).ne').const_mul x)
    ((tendsto_norm.eventually_const_lt sr).mono fun z far hz => inside z hz far)

/-! ## Exchanging the circle and the imaginary axis -/

/-- The substitution `(1 - q) / (1 + q) = -i w`, which maps the quarter disc to itself. -/
def exchange (w : ℂ) : ℂ := (1 + Complex.I * w) / (1 - Complex.I * w)

variable {w q : ℂ}

theorem one_sub_I_mul_re_pos (hw : w ∈ quarter) : 0 < (1 - Complex.I * w).re := by
  simpa using add_pos_of_pos_of_nonneg one_pos hw.2.1

theorem one_sub_I_mul_ne (hw : w ∈ quarter) : 1 - Complex.I * w ≠ 0 :=
  fun e => by simpa [e] using one_sub_I_mul_re_pos hw

theorem exchange_coordinates (hw : w ∈ quarter) : ∃ d > 0, (exchange w).re = (1 - ‖w‖ ^ 2) / d ∧
    (exchange w).im = 2 * w.re / d ∧ ‖exchange w‖ ^ 2 = 1 - 4 * w.im / d := by
  have pos := Complex.normSq_pos.2 (one_sub_I_mul_ne hw)
  refine ⟨_, pos, ?_, ?_, ?_⟩
  · rw [exchange, Complex.div_re, ← add_div, Complex.sq_norm, Complex.normSq_apply w]
    congr 1
    simp
    ring
  · rw [exchange, Complex.div_im, ← sub_div]
    congr 1
    simp
    ring
  · rw [exchange, Complex.sq_norm, map_div₀, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq pos.ne']
    simp [Complex.normSq_apply]
    ring

theorem exchange_mem (hw : w ∈ quarter) : exchange w ∈ quarter := by
  obtain ⟨d, d0, re, im, norm⟩ := exchange_coordinates hw
  obtain ⟨h₁, h₂, h₃⟩ := hw
  refine ⟨re ▸ div_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) h₃)) d0.le, by rw [im]; positivity, ?_⟩
  nlinarith [show 0 ≤ 4 * w.im / d by positivity]

theorem exchange_mem_halfDisc (hw : w ∈ openQuarter) : exchange w ∈ halfDisc := by
  obtain ⟨d, d0, re, -, norm⟩ := exchange_coordinates (openQuarter_subset_quarter hw)
  have h : 0 < w.im := hw.2
  refine ⟨re ▸ div_pos (sub_pos.2 (pow_lt_one₀ (norm_nonneg w) hw.1.2 two_ne_zero)) d0, ?_⟩
  nlinarith [show 0 < 4 * w.im / d by positivity]

theorem one_add_exchange (hw : w ∈ quarter) : 1 + exchange w = 2 / (1 - Complex.I * w) := by
  rw [exchange, one_add_div (one_sub_I_mul_ne hw)]
  congr 1
  ring

theorem one_sub_exchange (hw : w ∈ quarter) : 1 - exchange w = -(Complex.I * w) * (1 + exchange w) := by
  have e : exchange w * _ = _ := div_mul_cancel₀ _ (one_sub_I_mul_ne hw)
  linear_combination -e

theorem one_add_exchange_mem_slitPlane (hw : w ∈ quarter) : 1 + exchange w ∈ Complex.slitPlane :=
  Or.inl (add_pos_of_pos_of_nonneg one_pos (exchange_mem hw).1)

theorem hasDerivAt_exchange (hw : w ∈ quarter) : HasDerivAt exchange (Complex.I * (1 + exchange w) ^ 2 / 2) w := by
  have turned := (hasDerivAt_id' w).const_mul Complex.I
  refine ((turned.const_add 1).div (turned.const_sub 1) (one_sub_I_mul_ne hw)).congr_deriv ?_
  rw [one_add_exchange hw, div_pow]
  ring

/-- The substitution is onto, since it has order three. -/
theorem exists_exchange_eq (hq : q ∈ quarter) : ∃ w ∈ quarter, exchange w = q := by
  have h₁ := exchange_mem hq
  have h₂ := exchange_mem h₁
  refine ⟨_, h₂, (div_eq_iff (one_sub_I_mul_ne h₂)).2 ?_⟩
  have e₁ : exchange q * _ = _ := div_mul_cancel₀ _ (one_sub_I_mul_ne hq)
  have e₂ : exchange (exchange q) * _ = _ := div_mul_cancel₀ _ (one_sub_I_mul_ne h₁)
  apply mul_right_cancel₀ (one_sub_I_mul_ne h₁)
  linear_combination Complex.I * (1 + q) * e₂ - (1 + Complex.I) * e₁ + (exchange q - q) * Complex.I_sq

/-! ## The two edges -/

namespace DualSheet

variable {R α β : ℝ} (V : DualSheet R α β)

/-- On a circle `|q| = r` just inside the unit circle, the sheet has fallen by about `α |log r|` or more. -/
theorem near_inner (hx : x < α) :
    ∃ r ∈ Ioo 0 1, ∀ q ∈ quarter, ‖q‖ = r → (V.φ q).re ≤ R * log 2 + x * log r := by
  obtain ⟨r, hr, h⟩ := exists_circle_le (ψ := fun q => V.φ q - (R * log 2 : ℝ)) (V.continuousOn.sub continuousOn_const)
    V.continuousOn' (fun q hq => (V.hasDerivAt q hq.1).sub_const _)
    (fun q hq e => ⟨sub_nonpos.2 (V.re_circle q hq e).le, V.le_J q hq e⟩) hx
  exact ⟨r, hr, fun q hq e => sub_le_iff_le_add'.1 (h q hq e)⟩

/-- After the substitution, the height of the sheet above its outer ceiling is the real part of this function. -/
def aboveOuter (w : ℂ) : ℂ := V.φ (exchange w) - Complex.log (1 + exchange w)

/-- Its derivative. -/
def aboveOuter' (w : ℂ) : ℂ := (V.φ' (exchange w) * (1 + exchange w) - 1) * (Complex.I / 2 * (1 + exchange w))

theorem hasDerivAt_aboveOuter (hw : w ∈ openQuarter) : HasDerivAt V.aboveOuter (V.aboveOuter' w) w := by
  have hw' := openQuarter_subset_quarter hw
  have deriv := hasDerivAt_exchange hw'
  refine (((V.hasDerivAt _ (exchange_mem_halfDisc hw)).comp w deriv).sub
    ((deriv.const_add 1).clog (one_add_exchange_mem_slitPlane hw'))).congr_deriv ?_
  have := norm_pos_iff.1 (norm_one_add_pos (exchange_mem hw').1)
  rw [aboveOuter']
  field_simp

/-- The radial derivative is the weight `(1 - S) / 2`. -/
theorem mul_aboveOuter' (hw : w ∈ quarter) :
    w * V.aboveOuter' w = (1 / 2 : ℝ) * (1 - (exchange w + (1 - exchange w ^ 2) * V.φ' (exchange w))) := by
  rw [aboveOuter']
  push_cast
  linear_combination (V.φ' (exchange w) * (1 + exchange w) - 1) / 2 * one_sub_exchange hw

/-- On a circle `|1 - q| = r |1 + q|` close to the imaginary axis, the sheet is below its ceiling by about
`β |log r|` or more. -/
theorem near_outer (hx : x < β) :
    ∃ r ∈ Ioo 0 1, ∀ q ∈ quarter, ‖1 - q‖ = r * ‖1 + q‖ → (V.φ q).re ≤ log ‖1 + q‖ + x * log r := by
  have cont : ContinuousOn exchange quarter := HasDerivAt.continuousOn fun _ => hasDerivAt_exchange
  have one_add : ContinuousOn (fun w => 1 + exchange w) quarter := continuousOn_const.add cont
  have continuous : ContinuousOn V.aboveOuter quarter :=
    (V.continuousOn.comp cont fun _ => exchange_mem).sub (one_add.clog fun _ => one_add_exchange_mem_slitPlane)
  have continuous' : ContinuousOn V.aboveOuter' quarter :=
    (((V.continuousOn'.comp cont fun _ => exchange_mem).mul one_add).sub continuousOn_const).mul
      (continuousOn_const.mul one_add)
  -- The unit circle of `w` is the imaginary axis of `q`.
  have edge (w : ℂ) (hw : w ∈ quarter) (e : ‖w‖ = 1) : (V.aboveOuter w).re ≤ 0 ∧ β ≤ (w * V.aboveOuter' w).re := by
    obtain ⟨d, -, re, -⟩ := exchange_coordinates hw
    rw [e, one_pow, sub_self, zero_div] at re
    refine ⟨by simpa [aboveOuter, Complex.log_re] using V.re_axis_le _ (exchange_mem hw) re, ?_⟩
    rw [V.mul_aboveOuter' hw, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    linarith [V.S_le _ (exchange_mem hw) re]
  obtain ⟨r, hr, below⟩ := exists_circle_le continuous continuous' (fun _ => V.hasDerivAt_aboveOuter) edge hx
  refine ⟨r, hr, fun q hq e => ?_⟩
  obtain ⟨w, hw, rfl⟩ := exists_exchange_eq hq
  rw [one_sub_exchange hw, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul] at e
  specialize below w hw (mul_right_cancel₀ (norm_one_add_pos hq.1).ne' e)
  rw [aboveOuter, Complex.sub_re, Complex.log_re] at below
  linarith

end DualSheet

end DelsarteLimit
