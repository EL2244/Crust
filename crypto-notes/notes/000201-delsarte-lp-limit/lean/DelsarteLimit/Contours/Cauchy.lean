import DelsarteLimit.Contours.Bounds
import DelsarteLimit.Contours.Residue

/-! # Cauchy's formula, term by term (Proposition 10.4, Step 2)

The paper moves the pole a little when it is close to a contour. Here we move the contour instead. -/

open Set Metric Real Filter

namespace DelsarteLimit

/-- A real point on one side of the pole `s` can be moved by at most `η` so as to be at least `η` from the pole. -/
theorem Edge.exists_clear_of_pole (e : Edge) {s τ η : ℝ} (hη : 0 < η) (left : η < s) (right : η < 1 - s)
    (hτ : τ ∈ Icc 0 1) (side : e.dir * s ≤ e.dir * τ) :
    ∃ y ∈ Icc (0 : ℝ) 1, |y - τ| ≤ η ∧ η ≤ |y - s| ∧ e.dir * s < e.dir * y := by
  simp only [abs_le, le_abs, mem_Icc] at hτ ⊢
  cases e <;> simp only [Edge.dir] at side ⊢
  · rcases le_total τ (s + η) with h | h
    · exact ⟨s + η, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, .inl (by linarith), by linarith⟩
    · exact ⟨τ, hτ, ⟨by linarith, by linarith⟩, .inl (by linarith), by linarith⟩
  · rcases le_total (s - η) τ with h | h
    · exact ⟨s - η, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, .inr (by linarith), by linarith⟩
    · exact ⟨τ, hτ, ⟨by linarith, by linarith⟩, .inr (by linarith), by linarith⟩

/-- A segment that starts clear of the pole, and ends clear of the real axis, stays clear of the pole. -/
theorem segment_clear_of_pole {s y η t : ℝ} {p : ℂ} (hη : η ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hp : p ∈ quarter)
    (far : η ≤ |y - s|) (high : η ≤ p.im) (ht : 0 ≤ t) : η ^ 2 / 3 ≤ ‖y + t * (p - y) - s‖ := by
  have late : t * p.im ≤ ‖y + t * (p - y) - s‖ := by simpa using Complex.im_le_norm (y + t * (p - y) - s)
  have early : η ≤ ‖y + t * (p - y) - s‖ + 2 * t := by
    have triangle := norm_sub_le (y + t * (p - y) - s) (t * (p - y))
    rw [show y + t * (p - y) - s - t * (p - y) = (y - s : ℝ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_of_nonneg ht] at triangle
    linarith [mul_le_mul_of_nonneg_left (norm_sub_le_two hp (ofReal_mem_quarter hy)) ht]
  linarith [mul_le_mul_of_nonneg_left high ht, mul_le_mul_of_nonneg_left early hη.1,
    mul_le_of_le_one_left (norm_nonneg (y + t * (p - y) - s)) hη.2]

/-- Moving the start of a segment moves its other points no further. -/
theorem norm_segment_sub_segment_le (y τ : ℝ) (p : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖y + t * (p - y) - (τ + t * (p - τ))‖ ≤ |y - τ| := by
  rw [show y + t * (p - y) - (τ + t * (p - τ)) = ((1 - t) * (y - τ) : ℝ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
  linarith [mul_nonneg ht.1 (abs_nonneg (y - τ))]

namespace Sheet

variable (U : Sheet) (e : Edge)

/-! ## The integrals are linear -/

theorem flux_sum_of_continuousOn {ι : Type} (t : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ t, ContinuousOn (f i) (region 0 0)) :
    flux U.σ (fun q => ∑ i ∈ t, c i * f i q) = ∑ i ∈ t, c i * flux U.σ (f i) := by
  have zero : (0 : ℂ) ∈ region 0 0 := ofReal_mem_region (x := 0) (by simp) (by simp)
  rw [flux, segmentIntegral.sum_mul t _ convex_region hf zero (tip_mem_region U.σ_mem)]
  simp only [Complex.im_sum, Complex.im_ofReal_mul, flux]

theorem flux_sum {ι : Type} {ρ : ℝ} (t : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ t, Admissible U.σ ρ (f i)) :
    flux U.σ (fun q => ∑ i ∈ t, c i * f i q) = ∑ i ∈ t, c i * flux U.σ (f i) :=
  U.flux_sum_of_continuousOn t c f fun i hi => (hf i hi).continuousOn.mono fun _ h => h.1

theorem cauchyPart_sum {ι : Type} {ρ s : ℝ} (hs : s ∈ Ioo 0 1) (t : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ t, Admissible U.σ ρ (f i)) :
    cauchyPart U.σ s (fun q => ∑ i ∈ t, c i * f i q) e = ∑ i ∈ t, c i * cauchyPart U.σ s (f i) e := by
  have := U.flux_sum_of_continuousOn t c _ fun i hi =>
    continuousOn_div_sq_sub_sq (a := 0) (b := 0) (hf i hi).continuousOn hs.1 fun h => hs.1.not_ge h.2
  cases e
  all_goals
    simp only [cauchyPart, Finset.sum_div, mul_div_assoc (c _ : ℂ), this, Finset.mul_sum, Complex.re_sum,
      Complex.re_ofReal_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## The integral of one term -/

/-- A light term has a contour that keeps clear of the pole, on whichever side its saddle lies. -/
theorem cauchyPart_le_of_light {s ε : ℝ} (hs : s ∈ Ioo 0 1) (hε : 0 < ε) : ∃ L > 0, ∀ x ∈ Icc 0 (U.dist e), ∀ e' : Edge,
    e'.dir * s ≤ e'.dir * U.saddle e x → ∀ ρ > 0, ∀ K f, Admissible U.σ ρ f →
      (∀ q ∈ quarter, U.height e x q ≤ U.level e x + ε → ‖f q‖ ≤ K) → |cauchyPart U.σ s f e'| ≤ L * K := by
  obtain ⟨d, hd, descent⟩ := U.exists_descent e zero_lt_one
  obtain ⟨L, hL, valley⟩ := U.fluxFrom_le_of_deep e hd
  -- A move by `η` changes the height by less than `ε` and less than `d / 2`.
  obtain ⟨δ, hδ, close⟩ := U.exists_height_close e (lt_min hε (half_pos hd))
  obtain ⟨η, hη, small⟩ := exists_between (lt_min hδ (lt_min hs.1 (sub_pos.2 hs.2)))
  obtain ⟨ηδ, η₀, η₁⟩ : η < δ ∧ η < s ∧ η < 1 - s := by simpa only [lt_min_iff] using small
  have s₀ := hs.1
  have gap : 0 < η ^ 2 / 3 := by positivity
  refine ⟨(2 + L) / (s * (η ^ 2 / 3)), by positivity, fun x hx e' side ρ hρ K f hf bound => ?_⟩
  obtain ⟨p, hp, -, low, falls⟩ := descent x hx
  have hτ := U.saddle_mem e hx
  replace close := close x hx x hx (by simpa using hδ)
  -- The valley from `p` keeps away from the real axis, and so from the pole.
  have above {q} (hq : q ∈ quarter) (deep : U.height e x q ≤ U.level e x - d / 2) : η ≤ q.im := not_lt.1 fun lt => by
    have := close _ (ofReal_mem_quarter (re_mem_of_mem_quarter hq)) q hq
      ((Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simpa [abs_of_nonneg hq.2.1] using lt.trans ηδ))
    linarith [U.level_le_height e hx (re_mem_of_mem_quarter hq), min_le_right ε (d / 2)]
  have in_valley (q) (hq : q ∈ quarter) (deep : U.height e x q ≤ U.level e x - d / 2) :
      ‖f q / (q ^ 2 - s ^ 2)‖ ≤ K / (s * (η ^ 2 / 3)) := by
    have : q.im ≤ ‖q - s‖ := by simpa using Complex.im_le_norm (q - s)
    refine norm_div_sq_sub_sq_le hq s₀ gap ?_ (bound q hq (by linarith))
    linarith [above hq deep, pow_le_of_le_one hη.le (by linarith) two_ne_zero]
  -- We descend to `p` from a point `y` that is near the saddle, but not too near the pole.
  obtain ⟨y, hy, near, far, side⟩ := e'.exists_clear_of_pole hη η₀ η₁ hτ side
  have high := above hp (by linarith)
  have in_descent (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖f (y + t * (p - y)) / ((y + t * (p - y)) ^ 2 - s ^ 2)‖ ≤ K / (s * (η ^ 2 / 3)) := by
    have mem := segment_mem_quarter (ofReal_mem_quarter hy) hp ht
    have moved := close _ mem _ (segment_mem_quarter (ofReal_mem_quarter hτ) hp ht)
      (((norm_segment_sub_segment_le _ _ p ht).trans near).trans_lt ηδ)
    exact norm_div_sq_sub_sq_le mem s₀ gap (segment_clear_of_pole ⟨hη.le, by linarith⟩ hy hp far high ht.1)
      (bound _ mem (by linarith [falls t ht, min_le_left ε (d / 2)]))
  -- Add up the two pieces.
  have pole := hf.integrand_pole (a := y) (b := y) hρ s₀ fun h => side.ne (by rw [le_antisymm h.1 h.2])
  have first := pole.abs_fluxFrom_le U.σ_mem (ofReal_mem_region hy ⟨le_rfl, le_rfl⟩)
    (mem_region_of_im_pos hp (hη.trans_le high)) in_descent
  have nonneg := (norm_nonneg _).trans (in_valley p hp (by linarith))
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith [hf.abs_cauchyPart_le hρ U.σ_mem hs e' hy side, valley x hx p hp low _ _ _ _ pole in_valley,
    mul_le_mul_of_nonneg_left (norm_sub_le_two hp (ofReal_mem_quarter hy)) nonneg]

/-- The edges keep clear of the pole as they are. -/
theorem cauchyPart_le_of_edge {s : ℝ} (hs : s ∈ Ioo 0 1) : ∃ L, ∀ ρ > 0, ∀ K f, Admissible U.σ ρ f →
    (∀ θ ∈ Icc 0 (e.maxFreq U.σ), ‖f (e.path θ)‖ ≤ K) → |cauchyPart U.σ s f e| ≤ L * K := by
  have far (θ : ℝ) : min s (1 - s) ≤ ‖e.path θ - s‖ := by
    cases e
    · refine (min_le_right _ _).trans (le_trans ?_ (norm_sub_norm_le _ _))
      rw [Edge.path, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hs.1.le]
    · refine (min_le_left _ _).trans (le_trans ?_ (Complex.abs_re_le_norm _))
      rw [Edge.path, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im]
      simpa using le_abs_self s
  refine ⟨2 / (s * min s (1 - s)), fun ρ hρ K f hf bound => ?_⟩
  have side : e.dir * s < e.dir * e.corner := by cases e <;> simp [Edge.dir, Edge.corner, hs.1, hs.2]
  have pole := hf.integrand_pole (a := e.corner) (b := e.corner) hρ hs.1 fun h => side.ne (by rw [le_antisymm h.1 h.2])
  refine (hf.abs_cauchyPart_le hρ U.σ_mem hs e e.corner_mem side).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact pole.abs_fluxFrom_corner_le e U.σ_mem ⟨le_rfl, le_rfl⟩ fun θ hθ =>
    norm_div_sq_sub_sq_le (e.path_mem_quarter hθ) hs.1 (lt_min hs.1 (sub_pos.2 hs.2)) (far θ) (bound θ hθ)

/-- For each term, the integral over one of the edges can be moved to the term's contour without crossing the pole. It
is then hardly more than the term's excess. -/
theorem cauchyPart_le {s ε : ℝ} (hs : s ∈ Ioo 0 1) (hε : 0 < ε) : ∃ L > 0, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ ρ > 0, ∀ N K f,
    Admissible U.σ ρ f → U.Dominated e x N K f →
    |cauchyPart U.σ s f (if x < U.saddleWeight e s then e.other else e)| ≤ L * K * exp (ε * N) := by
  obtain ⟨L, hL, light⟩ := U.cauchyPart_le_of_light e hs hε
  obtain ⟨L', bulk⟩ := U.cauchyPart_le_of_edge e hs
  have hs' := Ioo_subset_Icc_self hs
  refine ⟨max L L', lt_max_of_lt_left hL, fun x hx ρ hρ N K f hf dom => ?_⟩
  have K₀ := mul_nonneg dom.const_nonneg (exp_pos (ε * N)).le
  rw [mul_assoc]
  rcases le_total x (U.dist e) with h | h
  · -- The weight of a light term tells on which side of the pole its saddle lies.
    have side := U.saddleWeight_lt_iff e (U.saddle_mem e ⟨hx.1, h⟩) hs'
    rw [U.saddleWeight_saddle e ⟨hx.1, h⟩] at side
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) K₀)
    refine light x ⟨hx.1, h⟩ _ ?_ ρ hρ _ f hf fun q => dom.norm_le_of_height_le
    split_ifs with lt
    · rw [Edge.dir_other]; linarith [side.1 lt]
    · exact not_lt.1 (mt side.2 lt)
  · rw [ite_eq_right ((U.saddleWeight_mem e hs').2.trans h).not_gt]
    refine (bulk ρ hρ _ f hf fun θ hθ => ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) K₀)
    exact dom.norm_le_of_height_le (e.path_mem_quarter hθ) (by linarith [U.height_path_le_level e ⟨h, hx.2⟩ hθ])

end Sheet

end DelsarteLimit
