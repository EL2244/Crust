import DelsarteLimit.Contours.Exponent

/-! # Leaving a saddle

From every saddle a short straight segment leads downhill into the quarter disc. Going straight up would do for an
ordinary saddle, but not for the degenerate one at the corner. A slant, which goes up by `2` and inwards by `1`, serves
for both. -/

open Set Metric Real Filter Topology

namespace DelsarteLimit

/-- The direction `a + i` is a slant from the real point `y` towards the middle of `[0, 1]`. -/
def SlantsInward (y a : ℝ) : Prop := a = 1 / 2 ∧ y ≤ 1 / 2 ∨ a = -1 / 2 ∧ 1 / 2 ≤ y

variable {y a t : ℝ}

theorem exists_slantsInward (y : ℝ) : ∃ a, SlantsInward y a :=
  (le_total y (1 / 2)).elim (fun h => ⟨_, .inl ⟨rfl, h⟩⟩) fun h => ⟨_, .inr ⟨rfl, h⟩⟩

theorem Edge.slantsInward (e : Edge) (near : |y - e.corner| < 1 / 2) : SlantsInward y (-e.dir / 2) := by
  rw [abs_lt] at near
  cases e <;> simp only [Edge.corner, Edge.dir] at near ⊢
  · exact .inr ⟨by norm_num, by linarith [near.1]⟩
  · exact .inl ⟨by norm_num, by linarith [near.2]⟩

theorem SlantsInward.steep (h : SlantsInward y a) (ht : 0 ≤ t) : 2 * |a * t| ≤ t := by
  rw [← le_div_iff₀' zero_lt_two, abs_le]
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith

/-- A short slant stays in the quarter disc. -/
theorem SlantsInward.mem_quarter (h : SlantsInward y a) (hy : y ∈ Icc 0 1) (ht : t ∈ Icc 0 (1 / 4)) :
    (y : ℂ) + ⟨a * t, t⟩ ∈ quarter := by
  obtain ⟨y₀, y₁⟩ := hy
  obtain ⟨t₀, t₁⟩ := ht
  refine ⟨show 0 ≤ y + a * t from ?_, by simpa using t₀, (sq_le_one_iff₀ (norm_nonneg _)).1 ?_⟩
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith

theorem norm_le_of_steep {v : ℂ} (h : 2 * |v.re| ≤ v.im) : ‖v‖ ≤ 2 * v.im := by
  have := Complex.norm_le_abs_re_add_abs_im v
  rw [abs_of_nonneg (a := v.im) (by linarith [abs_nonneg v.re])] at this
  linarith [abs_nonneg v.re]

/-- Along the slant away from a corner, both the square and the cube have the sign that we want. -/
theorem Edge.re_pow_slant (e : Edge) (t : ℝ) :
    ((⟨-e.dir / 2 * t, t⟩ : ℂ) ^ 2).re = -(3 / 4) * t ^ 2 ∧
      ((⟨-e.dir / 2 * t, t⟩ : ℂ) ^ 3).re = 11 / 8 * e.dir * t ^ 3 := by
  rw [sq (_ : ℂ), pow_three (_ : ℂ)]
  cases e <;> simp only [Complex.mul_re, Complex.mul_im, Edge.dir] <;> constructor <;> ring

namespace Sheet

variable (U : Sheet) (e : Edge)

/-- Taylor's formula for the height at the saddle, to second and to third order. -/
theorem height_le_taylor : ∃ r > 0, ∃ M > 0, ∀ x ∈ Icc 0 (U.dist e), ∀ v : ℂ, ‖v‖ ≤ r →
    U.height e x (U.saddle e x + v) ≤ U.level e x + U.saddleDeriv e 2 x / 2 * (v ^ 2).re + M * ‖v‖ ^ 3 ∧
    U.height e x (U.saddle e x + v) ≤
      U.level e x + U.saddleDeriv e 2 x / 2 * (v ^ 2).re + U.saddleDeriv e 3 x / 6 * (v ^ 3).re + M * ‖v‖ ^ 4 := by
  obtain ⟨r, hr, M, hM, jets⟩ := U.exists_jet e
  refine ⟨r, hr, M, hM, fun x hx v hv => ?_⟩
  have hs := U.saddle_mem e hx
  have jet := (jets _ hs).1 x (U.light_mem_unit e hx)
  have second := (le_abs_self _).trans (jet.taylor_re 0 3 (by omega) hv)
  have third := (le_abs_self _).trans (jet.taylor_re 0 4 le_rfl hv)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, re_exponent_zero, ← U.level_light e hx.2,
    U.exponent_one e x hs, U.saddleWeight_saddle e hx, sub_self, zero_mul, Complex.ofReal_re, zero_div,
    Nat.factorial_zero, Nat.factorial_two, show Nat.factorial 3 = 6 from rfl, Nat.cast_one, Nat.cast_ofNat, pow_zero,
    Complex.one_re] at second third
  unfold saddleDeriv
  constructor <;> linarith

/-- Away from the limiting weight, the height falls quadratically in a whole cone above the saddle. -/
theorem descent_of_lt {x₁ : ℝ} (hx : x₁ < U.dist e) :
    ∃ c > 0, ∃ h > 0, ∀ x ∈ Icc 0 x₁, ∀ v : ℂ, 2 * |v.re| ≤ v.im → v.im ≤ h →
      U.height e x (U.saddle e x + v) ≤ U.level e x - c * v.im ^ 2 := by
  obtain ⟨r, hr, M, hM, taylor⟩ := U.height_le_taylor e
  obtain ⟨c, hc, convex⟩ := isCompact_Icc.exists_forall_le'
    ((U.continuousOn_saddleDeriv e 2).mono (Icc_subset_Icc_right hx.le))
    fun x h => U.saddleDeriv_two_pos e ⟨h.1, h.2.trans_lt hx⟩
  refine ⟨c / 4, by positivity, min (r / 2) (c / 64 / M), by positivity, fun x h v steep low => ?_⟩
  rw [le_min_iff, le_div_iff₀ hM] at low
  have norm := norm_le_of_steep steep
  have square : (v ^ 2).re ≤ -(3 / 4) * v.im ^ 2 := by
    rw [sq, Complex.mul_re, ← abs_mul_abs_self v.re]
    nlinarith [abs_nonneg v.re]
  have error : M * ‖v‖ ^ 3 ≤ M * (2 * v.im) ^ 3 := by gcongr
  linarith [(taylor x ⟨h.1, h.2.trans hx.le⟩ v (by linarith)).1,
    mul_le_mul_of_nonneg_left square (hc.le.trans (convex x h)),
    mul_le_mul_of_nonneg_right (convex x h) (sq_nonneg v.im), mul_le_mul_of_nonneg_right low.2 (sq_nonneg v.im)]

/-- Near the limiting weight, the height falls at least cubically along the slant away from the corner. -/
theorem descent_near_dist : ∃ c > 0, ∃ h > 0, ∀ᶠ x in 𝓝[Icc 0 (U.dist e)] U.dist e, ∀ t ∈ Icc 0 h,
    U.height e x (U.saddle e x + ⟨-e.dir / 2 * t, t⟩) ≤ U.level e x - c * t ^ 3 := by
  obtain ⟨r, hr, M, hM, taylor⟩ := U.height_le_taylor e
  obtain ⟨c, hc, lt⟩ := exists_between (neg_pos.2 (U.saddleDeriv_three_dist e))
  refine ⟨c / 8, by positivity, min (r / 2) (c / 256 / M), by positivity, ?_⟩
  -- The cubic term goes down at a definite rate, and the quadratic term can only help.
  have continuous := (U.continuousOn_saddleDeriv e 3 _ ⟨(U.dist_mem e).1.le, le_rfl⟩).tendsto.const_mul e.dir
  filter_upwards [continuous.eventually_le_const (lt_neg.1 lt), self_mem_nhdsWithin] with x three hx t ⟨t₀, low⟩
  rw [le_min_iff, le_div_iff₀ hM] at low
  have two : 0 ≤ U.saddleDeriv e 2 x := by
    rcases hx.2.eq_or_lt with h | h
    · rw [h, saddleDeriv_two_dist]
    · exact (U.saddleDeriv_two_pos e ⟨hx.1, h⟩).le
  have norm : ‖(⟨-e.dir / 2 * t, t⟩ : ℂ)‖ ≤ 2 * t :=
    norm_le_of_steep ((e.slantsInward (y := e.corner) (by simp)).steep t₀)
  obtain ⟨square, cube⟩ := e.re_pow_slant t
  generalize (⟨-e.dir / 2 * t, t⟩ : ℂ) = v at norm square cube ⊢
  replace taylor := (taylor x hx v (by linarith)).2
  rw [square, cube] at taylor
  have error : M * ‖v‖ ^ 4 ≤ M * (2 * t) ^ 4 := by gcongr
  have t₃ := pow_nonneg t₀ 3
  linarith [mul_nonneg two (sq_nonneg t), mul_le_mul_of_nonneg_right three t₃, mul_le_mul_of_nonneg_right low.2 t₃,
    mul_nonneg hc.le t₃]

/-- So from every saddle, the height falls at least cubically along a slant. -/
theorem exists_falling_slant : ∃ c > 0, ∃ h > 0, ∀ x ∈ Icc 0 (U.dist e), ∃ a, SlantsInward (U.saddle e x) a ∧
    ∀ t ∈ Icc 0 h, U.height e x (U.saddle e x + ⟨a * t, t⟩) ≤ U.level e x - c * t ^ 3 := by
  obtain ⟨c₁, hc₁, h₁, hh₁, cubic⟩ := U.descent_near_dist e
  obtain ⟨δ, hδ, near⟩ := Metric.mem_nhdsWithin_iff.1 (cubic.and
    (Metric.tendsto_nhds.1 (U.continuousOn_saddle e _ ⟨(U.dist_mem e).1.le, le_rfl⟩).tendsto (1 / 2) (by norm_num)))
  obtain ⟨c₂, hc₂, h₂, hh₂, quadratic⟩ := U.descent_of_lt e (sub_lt_self _ hδ)
  refine ⟨min c₁ c₂, by positivity, min h₁ (min h₂ 1), by positivity, fun x hx => ?_⟩
  simp only [mem_Icc, le_min_iff]
  rcases le_or_gt x (U.dist e - δ) with le | gt
  · obtain ⟨a, inward⟩ := exists_slantsInward (U.saddle e x)
    refine ⟨a, inward, fun t ⟨t₀, _, short, t₁⟩ => (quadratic x ⟨hx.1, le⟩ ⟨a * t, t⟩ (inward.steep t₀) short).trans ?_⟩
    exact sub_le_sub_left
      (mul_le_mul (min_le_right _ _) (pow_le_pow_of_le_one t₀ t₁ (by omega)) (pow_nonneg t₀ 3) hc₂.le) _
  · obtain ⟨falls, close⟩ := near ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2], hx⟩
    rw [saddle_dist, Real.dist_eq] at close
    refine ⟨_, e.slantsInward close, fun t ⟨t₀, short, _⟩ => (falls t ⟨t₀, short⟩).trans ?_⟩
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg t₀ 3)) _

/-- Within any distance `r` of its saddle, a contour can descend by a fixed amount without rising above the saddle. -/
theorem exists_descent {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ x ∈ Icc 0 (U.dist e), ∃ p ∈ quarter, ‖p - U.saddle e x‖ < r ∧ U.height e x p ≤ U.level e x - d ∧
      ∀ t ∈ Icc (0 : ℝ) 1, U.height e x (U.saddle e x + t * (p - U.saddle e x)) ≤ U.level e x := by
  obtain ⟨c, hc, h₁, hh₁, slant⟩ := U.exists_falling_slant e
  obtain ⟨h, hh, small⟩ := exists_between (show 0 < min h₁ (min (r / 2) (1 / 4)) by positivity)
  obtain ⟨short, near, inside⟩ : h < h₁ ∧ h < r / 2 ∧ h < 1 / 4 := by simpa only [lt_min_iff] using small
  refine ⟨c * h ^ 3, by positivity, fun x hx => ?_⟩
  obtain ⟨a, inward, falls⟩ := slant x hx
  refine ⟨_, inward.mem_quarter (U.saddle_mem e hx) ⟨hh.le, inside.le⟩, ?_, falls h ⟨hh.le, short.le⟩, fun t ht => ?_⟩
  · rw [add_sub_cancel_left]
    exact (norm_le_of_steep (inward.steep hh.le)).trans_lt (show 2 * h < r by linarith)
  · have th : 0 ≤ t * h := mul_nonneg ht.1 hh.le
    have scaled : (t : ℂ) * ⟨a * h, h⟩ = ⟨a * (t * h), t * h⟩ := Complex.ext (by simp; ring) (by simp)
    rw [add_sub_cancel_left, scaled]
    exact (falls _ ⟨th, (mul_le_of_le_one_left hh.le ht.2).trans short.le⟩).trans
      (sub_le_self _ (mul_nonneg hc.le (pow_nonneg th 3)))

end Sheet

end DelsarteLimit
