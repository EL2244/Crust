import DelsarteLimit.Excess.Cancellation

/-! # The largest excess is not attained near the bulk (Proposition 10.4, Step 3)

A bulk term reaches its ceiling at the real point that stands for its weight. If that point is in the ring, or on its
edge, we use Step 2 there or nearby. If it is beyond the ring, the identity itself compares the term with the other
side. -/

noncomputable section

open Set Real Filter Topology

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge) {s x M : ℝ}

/-- The weight that a real point stands for. -/
def pointWeight (s : ℝ) : ℝ := ‖U.P₁ e s‖ / (‖U.P₀ e s‖ + ‖U.P₁ e s‖)

/-- The weight that the far corner of the ring stands for. -/
theorem pointWeight_other : 1 - 2 * U.pointWeight e e.other.corner = U.dist e.other / (1 - U.dist e.other) := by
  have mem := e.other.corner_mem
  have := U.norm_P₀_pos e (ofReal_mem_quarter mem)
  have := rpow_pos_of_pos two_pos (-U.rate e)
  rw [← U.norm_P₀_corner, ← U.norm_P₁_corner, (U.norm_P₀_other e mem).1, (U.norm_P₀_other e mem).2, pointWeight]
  field_simp
  ring

/-- Every real point of the ring stands for a bulk weight. -/
theorem dist_le_pointWeight (hs : s ∈ Icc 0 1) : U.dist e ≤ U.pointWeight e s := by
  obtain ⟨w₀, w₁⟩ := U.saddleWeight_mem e hs
  obtain ⟨d₀, d₁⟩ := U.dist_mem e
  have corner := U.saddleWeight_corner e
  have p₀ := U.norm_P₀_pos e (ofReal_mem_quarter hs)
  have p₁ := U.norm_P₁_pos e (ofReal_mem_quarter hs)
  have h₀ : ‖U.P₀ e s‖ ≤ 1 - U.dist e := (log_le_log_iff p₀ (by linarith)).1 (by
    simpa [height, norm_P₀_corner] using U.height_le e hs e.corner_mem w₀ (by linarith))
  have h₁ : U.dist e ≤ ‖U.P₁ e s‖ := (log_le_log_iff d₀ p₁).1 (by
    simpa [height, norm_P₁_corner] using U.height_ge e (x := 1) hs e.corner_mem (by linarith) (by linarith))
  rw [pointWeight, le_div_iff₀ (add_pos p₀ p₁)]
  nlinarith

/-- At the point that stands for its weight, a bulk term is as far above its level as the other side's zeroth term
is. -/
theorem height_pointWeight (hs : s ∈ Icc 0 1) :
    U.height e (U.pointWeight e s) s - U.level e (U.pointWeight e s) = U.height e.other 0 s - U.level e.other 0 := by
  have h₀ := U.norm_P₀_pos e (ofReal_mem_quarter hs)
  have h₁ := U.norm_P₁_pos e (ofReal_mem_quarter hs)
  have l₁ : log (U.pointWeight e s) = _ := log_div h₁.ne' (add_pos h₀ h₁).ne'
  have l₀ : log (1 - U.pointWeight e s) = log ‖U.P₀ e s‖ - log (‖U.P₀ e s‖ + ‖U.P₁ e s‖) := by
    rw [← log_div h₀.ne' (add_pos h₀ h₁).ne', pointWeight]; congr 1; field_simp; ring
  rw [U.level_bulk e (U.dist_le_pointWeight e hs), level_other_zero, height, height, (U.norm_P₀_other e hs).1, l₀, l₁,
    log_mul (by positivity) (by positivity), log_rpow two_pos]
  ring

/-- The allowances of the light terms join continuously on to those of the bulk. -/
theorem continuousAt_level (hx : x ∈ Icc (U.dist e) (1 / 2)) : ContinuousAt (U.level e) x := by
  have pos := (U.dist_mem e).1
  have x₀ := pos.trans_le hx.1
  have light : Tendsto (fun y => U.level e (min y (U.dist e))) (𝓝 x) (𝓝 (U.level e (U.dist e))) :=
    Tendsto.comp (U.continuousOn_level e _ ⟨pos.le, le_rfl⟩) (tendsto_nhdsWithin_iff.2
      ⟨by simpa only [id, min_eq_right hx.1] using (tendsto_id (x := 𝓝 x)).min (tendsto_const_nhds (x := U.dist e)),
        (lt_mem_nhds x₀).mono fun y hy => ⟨le_min hy.le pos.le, min_le_right _ _⟩⟩)
  have max : Tendsto (fun y => max y (U.dist e)) (𝓝 x) (𝓝 x) := by
    simpa only [id, max_eq_left hx.1] using (tendsto_id (x := 𝓝 x)).max (tendsto_const_nhds (x := U.dist e))
  have bulk := (max.mul (max.log x₀.ne')).add ((max.const_sub 1).mul ((max.const_sub 1).log (by linarith [hx.2])))
  have sum := (light.add bulk).sub_const (U.level e (U.dist e))
  rw [add_sub_cancel_left, ← U.level_bulk e hx.1] at sum
  refine sum.congr fun y => ?_
  rw [← U.level_bulk e (le_max_right _ _)]
  rcases le_total y (U.dist e) with h | h <;> simp [h]

/-- Beyond the ring, every term of the other side is exponentially smaller than `K`. For the outer edge this is the
paper's `B(a) ≺ e^(N M)`. -/
theorem other_term_le_of_far (hM : 0 < M) :
    ∃ c > 0, ∀ N (I : U.Identity N) K, I.Bounded M K → ∀ t, |t| ≤ U.dist e.other / (1 - U.dist e.other) → ∀ i ≤ N,
      I.coeff e.other i * (((2 : ℝ) ^ (-U.rate e)) ^ (N - i) * ((2 : ℝ) ^ (-U.rate e) * t) ^ i) ≤
        K * exp (-c * N) := by
  obtain ⟨c, hc, light⟩ := U.light_le e.other hM
  obtain ⟨a, margin⟩ := U.exists_margin
  have d₀ := (U.dist_mem e.other).1
  have d₁ : 0 < 1 - U.dist e.other := by linarith [(U.dist_mem e.other).2]
  -- At the far corner, the sheet is some `g > 0` below the ceiling of the side `e`.
  have rise := sub_pos.2 (U.level_lt_height e.other ⟨le_rfl, d₀.le⟩ e.other.corner_mem
    (by rw [U.saddleWeight_corner]; exact d₀.ne'))
  generalize hg : U.height e.other 0 e.other.corner - U.level e.other 0 = g at rise
  refine ⟨min c g, lt_min hc rise, fun N I K h t ht i hi => ?_⟩
  have hN := h.length_pos
  have hK := h.pos
  have nonneg := I.nonneg e.other i
  have κ := rpow_pos_of_pos two_pos (-U.rate e)
  have level := U.level_other_zero e
  rw [← log_rpow two_pos] at level
  generalize (2 : ℝ) ^ (-U.rate e) = k at *
  calc _ ≤ I.coeff e.other i * exp (N * U.height e.other (e.other.order N i) e.other.corner) * exp (-g * N) := by
        -- The term is largest at that corner.
        have power : (k * t) ^ i ≤ (k * (U.dist e.other / (1 - U.dist e.other))) ^ i :=
          (le_abs_self _).trans (by rw [abs_pow, abs_mul, abs_of_pos κ]; gcongr)
        have order := (margin.tame _ (ofReal_mem_quarter e.other.corner_mem)).height_le_order (j := i) e.other hN
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left power (by positivity)).trans ?_) nonneg
        rw [pow_mul_pow_eq_exp κ (by positivity) hN hi, ← exp_add, exp_le_exp, log_mul κ.ne' (by positivity),
          log_div d₀.ne' d₁.ne']
        rw [height, norm_P₀_corner, norm_P₁_corner] at order hg
        rw [← hg, level]
        linarith [mul_le_mul_of_nonneg_left order (N.cast_nonneg (α := ℝ))]
    _ ≤ _ := by
        rcases le_total (e.other.order N i) (U.dist e.other) with le | ge
        · -- A light term is small there by Step 1.
          have small := light N I K h _ e.other.corner_mem i hi (by rwa [U.saddleWeight_corner])
          refine (mul_le_mul_of_nonneg_right small (exp_pos _).le).trans ?_
          rw [hg, mul_assoc, ← exp_add]
          gcongr
          nlinarith [min_le_left c g, N.cast_nonneg (α := ℝ)]
        · -- A bulk term has the corner on its contour.
          have below := U.height_path_le_level e.other ⟨ge, (e.other.order_mem hN hi).2⟩ (U.zero_mem_freq _)
          rw [Edge.path_zero] at below
          gcongr
          · exact le_trans (by rw [Identity.excess]; gcongr) (h.le _ i hi)
          · exact min_le_right c g

/-- A bulk term whose point lies beyond the ring falls exponentially short of the largest excess. -/
theorem excess_le_of_far (hM : 0 < M) : ∃ c > 0, ∀ N (I : U.Identity N) K, I.Bounded M K → ∀ j ≤ N,
    U.pointWeight e e.other.corner ≤ e.order N j → I.excess e j ≤ (N + 1) * (K * exp (-c * N)) := by
  obtain ⟨c, hc, other⟩ := U.other_term_le_of_far e hM
  refine ⟨c, hc, fun N I K h j hj far => ?_⟩
  have bulk := (U.dist_le_pointWeight e e.other.corner_mem).trans far
  have hN := h.length_pos
  have half := (e.order_mem hN hj).2
  have pos := (U.dist_mem e).1.trans_le bulk
  -- The excess is the value of the term at a point `(1 - ξ, ξ)`.
  obtain ⟨ξ, ξ₀, ξ₁, near, value⟩ : ∃ ξ : ℝ, 0 < ξ ∧ 0 < 1 - ξ ∧ |1 - ξ - ξ| ≤ 1 - 2 * e.order N j ∧
      U.level e (e.order N j) = (1 - j / N) * log (1 - ξ) + j / N * log ξ := by
    rw [U.level_bulk e bulk]
    rcases e.order_cases hN j with ⟨-, -, eq⟩ | ⟨-, -, ⟨-, eq⟩ | ⟨-, eq⟩⟩
    · exact ⟨j / N, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by rw [eq, add_comm]⟩
    · exact ⟨j / N, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by rw [eq, sub_sub_cancel]⟩
    · exact ⟨1 / 2, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by rw [eq, sub_half]; ring⟩
  -- At that point all the terms of its side are positive, and all those of the other side are small.
  have small (i) (hi : i ∈ Finset.range (N + 1)) :=
    other N I K h (1 - ξ - ξ) (by linarith [U.pointWeight_other e]) i (by grind)
  have identity := I.sum_eq e (1 - ξ : ℝ) ξ
  generalize (2 : ℝ) ^ (-U.rate e) = k at small identity
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_inj, sub_add_cancel, mul_one] at identity
  rw [Identity.excess, value, ← pow_mul_pow_eq_exp ξ₁ ξ₀ hN hj]
  refine (Finset.single_le_sum (f := fun j => I.coeff e j * ((1 - ξ) ^ (N - j) * ξ ^ j))
    (fun i _ => mul_nonneg (I.nonneg e i) (by positivity)) (show j ∈ Finset.range (N + 1) by grind)).trans ?_
  simpa [identity] using Finset.sum_le_sum small

/-- For the other bulk terms there is a real point of the ring where Step 2 gives a strict gain. -/
theorem exists_gain {c : ℝ} (hc : 0 < c) (hx : x ∈ Icc (U.dist e) (U.pointWeight e e.other.corner)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, 0 < U.height e x s - U.level e x ∧
      U.height e.other 0 s - U.level e.other 0 - c < U.height e x s - U.level e x := by
  have corner : U.pointWeight e e.corner = U.dist e := by simp [pointWeight, norm_P₀_corner, norm_P₁_corner]
  have continuous : ContinuousOn (U.pointWeight e) (Icc 0 1) := fun s hs => by
    have h₀ := (((U.regular₀ e).continuousAt U.ρ_pos hs).comp Complex.continuous_ofReal.continuousAt).norm
    have h₁ := (((U.regular₁ e).continuousAt U.ρ_pos hs).comp Complex.continuous_ofReal.continuousAt).norm
    exact (h₁.div (h₀.add h₁)
      (add_pos (U.norm_P₀_pos e (ofReal_mem_quarter hs))
        (U.norm_P₁_pos e (ofReal_mem_quarter hs))).ne').continuousWithinAt
  -- Some real point `t` stands for the weight `x`. Near it the term is above the bound of Step 1.
  obtain ⟨t, ht, eq⟩ :=
    isPreconnected_Icc.intermediate_value e.corner_mem e.other.corner_mem continuous (corner.symm ▸ hx)
  have touch := U.height_pointWeight e ht
  rw [eq] at touch
  have own := (U.hasDerivAt_height e x ht).continuousAt.tendsto.sub_const (U.level e x)
  have gain :=
    (((U.hasDerivAt_height e.other 0 ht).continuousAt.tendsto.sub_const (U.level e.other 0)).sub_const c).eventually_lt
      own (by linarith)
  -- Near it the term is also above the sheet, except at `t` itself if that is the corner.
  have above : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Ioo 0 1 → 0 < U.height e x s - U.level e x := by
    by_cases h : t = e.corner
    · obtain rfl : U.dist e = x := by rw [← eq, h, corner]
      exact .of_forall fun s hs => sub_pos.2 (U.level_lt_height e ⟨(U.dist_mem e).1.le, le_rfl⟩ (Ioo_subset_Icc_self hs)
        (U.saddleWeight_lt_dist e (Ioo_subset_Icc_self hs) (by cases e; exacts [hs.2.ne, hs.1.ne'])).ne)
    · refine (tendsto_const_nhds.eventually_lt own ?_).mono fun s hs _ => hs
      rw [touch, sub_pos]
      exact U.level_lt_height _ ⟨le_rfl, (U.dist_mem _).1.le⟩ ht fun zero => h (by
        simpa using U.injOn_saddleWeight e.other ht e.other.other.corner_mem (zero.trans (U.saddleWeight_other _).symm))
  -- So we take a point close to `t` and strictly inside the ring.
  have inside : ∃ᶠ s in 𝓝 t, s ∈ Ioo 0 1 := mem_closure_iff_frequently.1 (by rwa [closure_Ioo zero_ne_one])
  obtain ⟨s, hs, h₁, h₂⟩ := (inside.and_eventually (above.and gain)).exists
  exact ⟨s, hs, h₁ hs, h₂⟩

/-- The largest excess is not attained near any one bulk weight. -/
theorem excess_le_near (hM : 0 < M) (hx : x ∈ Icc (U.dist e) (1 / 2)) : ∃ η > 0, ∃ V ∈ 𝓝 x, ∀ᶠ N in atTop,
    ∀ (I : U.Identity N) K, I.Bounded M K → ∀ j ≤ N, e.order N j ∈ V → I.excess e j ≤ K * exp (-η * N) := by
  rcases lt_or_ge (U.pointWeight e e.other.corner) x with far | near
  · obtain ⟨c, hc, bound⟩ := U.excess_le_of_far e hM
    refine ⟨c / 2, half_pos hc, _, Ioi_mem_nhds far, ?_⟩
    filter_upwards [eventually_poly_le_exp 1 1 (half_pos hc)] with N poly I K h j hj mem
    have := h.pos
    calc _ ≤ exp (c / 2 * N) * (K * exp (-c * N)) := (bound N I K h j hj (le_of_lt mem)).trans (by gcongr; linarith)
      _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring
  -- At the point `s`, Step 2 allows the exponent `g`, and a term of excess `K` would have more than `g'`.
  obtain ⟨c, hc, bound⟩ := U.bulk_le e hM
  obtain ⟨s, hs, gain⟩ := U.exists_gain e hc ⟨hx.1, near⟩
  obtain ⟨g, lt, gain⟩ := exists_between (max_lt_iff.2 gain)
  obtain ⟨g', gap, gain⟩ := exists_between gain
  -- This remains true for the weights near `x`.
  have height : ContinuousAt (fun y => U.height e y s) x := by unfold height; fun_prop
  have inside : x ∈ Ioo (U.saddleWeight e s) (1 / 2) := by
    refine ⟨(U.saddleWeight_lt_dist e (Ioo_subset_Icc_self hs)
      (by cases e; exacts [hs.2.ne, hs.1.ne'])).trans_le hx.1, ?_⟩
    obtain ⟨d₀, d₁⟩ := U.dist_mem e.other
    linarith [U.pointWeight_other e, div_pos d₀ (show 0 < 1 - U.dist e.other by linarith)]
  refine ⟨g' - g, sub_pos.2 gap, _,
    (tendsto_const_nhds.eventually_lt (height.sub (U.continuousAt_level e hx)) gain).and
      (Ioo_mem_nhds inside.1 inside.2), ?_⟩
  filter_upwards [bound s hs g (max_lt_iff.1 lt).1 (max_lt_iff.1 lt).2] with N bound I K h j hj mem
  have := I.nonneg e j
  calc _ ≤ I.coeff e j * exp (N * U.height e (e.order N j) s) * exp (-g' * N) := by
        rw [Identity.excess, mul_assoc, ← exp_add]
        gcongr
        have : g' < U.height e (e.order N j) s - U.level e (e.order N j) := mem.1
        nlinarith [N.cast_nonneg (α := ℝ)]
    _ ≤ K * exp (N * g) * exp (-g' * N) := mul_le_mul_of_nonneg_right (bound I K h j hj mem.2) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Every term in or near the bulk falls exponentially short of the largest excess. -/
theorem excess_bulk_le (hM : 0 < M) : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ N in atTop, ∀ (I : U.Identity N) K, I.Bounded M K → ∀ j ≤ N,
    U.dist e - η ≤ e.order N j → I.excess e j ≤ K * exp (-η * N) := by
  -- Finitely many of those neighbourhoods cover the bulk, and reach some distance `r` below it.
  choose η pos V near bound using fun x : Icc (U.dist e) (1 / 2) => U.excess_le_near e hM x.2
  obtain ⟨t, cover⟩ := (isCompact_Icc (a := U.dist e) (b := 1 / 2)).elim_finite_subcover (fun x => interior (V x))
    (fun _ => isOpen_interior) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (near ⟨x, hx⟩)⟩
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.1
    (isOpen_iUnion fun x => isOpen_iUnion fun _ : x ∈ t => isOpen_interior (s := V x)) _
    (cover ⟨le_rfl, (U.dist_mem e).2.le⟩)
  filter_upwards [nhdsWithin_le_nhds ((eventually_all_finset t).2 fun x _ => gt_mem_nhds (pos x)),
    nhdsWithin_le_nhds (gt_mem_nhds hr)] with ε small (lt : ε < r)
  filter_upwards [(eventually_all_finset t).2 fun x _ => bound x] with N bound I K h j hj bulk
  obtain ⟨x, hx, mem⟩ : ∃ x, ∃ _ : x ∈ t, e.order N j ∈ interior (V x) := by
    rcases le_total (U.dist e) (e.order N j) with le | ge
    · exact mem_iUnion₂.1 (cover ⟨le, (e.order_mem h.length_pos hj).2⟩)
    · exact mem_iUnion₂.1 (ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
  have := h.pos
  exact (bound x hx I K h j hj (interior_subset mem)).trans (by gcongr; exact (small x hx).le)

end DelsarteLimit.Sheet
