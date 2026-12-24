import DelsarteLimit.Contours.Valley
import DelsarteLimit.Sheet.RealAxis

/-! # From below the saddle to the cut

Once the contour of a light term is a little below its saddle, it can stay below for the rest of the way. We check that
the height is a landscape of the kind in `Valley.lean`, and use compactness to bound the length of the way for all
weights at once. -/

open Set Metric Real Filter Topology InnerProductSpace

namespace DelsarteLimit

/-- On a compact set, a constant that can be chosen locally can be chosen globally. -/
theorem exists_uniform_bound {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {P : ℝ → X → Prop}
    (mono : ∀ x ∈ K, ∀ L L', L ≤ L' → P L x → P L' x) (h : ∀ x ∈ K, ∃ L, ∀ᶠ y in 𝓝[K] x, P L y) :
    ∃ L > 0, ∀ x ∈ K, P L x := by
  have large : ∀ᶠ L in atTop, ∀ x ∈ K, x ∈ K → P L x := by
    refine hK.induction_on (p := fun S => ∀ᶠ L in atTop, ∀ x ∈ S, x ∈ K → P L x) (by simp)
      (fun S T sub hT => hT.mono fun _ h x hx => h x (sub hx))
      (fun S T hS hT => (hS.and hT).mono fun _ h x hx => hx.elim (h.1 x) (h.2 x)) fun x hx => ?_
    obtain ⟨L, hL⟩ := h x hx
    exact ⟨_, hL, (eventually_ge_atTop L).mono fun L' le y hy mem => mono y mem L L' le hy⟩
  exact ((eventually_gt_atTop 0).and (large.mono fun _ h x hx => h x hx hx)).exists

/-- The function `(1 - a)^(1 - x) a^x` decreases once `a` has passed `x`. -/
theorem log_monomial_le_of_le {x a b : ℝ} (a₀ : 0 < a) (hx : x ≤ a) (ab : a ≤ b) (b₁ : b < 1) :
    (1 - x) * log (1 - b) + x * log b ≤ (1 - x) * log (1 - a) + x * log a := by
  have tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * (log b - log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rwa [log_div hb.ne' ha.ne', mul_sub a (b / a), mul_div_cancel₀ _ ha.ne', mul_one] at this
  linarith [tangent a₀ (a₀.trans_le ab), tangent (sub_pos.2 (ab.trans_lt b₁)) (sub_pos.2 b₁),
    mul_le_mul_of_nonneg_left (log_le_log a₀ ab) (sub_nonneg.2 hx),
    mul_le_mul_of_nonneg_left (log_le_log (sub_pos.2 b₁) (sub_le_sub_left ab 1)) (sub_nonneg.2 hx)]

namespace Sheet

variable (U : Sheet) (e : Edge) {x d : ℝ} {q : ℂ}

/-- The height is harmonic, and so the minimum principle applies to it. -/
theorem harmonicOnNhd_height (x : ℝ) : HarmonicOnNhd (U.height e x) openQuarter := fun q hq => by
  have mem := openQuarter_subset_quarter hq
  have near := isOpen_extendedHalfDisc.mem_nhds (halfDisc_subset (ρ := U.ρ) hq.1)
  have h₀ := ((U.regular₀ e).differentiableOn.analyticAt near).harmonicAt_log_norm (U.P₀_ne_zero e mem)
  have h₁ := ((U.regular₁ e).differentiableOn.analyticAt near).harmonicAt_log_norm (U.P₁_ne_zero e q mem)
  exact (h₀.const_smul (c := 1 - x)).add (h₁.const_smul (c := x))

/-- A light term falls along both edges. -/
theorem antitoneOn_height_path (hx : x ∈ Icc 0 (U.dist e)) (e' : Edge) :
    AntitoneOn (fun θ => U.height e x (e'.path θ)) (Icc 0 (e'.maxFreq U.σ)) := by
  rcases e.eq_or_eq_other e' with h | h <;> rw [h]
  · -- Along its own edge, the weight that the point stands for moves away from `x`.
    intro θ hθ θ' hθ' le
    simp only [U.height_path e x hθ, U.height_path e x hθ']
    linarith [log_monomial_le_of_le (U.edgeWeight_mem_Ioo e hθ).1 (hx.2.trans (U.edgeWeight_mem e hθ).1)
      ((U.edgeWeight_strictMonoOn e).monotoneOn hθ hθ' le) (U.edgeWeight_mem_Ioo e hθ').2]
  · exact U.antitoneOn_other e x hx

theorem continuousOn_height_sub_level :
    ContinuousOn (fun v : ℝ × ℂ => U.height e v.1 v.2 - U.level e v.1) (Icc 0 (U.dist e) ×ˢ quarter) := by
  have h (y : ℝ) : ContinuousOn (fun v : ℝ × ℂ => U.height e y v.2) (Icc 0 (U.dist e) ×ˢ quarter) :=
    (U.continuousOn_height e y).comp continuous_snd.continuousOn fun _ hv => hv.2
  refine .sub ?_ ((U.continuousOn_level e).comp continuous_fst.continuousOn fun _ hv => hv.1)
  exact (((continuous_const.sub continuous_fst).continuousOn.mul (h 0)).add
    (continuous_fst.continuousOn.mul (h 1))).congr fun v _ => U.height_eq e v.1 v.2

/-- The height above the saddle is uniformly continuous in the weight and the point. -/
theorem exists_height_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc 0 (U.dist e), ∀ y ∈ Icc 0 (U.dist e), |x - y| < δ → ∀ p ∈ quarter, ∀ q ∈ quarter, ‖p - q‖ < δ →
      U.height e x p - U.level e x < U.height e y q - U.level e y + ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_quarter).uniformContinuousOn_of_continuous (U.continuousOn_height_sub_level e)) ε hε
  refine ⟨δ, hδ, fun x hx y hy xy p hp q hq pq => ?_⟩
  have := h (x, p) ⟨hx, hp⟩ (y, q) ⟨hy, hq⟩ (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact max_lt xy pq)
  linarith [(Real.sub_le_dist _ _).trans_lt this]

/-- The way to the cut from one deep point serves for all nearby points and weights. -/
theorem fluxFrom_le_near_deep (hd : 0 < d) (hx : x ∈ Icc 0 (U.dist e)) (hq : q ∈ quarter)
    (deep : U.height e x q ≤ U.level e x - d) :
    ∃ L, ∃ δ > 0, ∀ y ∈ Icc 0 (U.dist e), |y - x| < δ → ∀ p ∈ quarter, p ∈ ball q δ → ∀ a b f K, Integrand U.σ a b f →
      (∀ z ∈ quarter, U.height e y z ≤ U.level e y - d / 2 → ‖f z‖ ≤ K) → |fluxFrom U.σ f p| ≤ L * K := by
  obtain ⟨δ, hδ, close⟩ := U.exists_height_close e (show 0 < d / 4 by positivity)
  -- Flood the landscape of weight `x` to `3 d / 4` below the saddle. That covers the disc of radius `δ` around `q`.
  have dry (s : ℝ) (hs : s ∈ Icc 0 1) : U.level e x - 3 * d / 4 ≤ U.height e x s := by
    linarith [U.level_le_height e hx hs]
  have wet {z} (hz : z ∈ quarter) (near : z ∈ ball q δ) : z ∈ flooded (U.height e x) (U.level e x - 3 * d / 4) :=
    ⟨hz, by linarith [close x hx x hx (by simpa using hδ) z hz q hq (by rwa [← dist_eq_norm])]⟩
  have centre := wet hq (mem_ball_self hδ)
  obtain ⟨L, drains⟩ := drains_of_flooded U.σ_mem (U.continuousOn_height e x) (U.harmonicOnNhd_height e x)
    dry (U.antitoneOn_height_path e hx) centre
  refine ⟨2 + L, δ, hδ, fun y hy yx p hp near a b f K hf bound => ?_⟩
  have lake (z) (hz : z ∈ flooded (U.height e x) (U.level e x - 3 * d / 4)) : ‖f z‖ ≤ K :=
    bound z hz.1 (by linarith [hz.2, close y hy x hx yx z hz.1 z hz.1 (by simpa using hδ)])
  -- Step from `p` to `q`, and follow the water from there.
  have step := hf.abs_fluxFrom_le U.σ_mem (mem_region_of_im_pos hp (im_pos_of_flooded dry (wet hp near)))
    (mem_region_of_im_pos hq (im_pos_of_flooded dry centre)) fun t ht => lake _ <|
      wet (segment_mem_quarter hp hq ht) ((convex_ball q δ).add_ofReal_mul_sub_mem near (mem_ball_self hδ) ht)
  have K₀ : 0 ≤ K := (norm_nonneg _).trans (lake q centre)
  linarith [drains a b f K hf lake, mul_le_mul_of_nonneg_left (norm_sub_le_two hq hp) K₀]

/-- From a point at depth `d` below the saddle, a path of bounded length leads to the cut at depth at least `d / 2`. -/
theorem fluxFrom_le_of_deep (hd : 0 < d) :
    ∃ L > 0, ∀ x ∈ Icc 0 (U.dist e), ∀ p ∈ quarter, U.height e x p ≤ U.level e x - d → ∀ a b f K, Integrand U.σ a b f →
      (∀ q ∈ quarter, U.height e x q ≤ U.level e x - d / 2 → ‖f q‖ ≤ K) → |fluxFrom U.σ f p| ≤ L * K := by
  -- The pairs of a weight and a point form a compact set, so it is enough to find `L` near each of them.
  suffices h : ∃ L > 0, ∀ v ∈ Icc 0 (U.dist e) ×ˢ quarter, U.height e v.1 v.2 ≤ U.level e v.1 - d →
      ∀ a b f K, Integrand U.σ a b f → (∀ q ∈ quarter, U.height e v.1 q ≤ U.level e v.1 - d / 2 → ‖f q‖ ≤ K) →
        |fluxFrom U.σ f v.2| ≤ L * K from h.imp fun L h => ⟨h.1, fun x hx p hp => h.2 (x, p) ⟨hx, hp⟩⟩
  refine exists_uniform_bound (isCompact_Icc.prod isCompact_quarter) ?_ ?_
  · intro v hv L L' le h deep a b f K hf bound
    have K₀ : 0 ≤ K := (norm_nonneg _).trans (bound _ hv.2 (by linarith))
    exact (h deep a b f K hf bound).trans (mul_le_mul_of_nonneg_right le K₀)
  intro v hv
  rcases le_or_gt (U.height e v.1 v.2) (U.level e v.1 - d) with deep | shallow
  · obtain ⟨L, δ, hδ, h⟩ := U.fluxFrom_le_near_deep e hd hv.1 hv.2 deep
    refine ⟨L, Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun w ⟨near, hw⟩ _ => ?_⟩⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] at near
    exact h w.1 hw.1 near.1 w.2 hw.2 near.2
  · -- Near a pair that is not deep there is nothing to prove.
    have stays := (U.continuousOn_height_sub_level e v hv).tendsto.eventually_const_lt
      (show -d < U.height e v.1 v.2 - U.level e v.1 by linarith)
    exact ⟨0, stays.mono fun w shallow deep => (shallow.not_ge (by linarith)).elim⟩

end Sheet

end DelsarteLimit
