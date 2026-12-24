import DelsarteLimit.Contours.Edges
import DelsarteLimit.Ripples.Bump
import DelsarteLimit.Ripples.Chart
import DelsarteLimit.Ripples.Corner

/-! # The bump, carried to an edge of the ring (Lemma 11.2)

We compose the bump with the coordinate `v` of the edge, and call the result the *profile* `H`. As the bump is odd, the
profile is imaginary on the cut and on the other edge. So it extends to the left half of the ring with its real part
reversed. -/

open Set Real Filter Topology Metric

namespace DelsarteLimit

/-- The counterpart of `1 - g` in Lemma 11.2: a function `H` whose real part is less than `1` on both edges, except on
the arc between the frequencies `θ₁` and `θ₂` and at the corner, where it has a critical point. -/
structure Profile (σ ρ r B θ₁ θ₂ : ℝ) (e : Edge) (v H : ℂ → ℂ) : Prop where
  admissible : Admissible σ ρ H
  bounded : ∀ q ∈ quarter ∪ extendedHalfDisc ρ, ‖H q‖ ≤ B ∧ ‖v q‖ ≤ B
  le_re : ∀ q ∈ quarter, (v q).re ≤ (H q).re
  near_axis : ∀ x ∈ Icc (0 : ℝ) 1, r ≤ |x - e.other.corner| →
    ∀ q ∈ ball (x : ℂ) ρ, 0 < (v q).re ∧ (v q).re / 2 < (H q).re
  own_edge : ∀ θ ∈ Ioc 0 (e.maxFreq σ), θ ∉ Ioo θ₁ θ₂ → (H (e.path θ)).re < 1
  other_edge : ∀ θ ∈ Icc 0 (e.other.maxFreq σ), (H (e.other.path θ)).re = 0
  other_corner : ∀ q : ℂ, ‖q - e.other.corner‖ < 2 * r → (H q).re < 1 / 2
  critical : ∃ b > (0 : ℝ), ∃ g : ℂ → ℂ, Tendsto g (𝓝 e.corner) (𝓝 b) ∧ ∀ q, H q = 1 + g q * (v q - v e.corner) ^ 2

variable {σ ρ r B θ₁ θ₂ : ℝ}

/-- What holds near each point of a compact real set holds within a fixed distance of it. -/
theorem eventually_forall_ball {K : Set ℝ} (hK : IsCompact K) {p : ℂ → Prop} (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x : ℂ), p q) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ x ∈ K, ∀ q ∈ ball (x : ℂ) ρ, p q := by
  obtain ⟨ε, hε, near⟩ := (hasBasis_nhdsSet_thickening (hK.image Complex.continuous_ofReal)).eventually_iff.1
    (eventually_nhdsSet_iff_forall.2 (forall_mem_image.2 h))
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ x hx q hq
  exact near (ball_subset_thickening (mem_image_of_mem _ hx) ε (ball_subset_ball hρ.2.le hq))

theorem exists_profile {ρ₀ : ℝ} (hσ : σ ∈ Ioc 0 1) (e : Edge) (h₁ : 0 ≤ θ₁) (h : θ₁ < θ₂) (h₂ : θ₂ ≤ e.maxFreq σ)
    (hρ₀ : 0 < ρ₀) :
    ∃ ρ ∈ Ioc 0 ρ₀, ∃ r ∈ Ioc 0 1, ∃ B > 0, ∃ v H, Chart σ ρ e v ∧ Profile σ ρ r B θ₁ θ₂ e v H := by
  obtain ⟨ρ₁, hρ₁, v, chart⟩ := exists_chart hσ e
  have mem₁ : θ₁ ∈ Icc 0 (e.maxFreq σ) := ⟨h₁, h.le.trans h₂⟩
  have mem₂ : θ₂ ∈ Icc 0 (e.maxFreq σ) := ⟨h₁.trans h.le, h₂⟩
  have mem {q} (hq : q ∈ quarter) := chart.mem q (.inl hq)
  obtain ⟨f, bump⟩ := exists_bump (mem (e.path_mem_quarter mem₂)).1 (chart.strictAntiOn mem₁ mem₂ h)
    ((Complex.re_le_norm _).trans (chart.own _ mem₁).le)
  -- The bump `f` is holomorphic and bounded wherever the coordinate takes the half disc.
  have compact := (isCompact_closedBall (0 : ℂ) 1).inter_right
    (isClosed_le (continuous_const (y := (0 : ℝ))) Complex.continuous_re)
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn
    fun z hz => (bump.analyticAt z hz.2 (by simpa using hz.1)).continuousAt.continuousWithinAt
  have inside (q) (hq : q ∈ quarter ∪ halfDisc) : AnalyticAt ℂ f (v q) ∧ ‖f (v q)‖ < |B| + 2 ∧ ‖v q‖ < |B| + 2 := by
    obtain ⟨re, norm⟩ := chart.mem q hq
    exact ⟨bump.analyticAt _ re norm, by linarith [hB (v q) ⟨by simpa using norm, re⟩, le_abs_self B],
      by linarith [abs_nonneg B]⟩
  have v_lim {x : ℝ} (hx : x ∈ Icc 0 1) := (chart.admissible.continuousAt hρ₁ hx).tendsto
  have f_lim {x : ℝ} (hx : x ∈ Icc 0 1) :=
    (inside _ (.inl (ofReal_mem_quarter hx))).1.continuousAt.tendsto.comp (v_lim hx)
  have re {g : ℂ → ℂ} {l w} (h : Tendsto g l (𝓝 w)) := (Complex.continuous_re.tendsto w).comp h
  -- The real part of `f ∘ v` vanishes on the other edge, and so is small within `2 r` of its corner.
  have other_edge (θ hθ) := bump.imaginary _ (chart.other θ hθ)
  have low : (f (v e.other.corner)).re < 1 / 2 := by
    rw [← Edge.path_zero, other_edge 0 ⟨le_rfl, (Edge.maxFreq_pos _ hσ.1).le⟩]; norm_num
  obtain ⟨r₀, hr₀, other_corner⟩ :=
    Metric.eventually_nhds_iff.1 ((re (f_lim e.other.corner_mem)).eventually (gt_mem_nhds low))
  obtain ⟨r, hr, lt⟩ := exists_between (lt_min (half_pos hr₀) one_pos)
  rw [lt_min_iff] at lt
  -- What we know on the real axis remains true within a distance `ρ` of it.
  have tube := eventually_forall_ball (isCompact_Icc (a := 0) (b := 1)) fun x hx =>
    have ⟨h₁, h₂, h₃⟩ := inside _ (.inl (ofReal_mem_quarter hx))
    ((v_lim hx).eventually h₁.eventually_analyticAt).and
      (((f_lim hx).norm.eventually (gt_mem_nhds h₂)).and ((v_lim hx).norm.eventually (gt_mem_nhds h₃)))
  have axis := eventually_forall_ball (K := Icc 0 1 ∩ {x | r ≤ |x - e.other.corner|})
    (p := fun q => 0 < (v q).re ∧ (v q).re / 2 < (f (v q)).re)
    (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))) fun x ⟨hx, (far : r ≤ _)⟩ => by
      have pos := chart.pos x hx (sub_ne_zero.1 (abs_pos.1 (hr.trans_le far)))
      exact ((re (v_lim hx)).eventually (lt_mem_nhds pos)).and
        (((re (v_lim hx)).div_const 2).eventually_lt (re (f_lim hx))
        (by linarith [bump.le_re _ pos.le (mem (ofReal_mem_quarter hx)).2]))
  obtain ⟨ρ, tube, axis, hρ, small⟩ := (tube.and (axis.and (Ioo_mem_nhdsGT (lt_min hρ₀ hρ₁)))).exists
  rw [lt_min_iff] at small
  have all (q) (hq : q ∈ quarter ∪ extendedHalfDisc ρ) :
      AnalyticAt ℂ f (v q) ∧ ‖f (v q)‖ < |B| + 2 ∧ ‖v q‖ < |B| + 2 := by
    rcases hq with hq | (hq | hq) | hq
    exacts [inside q (.inl hq), inside q (.inr hq), tube 0 ⟨le_rfl, zero_le_one⟩ q hq,
      tube 1 ⟨zero_le_one, le_rfl⟩ q hq]
  have admissible := chart.admissible.mono small.2.le
  refine ⟨ρ, ⟨hρ, small.1.le⟩, r, ⟨hr, lt.2.le⟩, |B| + 2, by positivity, v, fun q => f (v q), { chart with admissible },
    { admissible :=
        { continuousOn q hq := (all q (.inl hq)).1.continuousAt.comp_continuousWithinAt (admissible.continuousOn q hq)
          differentiableOn q hq :=
            (all q (.inr hq)).1.differentiableAt.comp_differentiableWithinAt q (admissible.differentiableOn q hq)
          im_eq_zero x hx := bump.real _ (admissible.im_eq_zero x hx)
          re_cut q hq := bump.imaginary _ (admissible.re_cut q hq) }
      bounded q hq := ⟨(all q hq).2.1.le, (all q hq).2.2.le⟩
      le_re q hq := bump.le_re _ (mem hq).1 (mem hq).2
      near_axis x hx far := axis x ⟨hx, far⟩
      own_edge θ hθ off := ?_
      other_edge
      other_corner q near := other_corner (by rw [dist_eq_norm]; linarith [lt.1])
      critical := ?_ }⟩
  · -- The coordinate is monotone along the edge, so a point off the arc is taken to a point off the bump's arc.
    have hθ' := Ioc_subset_Icc_self hθ
    refine bump.re_lt _ ⟨(mem (e.path_mem_quarter hθ')).1, ?_⟩ (chart.own θ hθ') fun ⟨lower, upper⟩ => off
      ⟨(chart.strictAntiOn.lt_iff_gt hθ' mem₁).1 upper, (chart.strictAntiOn.lt_iff_gt mem₂ hθ').1 lower⟩
    simpa [chart.corner] using chart.strictAntiOn ⟨le_rfl, hθ'.1.trans hθ.2⟩ hθ' hθ.1
  · obtain ⟨b, hb, g, lim, eq⟩ := bump.critical
    exact ⟨b, hb, g ∘ v, lim.comp (chart.corner ▸ v_lim e.corner_mem), fun q => by rw [chart.corner]; exact eq _⟩

theorem Profile.corner {e : Edge} {v H : ℂ → ℂ} (profile : Profile σ ρ r B θ₁ θ₂ e v H) : H e.corner = 1 := by
  obtain ⟨b, -, g, -, critical⟩ := profile.critical
  simp [critical]

theorem Profile.hasDerivAt_corner {e : Edge} {v H : ℂ → ℂ} {v' : ℂ} (profile : Profile σ ρ r B θ₁ θ₂ e v H)
    (hv : HasDerivAt v v' e.corner) : HasDerivAt H 0 e.corner := by
  obtain ⟨b, -, g, hg, critical⟩ := profile.critical
  obtain ⟨s, lim, eq⟩ := hasDerivAt_iff_exists_slope.1 hv
  refine hasDerivAt_iff_exists_slope.2
    ⟨fun q => g q * s q ^ 2 * (q - e.corner), ?_, fun q => by rw [profile.corner, critical, eq q]; ring⟩
  simpa using (hg.mul (lim.pow 2)).mul (tendsto_id.sub_const (e.corner : ℂ))

/-- Beyond the frequency `φ` and off the arc, `H - μ v` is lower than at the corner by a multiple of `φ²`. Here
`μ = 2 b γ κ φ`, and `γ κ` is the speed at which `v` leaves `1` along the edge. -/
theorem Profile.edge_low {e : Edge} {v H g : ℂ → ℂ} {γ κ b : ℝ}
    (profile : Profile σ ρ r B θ₁ θ₂ e v H) (chart : Chart σ ρ e v)
    (hv : HasDerivAt v (e.dir * γ : ℝ) e.corner) (hg : Tendsto g (𝓝 e.corner) (𝓝 b))
    (critical : ∀ q, H q = 1 + g q * (v q - v e.corner) ^ 2) (path : Approach e (𝓝[>] 0) id e.path (κ * Complex.I))
    (hγ : 0 < γ) (hκ : 0 < κ) (hb : 0 < b) : ∀ᶠ φ in 𝓝[>] 0, ∀ θ ∈ Icc φ (e.maxFreq σ), θ ∉ Ioo θ₁ θ₂ →
      (H (e.path θ)).re - 1 + 2 * b * (γ * κ) * φ * (1 - (v (e.path θ)).re) ≤ -(b * (γ * κ * φ) ^ 2 / 2) := by
  have pos : 0 < (γ * κ) ^ 2 := by positivity
  -- Up to some frequency `θ₀`, the profile falls like `θ²`, and the coordinate moves like `θ`.
  have square := (path.slope hv).pow 2
  rw [show ((e.dir * γ : ℝ) * (κ * Complex.I)) ^ 2 = (-(γ * κ) ^ 2 : ℝ) by
    cases e <;> simp [Edge.dir, mul_pow]] at square
  have fall := ((Complex.continuous_re.tendsto _).comp ((hg.comp path.tendsto).mul square)).eventually
    (gt_mem_nhds (show _ < -(3 / 4 * b * (γ * κ) ^ 2) by rw [Complex.re_ofReal_mul, Complex.ofReal_re]; nlinarith))
  have turn := square.norm.eventually
    (gt_mem_nhds (show _ < 2 * (γ * κ) ^ 2 by rw [Complex.norm_real, norm_neg, norm_of_nonneg pos.le]; linarith))
  obtain ⟨θ₀, hθ₀, near⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (fall.and turn))
  -- From there on, the profile is below `1` by some fixed `d`.
  have sub : Icc θ₀ (e.maxFreq σ) ∩ (Ioo θ₁ θ₂)ᶜ ⊆ Icc 0 (e.maxFreq σ) := fun θ h => ⟨hθ₀.le.trans h.1.1, h.1.2⟩
  obtain ⟨d, hd, far⟩ := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).exists_forall_le' (a := (0 : ℝ))
    (f := fun θ => 1 - (H (e.path θ)).re)
    ((continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
      (profile.admissible.continuousOn.comp e.continuousOn_path_freq fun _ => e.path_mem_quarter))).mono sub)
    fun θ h => sub_pos.2 (profile.own_edge θ ⟨hθ₀.trans_le h.1.1, h.1.2⟩ h.2)
  -- A small `μ` spoils neither estimate.
  have h₁ : ∀ᶠ φ in 𝓝[>] 0, 2 * b * (γ * κ) * φ + b * (γ * κ * φ) ^ 2 / 2 < d :=
    eventually_lt_of_lt_at_zero (by fun_prop) (by simpa using hd)
  have h₂ : ∀ᶠ φ in 𝓝[>] 0, 2 * b * (γ * κ) * φ < b / 4 := eventually_lt_of_lt_at_zero (by fun_prop) (by linarith)
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with φ h₁ h₂ (hφ : 0 < φ) θ hθ off
  have θpos := hφ.trans_le hθ.1
  have hμ : 0 ≤ 2 * b * (γ * κ) * φ := by positivity
  rcases le_or_gt θ₀ θ with le | lt
  · linarith [far θ ⟨⟨le, hθ.2⟩, off⟩, mul_nonneg hμ (chart.mem _ (.inl (e.path_mem_quarter ⟨θpos.le, hθ.2⟩))).1]
  obtain ⟨fall, turn⟩ := near (y := θ) (by simpa [abs_of_pos θpos] using lt) θpos
  simp only [Function.comp_apply, id, div_pow, ← mul_div_assoc, ← Complex.ofReal_pow,
    Complex.div_ofReal_re] at fall turn
  rw [norm_div, Complex.norm_of_nonneg (sq_nonneg θ), norm_pow, chart.corner] at turn
  rw [div_lt_iff₀ (by positivity)] at fall turn
  have circle : 1 - (v (e.path θ)).re ≤ (γ * κ) ^ 2 * θ ^ 2 := by
    have h₁ := Complex.sq_norm_sub_sq_re (v (e.path θ))
    have h₂ := Complex.sq_norm_sub_sq_re (v (e.path θ) - 1)
    rw [chart.own θ ⟨θpos.le, hθ.2⟩] at h₁
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h₂
    linarith
  rw [critical, Complex.add_re, Complex.one_re]
  linarith [mul_le_mul_of_nonneg_left circle hμ, mul_le_mul_of_nonneg_right h₂.le (mul_nonneg pos.le (sq_nonneg θ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ.le hθ.1 2) (mul_pos hb pos).le]

end DelsarteLimit
