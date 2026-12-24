import DelsarteLimit.Ripples.OnTheCurve

/-! # The curve cannot be passed (end of Section 11) -/

open Set Real Filter Topology

namespace DelsarteLimit

variable {δ R : ℝ}

theorem nearCurve_of_le {η : ℝ} {N : ℕ} {A : ℕ → ℝ} (h : Feasible N A) (hd : HasDistance A (δ * N))
    (large : 2 ^ (R * N) ≤ size N A) (hR : curve δ - η ≤ R) : NearCurve δ η N A :=
  ⟨h, hd, (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)).trans large⟩

/-- A sequence above the curve would lie on it at a smaller distance. It would have to ripple right above that distance,
where it is zero. -/
theorem size_lt_of_curve_lt (hδ : δ ∈ Ioo 0 (1 / 2)) (hR : curve δ < R) :
    ∀ᶠ N : ℕ in atTop, ∀ A, Feasible N A → HasDistance A (δ * N) → size N A < 2 ^ (R * N) := by
  -- The rate `R` is still above the curve at some distance `δ' < δ`.
  have near := Ioo_mem_nhds hδ.1 hδ.2
  have close : ∀ᶠ δ' in 𝓝[<] δ, curve δ' < R ∧ δ' ∈ Ioo 0 (1 / 2) :=
    nhdsWithin_le_nhds (((curve_shape.2.2.1.continuousAt near).tendsto.eventually_lt_const hR).and near)
  obtain ⟨δ', ⟨hR', hδ'⟩, (lt : δ' < δ)⟩ := (close.and self_mem_nhdsWithin).exists
  -- For that distance, the ripples of frequency at most `θ₂` lie at relative weights below some `y < δ`.
  obtain ⟨y, above, below⟩ := exists_between lt
  obtain ⟨Θ, hΘ, x, continuous, mono, start, -, -, ripples⟩ := ripples δ' hδ'
  obtain ⟨r, hr, low⟩ := Metric.continuousWithinAt_iff.1 (continuous 0 ⟨le_rfl, hΘ.1.le⟩) _ (sub_pos.2 above)
  obtain ⟨θ₂, pos, lt₂⟩ := exists_between (lt_min hr hΘ.1)
  rw [lt_min_iff] at lt₂
  have gap := sub_pos.2 below
  have hε : 0 < (δ - y) ^ 2 / 2 := by positivity
  obtain ⟨η₁, hη₁, ripples⟩ := ripples 0 θ₂ le_rfl pos lt₂.2.le _ hε
  obtain ⟨η₂, hη₂, binomial⟩ := no_excess δ' hδ' _ hε
  filter_upwards [ripples, binomial, eventually_gt_atTop 0, eventually_poly_le_exp 1 1 hε]
    with N ripples binomial hN poly A h hd
  by_contra! large
  -- A sequence of rate `R` would have such a ripple, and not a faint one.
  have hd' : HasDistance A (δ' * N) := hd.mono (by gcongr)
  obtain ⟨θ, hθ, strong⟩ := ripples A (nearCurve_of_le h hd' large (by linarith))
  have mem : θ ∈ Icc 0 Θ := ⟨hθ.1, hθ.2.trans lt₂.2.le⟩
  have x₀ : δ' ≤ x θ := start ▸ mono.monotoneOn ⟨le_rfl, hΘ.1.le⟩ mem hθ.1
  have x₁ : x θ < y := by linarith [(abs_lt.1 (low mem (by simpa [abs_of_nonneg hθ.1] using hθ.2.trans_lt lt₂.1))).2]
  -- But its entries begin at `δ N` and are at most binomial, so the window hardly sees them.
  have faint : ripple N A (x θ) θ ≤
      exp ((δ - y) ^ 2 / 2 * N) * (exp ((δ - y) ^ 2 / 2 * N) * exp (-(2 * (δ - y) ^ 2) * N)) :=
    (h.ripple_le ⟨hδ'.1.trans_le x₀, by linarith [hδ.2]⟩ (one_le_exp (by positivity))
      (binomial A (nearCurve_of_le h hd' large (by linarith))) hd (by linarith) hδ.2.le).trans (by gcongr; linarith)
  simp only [← exp_add] at faint
  linarith [exp_le_exp.1 (strong.trans faint), mul_pos hε (show (0 : ℝ) < N by positivity)]

end DelsarteLimit
