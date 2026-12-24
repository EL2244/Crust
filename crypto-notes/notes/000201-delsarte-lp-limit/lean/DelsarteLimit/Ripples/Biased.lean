import DelsarteLimit.Ripples.OneFrequency
import DelsarteLimit.Ripples.OnTheCurve

/-! # A sequence on the curve is biased modulo every large prime (Sections 4 and 13.2)

The frequencies of its ripples beyond the Elias–Bassalygo distance fill an interval, and an interval contains some
`2 π m / p`. -/

open Set Real Filter Topology

namespace DelsarteLimit

variable {R x : ℝ}

/-- Being beyond the Elias–Bassalygo distance survives a small decrease of the distance and of the rate. -/
theorem BeyondElias.eventually (h : BeyondElias R x) :
    (∀ᶠ y in 𝓝 x, y ≤ x → BeyondElias R y) ∧ ∀ᶠ R' in 𝓝 R, BeyondElias R' x := by
  obtain ⟨ρ, hρ, rfl, entropy⟩ := h
  refine ⟨?_, (lt_mem_nhds (sub_lt_comm.1 entropy)).mono fun R' h => ⟨ρ, hρ, rfl, sub_lt_comm.1 h⟩⟩
  have radius : Tendsto (fun y => (1 - √(1 - 2 * y)) / 2) (𝓝 (2 * ρ * (1 - ρ))) (𝓝 ρ) :=
    Continuous.tendsto' (by fun_prop) _ _ (by
      rw [show 1 - 2 * (2 * ρ * (1 - ρ)) = (1 - 2 * ρ) ^ 2 by ring, sqrt_sq (by linarith [hρ.2])]; ring)
  have continuous := (binEntropy_continuous.div_const (log 2)).tendsto ρ
  filter_upwards [radius.eventually ((lt_mem_nhds hρ.1).and (continuous.eventually_const_lt entropy))] with y hy le
  have square := sq_sqrt (show 0 ≤ 1 - 2 * y by linarith [sq_nonneg (1 - 2 * ρ)])
  exact ⟨_, ⟨hy.1, by linarith [sqrt_nonneg (1 - 2 * y)]⟩, by linarith, hy.2⟩

theorem BeyondElias.le_half (h : BeyondElias R x) : x ≤ 1 / 2 := by
  obtain ⟨ρ, -, rfl, -⟩ := h
  linarith [sq_nonneg (1 - 2 * ρ)]

/-- An interval of frequencies contains some `2 π m / p` for every large `p`. -/
theorem exists_frequency {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 2 * π) :
    ∀ᶠ p : ℕ in atTop, ∃ m : ℕ, ¬ p ∣ m ∧ 2 * π * m / p ∈ Ioo a b := by
  have := pi_pos
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)).eventually_gt_atTop (2 * π),
    eventually_gt_atTop 0] with p large pos
  have hp : (0 : ℝ) < p := by positivity
  have h₁ := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (a * p / (2 * π)))
  have h₂ := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (show 0 ≤ a * p / (2 * π) by positivity))
  generalize ⌊a * p / (2 * π)⌋₊ = m at h₁ h₂
  refine ⟨m + 1, fun dvd => ?_,
    (lt_div_iff₀ hp).2 (by push_cast; linarith), (div_lt_iff₀ hp).2 (by push_cast; linarith)⟩
  have : (p : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_of_dvd m.succ_pos dvd
  nlinarith

/-- For every large `p`, a sequence on the curve has a ripple of frequency `2 π m / p`. -/
theorem curve_is_biased : CurveIsBiased := by
  intro δ hδ
  obtain ⟨Θ, hΘ, x, continuous, mono, -, elias, -, ripples⟩ := ripples δ hδ
  have last : Θ ∈ Icc 0 Θ := ⟨hΘ.1.le, le_rfl⟩
  have approach : Tendsto x (𝓝[<] Θ) (𝓝 (x Θ)) :=
    (continuous Θ last).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hΘ.1)
  -- The frequencies from `a` to `b` lie beyond the Elias–Bassalygo distance, and stop short of weight `N / 2`.
  obtain ⟨a, beyond, ha⟩ := ((approach.eventually elias.eventually.1).and (Ioo_mem_nhdsLT hΘ.1)).exists
  obtain ⟨b, ab, bΘ⟩ := exists_between ha.2
  have sub : Icc a b ⊆ Icc 0 Θ := Icc_subset_Icc ha.1.le bΘ.le
  have mem_a := sub ⟨le_rfl, ab.le⟩
  have mem_b := sub ⟨ab.le, le_rfl⟩
  refine ⟨x a, x b, beyond (mono mem_a last ha.2).le, (mono mem_b last bΘ).trans_le elias.le_half, ?_⟩
  filter_upwards [exists_frequency ha.1.le ab (by linarith [hΘ.2, pi_pos])] with p ⟨m, coprime, inside⟩
  have mem := sub (Ioo_subset_Icc_self inside)
  refine ⟨_, ⟨(mono mem_a mem inside.1).le, (mono mem mem_b inside.2).le⟩, m, coprime, fun c hc => ?_⟩
  -- There is a ripple of frequency within `d` of `θ₀ = 2 π m / p`, and hence one of frequency `θ₀` itself.
  generalize 2 * π * m / p = θ₀ at *
  obtain ⟨s, hs, retune⟩ := exists_ripple_at_frequency (x θ₀) θ₀ hc
  obtain ⟨r, hr, close⟩ := Metric.continuousWithinAt_iff.1 (continuous θ₀ mem) s hs
  obtain ⟨d, hd, lt⟩ := exists_between (lt_min hr (lt_min hs (sub_pos.2 inside.2)))
  obtain ⟨dr, ds, db⟩ : d < r ∧ d < s ∧ d < b - θ₀ := by simpa only [lt_min_iff] using lt
  obtain ⟨η, hη, ripples⟩ := ripples θ₀ (θ₀ + d) mem.1 (by linarith) (by linarith) _ (half_pos hc)
  refine ⟨η, hη, ?_⟩
  filter_upwards [ripples, eventually_gt_atTop 0] with N ripples hN A near
  obtain ⟨θ, ⟨h₁, h₂⟩, strong⟩ := ripples A near
  have within : |θ - θ₀| ≤ d := abs_le.2 ⟨by linarith, by linarith⟩
  exact retune N hN A (x θ) θ (close ⟨mem.1.trans h₁, by linarith⟩ (within.trans_lt dr)) (within.trans_lt ds) strong

end DelsarteLimit
