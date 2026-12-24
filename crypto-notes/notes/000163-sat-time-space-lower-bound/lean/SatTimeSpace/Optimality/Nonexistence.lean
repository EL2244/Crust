import SatTimeSpace.Optimality.CriticalValues
/-!
# Nonexistence of derivations (Section 11.3)

At the critical value of c, no derivation has lower costs than the loop has where it stops. The paper
proves its Lemma 11.3 by induction on the number of Slowdowns. Here its bounds are extended to all
states, so that each rule preserves them.
-/
namespace SatTimeSpace.RuleSystem

/-- Lower bounds on τ for a state (u, v, b, a, ρ), where Ψ = a - (1 - θ) ρ. Intuitively, t^Ψ is the time
for one computation if it is cut into segments, and these are verified in batches. -/
structure Bounds (c γ ν θ u v b a Ψ τ : ℝ) : Prop where
  /-- Lemma 11.3(a), the bound we are after: nothing beats the speedup ν. -/
  speedup : ν * (u + v + a) ≤ τ
  /-- Nothing beats batches. -/
  batches : u + v + θ * a ≤ τ
  /-- Either the bound for direct derivations holds, which is Lemma 11.3(b), or the input goes through
  a slowdown and three other bounds hold. The first of them gives Lemma 11.3(c). -/
  input : u + v + Ψ ≤ τ ∨
    ν * (u + v + Ψ) + (1 - ν) * (γ * b) ≤ τ ∧ u + c * b ≤ τ ∧ u + c * b + θ * (v + Ψ - (1 + γ) * b) ≤ τ

variable {sys : System} {c γ ν μ u v b a Ψ u₁ L τ₁ τ : ℝ}

/-- Lemma 11.3(d): the bounds for the second premise of Slowdown give (11.4). -/
theorem Critical.three_bounds (K : Critical sys c γ ν μ) (hu : 0 ≤ u₁) (hL : 0 ≤ L) (long : L ≤ τ₁)
    (h : Bounds c γ ν (μ * ν) u₁ 0 L (c * τ₁) (c * τ₁ - (1 - μ * ν) * rhoBar sys c L τ₁) τ) :
    u₁ + c * L ≤ τ ∧ u₁ + L + μ * τ₁ ≤ τ ∧ ν * (u₁ + L) + τ₁ ≤ τ := by
  obtain ⟨ν_le_d, μ_le_d, ν_le, θ_nonneg, θ_le⟩ := K.small
  have τ₁_nonneg := hL.trans long
  by_cases zero : L = 0
  · subst zero
    have slow : τ₁ ≤ c * ν * τ₁ := le_mul_of_one_le_left τ₁_nonneg K.slow
    have := mul_le_mul_of_nonneg_left slow K.μ_nonneg
    exact ⟨by linarith [h.batches, mul_nonneg K.μ_nonneg τ₁_nonneg], by linarith [h.batches],
      by linarith [h.speedup]⟩
  rcases h.input with direct | ⟨first, second, third⟩
  · -- Here τ ≥ u₁ + c L + (d + θ)(τ₁ - L), which is at least each of the three terms.
    have block := mul_le_mul_of_nonneg_left (rhoBar_bounds (sys := sys) (c := c) zero long).2
      (sub_nonneg.2 θ_le)
    have segments := le_mul_of_one_le_left (sub_nonneg.2 long) K.segments
    refine ⟨by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right μ_le_d τ₁_nonneg, mul_nonneg θ_nonneg (sub_nonneg.2 long)]
    · linarith [mul_le_mul_of_nonneg_right ν_le_d hL, mul_le_of_le_one_left hu ν_le]
  · -- By (11.3), these are exactly the three terms.
    have rate := K.rate L τ₁ zero
    exact ⟨second, by linarith [congrArg (μ * ·) rate, congrArg (· * L) K.ratio], by linarith⟩

/-- With the bounds for the first premise, (11.4) gives the bounds for the conclusion. -/
theorem Critical.bounds_of_slowdown (K : Critical sys c γ ν μ) (hu : 0 ≤ u₁) (holds_input : b ≤ L)
    (room : u + max b v ≤ u₁ + L) (one : Bounds c γ ν (μ * ν) 0 0 b a Ψ τ₁)
    (three : u₁ + c * L ≤ τ ∧ u₁ + L + μ * τ₁ ≤ τ ∧ ν * (u₁ + L) + τ₁ ≤ τ) :
    Bounds c γ ν (μ * ν) u v b a Ψ τ := by
  obtain ⟨ν_le_d, -, ν_le, θ_nonneg, θ_le⟩ := K.small
  obtain ⟨by_complement, by_batches, by_speedup⟩ := three
  have strings : u + b ≤ u₁ + L := by linarith [le_max_left b v]
  have claims : u + v ≤ u₁ + L := by linarith [le_max_right b v]
  have ν_claims := mul_le_mul_of_nonneg_left claims K.ν_pos.le
  have d_input := mul_le_mul_of_nonneg_left holds_input (K.ν_pos.le.trans ν_le_d)
  have average : u + b + μ * ν * (v - b) ≤ u₁ + L := by
    linarith [mul_le_mul_of_nonneg_left strings (sub_nonneg.2 θ_le),
      mul_le_mul_of_nonneg_left claims θ_nonneg]
  refine ⟨by linarith [one.speedup], by linarith [mul_le_mul_of_nonneg_left one.speedup K.μ_nonneg],
    .inr ?_⟩
  rcases le_total (γ * b) Ψ with slow | quick
  · -- A claim takes long to check, by Lemma 11.3(c).
    have check : γ * b + ν * (Ψ - γ * b) ≤ τ₁ := by
      rcases one.input with direct | ⟨first, -⟩
      · linarith [mul_le_of_le_one_left (sub_nonneg.2 slow) ν_le]
      · linarith
    exact ⟨by linarith, by linarith,
      by linarith [mul_le_mul_of_nonneg_left check K.μ_nonneg, congrArg (· * b) K.ratio]⟩
  · -- A claim is checked quickly, and the cost of complementation accounts for everything.
    refine ⟨?_, by linarith, by linarith [mul_le_mul_of_nonneg_left quick θ_nonneg]⟩
    linarith [mul_le_mul_of_nonneg_left quick K.ν_pos.le, congrArg (· * b) K.sum,
      mul_le_mul_of_nonneg_left (by linarith : b ≤ u₁ + L) (sub_nonneg.2 ν_le)]

/-- **Lemma 11.3.** Every derivation obeys the bounds. -/
theorem Critical.bounds (K : Critical sys c γ ν μ) {σ : State} (derivation : Derivable sys c σ τ)
    (valid : σ.Valid) : Bounds c γ ν (μ * ν) σ.u σ.v σ.b σ.a (σ.a - (1 - μ * ν) * σ.ρ) τ := by
  obtain ⟨ν_le_d, -, ν_le, θ_nonneg, θ_le⟩ := K.small
  induction derivation with dsimp only at *
  | @execution u v b a ρ τ time =>
    -- Here τ ≥ u + v + a, and ν and θ are at most 1.
    have ha : 0 ≤ a := valid.ρ_nonneg.trans valid.ρ_le
    have total : 0 ≤ u + v + a := add_nonneg (add_nonneg valid.u_nonneg valid.v_nonneg) ha
    have hρ : 0 ≤ (1 - μ * ν) * ρ := mul_nonneg (sub_nonneg.2 θ_le) valid.ρ_nonneg
    exact ⟨(mul_le_of_le_one_left total ν_le).trans time, by linarith [mul_le_of_le_one_left ha θ_le],
      .inl (by linarith)⟩
  | @subdivision u v b a ρ τ w w_nonneg w_le _ ih =>
    -- The sum u + v + a is unchanged, and Ψ drops by at most w.
    obtain ⟨speedup, batches, input⟩ := ih (valid.subdivision w_nonneg w_le)
    have drop := mul_le_mul_of_nonneg_left (min_le_left ρ (a - w)) (sub_nonneg.2 θ_le)
    refine ⟨by linarith, by linarith [mul_le_of_le_one_left w_nonneg θ_le], ?_⟩
    rcases input with direct | ⟨first, second, third⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith [mul_le_mul_of_nonneg_left drop K.ν_pos.le], second,
        by linarith [mul_le_mul_of_nonneg_left drop θ_nonneg]⟩
  | inputRemoval few _ ih =>
    -- Here Ψ = θ a.
    obtain ⟨speedup, batches, -⟩ := ih valid.inputRemoval
    exact ⟨by linarith, by linarith, .inl (by rw [few]; linarith)⟩
  | slowdown u₁ L τ₁ hu holds_input long room _ _ first second =>
    have hL : 0 ≤ L := le_trans valid.b_nonneg holds_input
    exact K.bounds_of_slowdown hu holds_input room (first valid.slowdown_first)
      (K.three_bounds hu hL long (second (.slowdown_second (by linarith [K.ν_pos]) hu hL long)))

/-- **From the critical value on, no speedup is good enough for a contradiction.** -/
theorem Critical.no_fast_speedup (K : Critical sys c γ ν μ) {c' : ℝ} (above : c ≤ c') (ha : 0 ≤ a)
    (derivation : Derivable sys c' ⟨0, 0, 0, a, a⟩ τ) : a ≤ c' * τ := by
  have hc : 1 ≤ c := by linarith [K.small.1, K.ν_pos]
  have slow : ν * (0 + 0 + a) ≤ τ := (K.bounds (derivation.mono hc above le_rfl a le_rfl le_rfl)
    ⟨le_rfl, le_rfl, le_rfl, ha, le_rfl, fun _ => rfl⟩).speedup
  calc a ≤ c * (ν * a) := by linarith [le_mul_of_one_le_left ha K.slow]
    _ ≤ c' * τ := mul_le_mul above (by linarith) (mul_nonneg K.ν_pos.le ha) (by linarith)

/-- **Nor is the machine that a slowdown makes from a statement with time τ₀ verified in less time**,
whatever the length of the input. -/
theorem Critical.no_faster_verification (K : Critical sys c γ ν μ) {c' τ₀ : ℝ} (above : c ≤ c') (hL : 0 ≤ L)
    (long : L ≤ τ₀) (derivation : Derivable sys c' ⟨0, 0, L, c' * τ₀, rhoBar sys c' L τ₀⟩ τ) :
    τ₀ ≤ τ := by
  have hc : 1 ≤ c := by linarith [K.small.1, K.ν_pos]
  obtain ⟨t, same⟩ : ∃ t, c' * τ₀ = c * t := ⟨_, (mul_div_cancel₀ _ (by linarith : c ≠ 0)).symm⟩
  have more : τ₀ ≤ t :=
    le_of_mul_le_mul_left (same ▸ mul_le_mul_of_nonneg_right above (hL.trans long)) (by linarith)
  have valid := State.Valid.slowdown_second (sys := sys) hc le_rfl hL (long.trans more)
  have critical := derivation.mono hc above hL (rhoBar sys c L t)
    (by by_cases zero : L = 0 <;> cases sys <;> simp [rhoBar, zero, same, more])
    (valid.ρ_le.trans same.ge)
  rw [same] at critical
  linarith [(K.three_bounds le_rfl hL (long.trans more) (K.bounds critical valid)).2.2,
    mul_nonneg K.ν_pos.le hL]

end SatTimeSpace.RuleSystem
