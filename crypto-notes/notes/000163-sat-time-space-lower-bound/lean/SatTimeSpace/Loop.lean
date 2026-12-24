import SatTimeSpace.Loop.BestExponents
import SatTimeSpace.Loop.Thresholds
/-!
# Running the loop (Section 3.5)

Complementation γ brings the speedup ν close to c - γ. A better speedup makes segments cheaper, which
raises γ for as long as condition (3.2) holds. So the loop reaches ν < 1/c exactly if that condition
holds all the way to the goal.

The argument is given for any two sets of exponents that are closed under the two steps. It is used
here, for Theorem 9.1, for the rules without hiding and for the rules of Buss and Williams.
-/
namespace SatTimeSpace.Loop
open Filter Topology

/-- The cost θ of a segment is continuous, and does not rise when ν and γ improve. -/
structure Regular (θ : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ {ν γ}, 0 < γ → ContinuousAt (fun p : ℝ × ℝ => θ p.1 p.2) (ν, γ)
  nonneg : ∀ {ν γ}, 0 < ν → 0 < γ → 0 ≤ θ ν γ
  mono : ∀ {ν ν' γ γ'}, 0 < ν' → ν' ≤ ν → 0 < γ → γ ≤ γ' → θ ν' γ' ≤ θ ν γ

/-- Two sets of exponents are closed under the steps (2.1) and (3.1). The second step is needed only
for ν ≤ 1 and rational η ≤ 2, as in Corollary 9.2. -/
structure Steps (c : ℝ) (θ : ℝ → ℝ → ℝ) (speedups complementations : Set ℝ) : Prop where
  speedup_one : 1 ∈ speedups
  complementation_one : 1 ∈ complementations
  lower : ∀ ν ∈ speedups, ∀ γ ∈ complementations, 0 < ν → 1 ≤ γ → c * ν / (ν + γ) ∈ speedups
  raise : ∀ ν ∈ speedups, ∀ γ ∈ complementations, 0 < ν → ν ≤ 1 → 1 ≤ γ → ∀ η : ℚ,
    (1 : ℝ) < η → η ≤ (2 : ℝ) → (c - 1) * η + θ ν γ * (η - 1) ≤ γ → ↑η ∈ complementations

variable {c : ℝ} {θ : ℝ → ℝ → ℝ}

/-- **If (3.2) holds up to the goal, the goal is reached.** Otherwise there would be best exponents
that neither step improves. -/
theorem Steps.reach_goal {speedups complementations : Set ℝ}
    (steps : Steps c θ speedups complementations) (hc : 1 < c) (regular : Regular θ)
    (progress : Progress c θ) : ∃ ν ∈ speedups, 0 < ν ∧ ν < 1 / c := by
  by_contra never
  have c_pos : 0 < c := by linarith
  have goal_pos : 0 < 1 / c := by positivity
  have small := progress.lt_two
  let N := {ν | ν ∈ speedups ∧ 0 < ν ∧ ν ≤ 1}
  let Γ := {γ | γ ∈ complementations ∧ 1 ≤ γ}
  have slow : ∀ ν ∈ N, 1 / c ≤ ν := fun ν h => not_lt.1 fun fast => never ⟨ν, h.1, h.2.1, fast⟩
  have start : 1 ∈ N := ⟨steps.speedup_one, one_pos, le_rfl⟩
  have lower : ∀ ν ∈ N, ∀ γ ∈ Γ, c * ν / (ν + γ) ∈ N := by
    rintro ν ⟨hν, ν_pos, ν_le⟩ γ ⟨hγ, γ_ge⟩
    have : 0 < ν + γ := by linarith
    exact ⟨steps.lower ν hν γ hγ ν_pos γ_ge, by positivity, (div_le_one this).2 (by nlinarith)⟩
  obtain ⟨ν, γ, best, hν, hγ⟩ := exists_best (Γ := Γ) (high := c * c) start
    ⟨steps.complementation_one, le_rfl⟩ slow fun γ hγ => by
      have := slow _ (lower 1 start γ hγ)
      rw [div_le_div_iff₀ c_pos (by linarith [hγ.2])] at this
      linarith
  have sum_pos : 0 < ν + γ := by linarith
  -- The first step does not improve ν, so ν + γ ≤ c.
  have sum : ν + γ ≤ c := not_lt.1 fun large => by
    have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν, γ), c * p.1 / (p.1 + p.2) < ν :=
      ContinuousAt.eventually_lt (by fun_prop (disch := exact sum_pos.ne')) continuousAt_const
        (by dsimp only; rw [div_lt_iff₀ sum_pos]; nlinarith)
    obtain ⟨ν', hν', γ', hγ', better⟩ := best.attained near
    exact not_le.2 better (best.inf.1 (lower ν' hν' γ' hγ'))
  -- But then (3.2) holds at γ, and the second step leads to some η > γ.
  have holds : (c - 1) * γ + θ ν γ * (γ - 1) < γ := by
    have cheaper : θ ν γ ≤ θ (c - γ) γ :=
      regular.mono (by linarith) (by linarith) (by linarith) le_rfl
    linarith [progress γ hγ (by linarith), mul_le_mul_of_nonneg_right cheaper (sub_nonneg.2 hγ)]
  have near : ∀ᶠ η in 𝓝 γ, (c - 1) * η + θ ν γ * (η - 1) < γ :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) holds
  obtain ⟨η, larger, fast, η_lt⟩ := exists_rat_above (near.and (gt_mem_nhds (by linarith : γ < 2)))
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν, γ), (c - 1) * η + θ p.1 p.2 * (η - 1) < p.2 :=
    (continuousAt_const.add ((regular.continuous (by linarith)).mul continuousAt_const)).eventually_lt
      (g := fun p : ℝ × ℝ => p.2) (by fun_prop) fast
  obtain ⟨ν', ⟨hν', ν_pos, ν_le⟩, γ', ⟨hγ', γ_ge⟩, fast⟩ := best.attained near
  exact not_le.2 larger (best.sup.1
    ⟨steps.raise ν' hν' γ' hγ' ν_pos ν_le γ_ge η (by linarith) η_lt.le fast.le, by linarith⟩)

/-- **If (3.2) fails at (ν₀, γ₀), the loop never gets beyond these exponents.** -/
theorem Reaches.stuck {ν₀ γ₀ : ℝ} {claim : Claim} (reaches : Reaches c θ claim) (regular : Regular θ)
    (ν₀_pos : 0 < ν₀) (ν₀_le : ν₀ ≤ 1) (γ₀_ge : 1 ≤ γ₀) (sum : ν₀ + γ₀ ≤ c)
    (fails : γ₀ ≤ (c - 1) * γ₀ + θ ν₀ γ₀ * (γ₀ - 1)) :
    claim.casesOn (fun ν => ν₀ ≤ ν) (fun γ => 1 ≤ γ ∧ γ ≤ γ₀) := by
  induction reaches with
  | speedup_one => exact ν₀_le
  | complementation_one => exact ⟨le_rfl, γ₀_ge⟩
  | @lower ν γ _ _ hν hγ =>
    dsimp only at hν hγ ⊢
    rw [le_div_iff₀ (by linarith [hγ.1])]
    calc ν₀ * (ν + γ) = ν₀ * ν + ν₀ * γ := by ring
      _ ≤ ν₀ * ν + ν * γ₀ := by
        linarith [mul_le_mul hν hγ.2 (by linarith [hγ.1]) (by linarith)]
      _ ≤ c * ν := by linarith [mul_le_mul_of_nonneg_right sum (by linarith : 0 ≤ ν)]
  | @raise ν γ η _ _ hη fast hν hγ =>
    dsimp only at hν hγ ⊢
    refine ⟨hη.le, not_lt.1 fun beyond => ?_⟩
    have cheaper : θ ν₀ γ₀ ≤ θ ν γ := regular.mono ν₀_pos hν (by linarith [hγ.1]) hγ.2
    have : θ ν₀ γ₀ * (γ₀ - 1) ≤ θ ν γ * (η - 1) := mul_le_mul cheaper (by linarith) (by linarith)
      (regular.nonneg (by linarith) (by linarith [hγ.1]))
    linarith [mul_lt_mul_of_pos_left beyond (by linarith : 0 < c - 1), hγ.2]

theorem succeeds_iff_progress (hc : 1 < c) (regular : Regular θ) : Succeeds c θ ↔ Progress c θ := by
  constructor
  · rintro ⟨ν, fast, reaches⟩ γ hγ before_goal
    have goal_pos : 0 < 1 / c := one_div_pos.2 (by linarith)
    have goal_lt : 1 / c < 1 := (div_lt_one (by linarith)).2 hc
    have small : c < 2 := not_le.1 fun large => by
      have : 1 ≤ ν := reaches.stuck regular one_pos le_rfl le_rfl (by linarith) (by linarith)
      linarith
    refine not_le.1 fun fails => ?_
    have : c - γ ≤ ν := reaches.stuck regular (by linarith) (by linarith) hγ (by linarith) fails
    linarith
  · intro progress
    have steps : Steps c θ {ν | Reaches c θ (.speedup ν)} {γ | Reaches c θ (.complementation γ)} :=
      ⟨Reaches.speedup_one, Reaches.complementation_one, fun _ hν _ hγ _ _ => Reaches.lower hν hγ,
        fun _ hν _ hγ _ _ _ _ hη _ fast => Reaches.raise hν hγ hη fast⟩
    obtain ⟨ν, reaches, -, fast⟩ := steps.reach_goal hc regular progress
    exact ⟨ν, fast, reaches⟩

/-! ## The three ways to verify a segment -/

theorem regular_step_by_step : Regular fun _ _ => 1 :=
  ⟨fun _ => continuousAt_const, fun _ _ => zero_le_one, fun _ _ _ _ => le_rfl⟩

theorem regular_with_speedup : Regular fun ν _ => ν :=
  ⟨fun _ => by fun_prop, fun positive _ => positive.le, fun _ better _ _ => better⟩

theorem regular_with_batches (hc : 1 < c) : Regular fun ν γ => (c - 1) * ν / γ := by
  have d_pos : 0 < c - 1 := by linarith
  refine ⟨fun hγ => .div₀ (by fun_prop) (by fun_prop) hγ.ne', fun _ _ => by positivity, ?_⟩
  intro ν ν' γ γ' positive hν γ_pos hγ
  exact div_le_div₀ (mul_nonneg d_pos.le (by linarith)) (mul_le_mul_of_nonneg_left hν d_pos.le)
    γ_pos hγ

end Loop

open Loop in
theorem limits_of_the_loop : LimitsOfTheLoop := fun _ hc =>
  ⟨(succeeds_iff_progress hc regular_step_by_step).trans (progress_step_by_step hc),
    (succeeds_iff_progress hc regular_with_speedup).trans (progress_with_speedup hc),
    (succeeds_iff_progress hc (regular_with_batches hc)).trans (progress_with_batches hc)⟩

end SatTimeSpace
