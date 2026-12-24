import SatTimeSpace.Optimality.Rules
/-!
# Existence of derivations (Section 11.2)

Each step of the lower bound has an analogue in the system of rules, under the same inequalities
between the exponents. The properties are stated for all scales and all numbers of strings, so the
paper's fact (ii) on scaling is not needed.
-/
namespace SatTimeSpace.RuleSystem

/-! ## The properties -/

/-- Speedup°(ν). -/
def DerivesSpeedup (sys : System) (c ν : ℝ) : Prop :=
  ∀ a, 0 ≤ a → Derivable sys c ⟨0, 0, 0, a, a⟩ (ν * a)

/-- Batch°(β). -/
def DerivesBatch (sys : System) (c β : ℝ) : Prop :=
  ∀ a R, 0 ≤ a → β * a ≤ R → Derivable sys c ⟨R, 0, 0, a, a⟩ (R + (c - 1) * β * a)

/-- If one computation, on an input of length t^x, takes time t^(η x), then t^k lists of t^(κ x) such
computations take time t^(k + c κ x). -/
def DerivesJoined (sys : System) (c η κ : ℝ) : Prop :=
  ∀ u v b a ρ k x, 0 ≤ k → 0 ≤ x → b ≤ x → u + max b v ≤ k + κ * x →
    Derivable sys c ⟨0, 0, b, a, ρ⟩ (η * x) → Derivable sys c ⟨u, v, b, a, ρ⟩ (k + c * (κ * x))

/-- Complement°(γ), together with the Slowdown that leads to it. -/
abbrev DerivesComplement (sys : System) (c γ : ℝ) : Prop := DerivesJoined sys c γ 1

/-- σ'_η ⊩ τ: an interval of the machine made from cases of exponent η has the exponent τ. -/
def DerivesInterval (sys : System) (c η τ : ℝ) : Prop :=
  ∀ x, 0 ≤ x → Derivable sys c ⟨0, 0, x, (c * η - 1) * x, rhoBar sys c x (η * x)⟩ (τ * x)

variable {sys : System} {c ν β γ η κ z u b a ρ r R τ : ℝ}

/-! ## Cutting a computation -/

/-- Subdivision into t^R pieces of t^r steps. -/
theorem Derivable.cut (hR : 0 ≤ R) (hr : 0 ≤ r) (sum : a = R + r)
    (pieces : Derivable sys c ⟨u, R, b, r, min ρ r⟩ τ) : Derivable sys c ⟨u, 0, b, a, ρ⟩ τ :=
  .subdivision R hR (by linarith) (by rwa [zero_add, sum, add_sub_cancel_left])

/-- Lemma 8.4: segments that read few bits lose their input and are verified in batches. -/
theorem DerivesBatch.segments (batch : DerivesBatch sys c β) (hβ : 0 ≤ β) (hr : 0 ≤ r) (few : r ≤ ρ)
    (enough : β * r ≤ R) (sum : a = R + r) (fast : R + (c - 1) * β * r ≤ τ) :
    Derivable sys c ⟨0, 0, b, a, ρ⟩ τ :=
  .cut ((mul_nonneg hβ hr).trans enough) hr sum <| .inputRemoval (min_eq_right few) <| by
    rw [zero_add]; exact (batch r R hr enough).weaken fast

theorem rhoBar_block (x η : ℝ) : rhoBar .withHiding c x (η * x) = (η - 1) * x := by
  by_cases zero : x = 0
  · rw [zero, rhoBar_zero]; ring
  · rw [rhoBar_withHiding zero]; ring

/-- Equation (11.1): apply Slowdown, and cut the resulting machine into t^x intervals. -/
theorem DerivesJoined.by_intervals (joined : DerivesJoined sys c τ κ) (hc : 1 ≤ c) (hη : 1 ≤ η)
    (hκ : 1 ≤ κ) (interval : DerivesInterval sys c η τ) : DerivesJoined sys c η κ := by
  intro u v b a ρ k x hk hx hb room one
  have long : x ≤ η * x := le_mul_of_one_le_left hx hη
  have slower : η * x ≤ c * (η * x) := le_mul_of_one_le_left (hx.trans long) hc
  have block : rhoBar sys c x (η * x) ≤ (c * η - 1) * x := by
    by_cases zero : x = 0
    · simp [zero, rhoBar_zero]
    · linarith [(rhoBar_bounds (sys := sys) (c := c) zero long).2]
  refine .slowdown (k + κ * x - x) x (η * x) (by linarith [le_mul_of_one_le_left hx hκ]) hb long
    (by linarith) one (.cut (r := (c * η - 1) * x) hx (by linarith) (by ring) ?_)
  rw [min_eq_left block]
  exact joined _ _ _ _ _ k x hk hx le_rfl (by rw [max_self]; linarith) (interval x hx)

/-! ## The steps that hold in both systems -/

theorem derives_speedup_one : DerivesSpeedup sys c 1 := fun _ _ => .execution (by linarith)

theorem derives_complement_one : DerivesComplement sys c 1 := fun _ _ _ _ _ k x hk _ hb room one =>
  .slowdown k (1 * x) (1 * x) hk (by linarith) le_rfl room one (.execution (by linarith))

/-- Lemma 7.3 for κ = 1, and the first step of Proposition 10.3 in general. -/
theorem DerivesSpeedup.batch (speedup : DerivesSpeedup sys c ν) (hν : 0 ≤ ν) (hη : 0 < η)
    (joined : DerivesJoined sys c η κ) : DerivesBatch sys c (ν * κ / η) := by
  intro a R ha enough
  have length : κ * (ν * a / η) = ν * κ / η * a := by ring
  refine (joined R 0 0 a a (R - ν * κ / η * a) (ν * a / η) (by linarith) (by positivity) (by positivity)
    (by rw [max_self, length]; linarith) ?_).weaken (le_of_eq (by ring))
  rw [mul_div_cancel₀ _ hη.ne']
  exact speedup a ha

/-- Lemma 7.4. -/
theorem DerivesBatch.speedup (batch : DerivesBatch sys c β) (hβ : 0 ≤ β) :
    DerivesSpeedup sys c (c * β / (1 + β)) := fun a ha =>
  have : 0 < 1 + β := by linarith
  batch.segments (r := a / (1 + β)) hβ (by positivity) (div_le_self ha (by linarith)) le_rfl
    (by field_simp; ring) (le_of_eq (by ring))

/-- The last step of Proposition 10.3. -/
theorem derives_joined (hγ : 0 < γ) (γ_le : γ ≤ c) (complement : DerivesComplement sys c γ) :
    DerivesJoined sys c c (c / γ) := by
  intro u v b a ρ k x hk hx hb room one
  have longer : x ≤ c / γ * x := le_mul_of_one_le_left hx ((one_le_div hγ).2 γ_le)
  refine (complement u v b a ρ k (c / γ * x) hk (hx.trans longer) (hb.trans longer)
    (by rwa [one_mul]) ?_).weaken (by rw [one_mul])
  rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne']

/-- An interval is run step by step. -/
theorem interval_step_by_step (fast : c * η - 1 ≤ γ) : DerivesInterval sys c η γ := fun _ hx =>
  .execution (by linarith [mul_le_mul_of_nonneg_right fast hx])

/-! ## The steps that need hiding -/

/-- Proposition 8.5: the segments of an interval are verified in batches. -/
theorem interval_in_batches (hβ : 0 ≤ β) (hη : 1 ≤ η) (enough : β * (η - 1) ≤ (c - 1) * η)
    (fast : (c - 1) * η + (c - 1) * β * (η - 1) ≤ γ) (batch : DerivesBatch .withHiding c β) :
    DerivesInterval .withHiding c η γ := fun x hx =>
  batch.segments (R := (c - 1) * η * x) hβ (mul_nonneg (sub_nonneg.2 hη) hx) (rhoBar_block x η).ge
    (by linarith [mul_le_mul_of_nonneg_right enough hx]) (by ring)
    (by linarith [mul_le_mul_of_nonneg_right fast hx])

/-- Lemma 10.1: an interval is cut into t^(z x) parts, and complementation is used inside it. -/
theorem interval_by_complementation (hβ : 0 ≤ β) (hη : 1 ≤ η) (hz : 1 ≤ z)
    (enough : β * (η - 1) ≤ (c - 1) * η - z) (fast : (c - 1) * η + (c - 1) * β * (η - 1) ≤ (1 + γ) * z)
    (batch : DerivesBatch .withHiding c β) (complement : DerivesComplement .withHiding c γ) :
    DerivesInterval .withHiding c η (c * z) := by
  intro x hx
  have block : 0 ≤ (η - 1) * x := mul_nonneg (sub_nonneg.2 hη) hx
  have parts : x ≤ z * x := le_mul_of_one_le_left hx hz
  have fills : β * ((η - 1) * x) ≤ ((c - 1) * η - z) * x := by
    linarith [mul_le_mul_of_nonneg_right enough hx]
  have segments := (mul_nonneg hβ block).trans fills
  refine .cut (hx.trans parts) (add_nonneg segments block) (by ring) ?_
  refine (complement _ _ _ _ _ 0 (z * x) le_rfl (hx.trans parts) parts
    (by rw [max_eq_right parts, one_mul]) ?_).weaken (by linarith)
  exact batch.segments hβ block (le_min (rhoBar_block x η).ge (by linarith)) fills rfl
    (by linarith [mul_le_mul_of_nonneg_right fast hx])

end SatTimeSpace.RuleSystem
