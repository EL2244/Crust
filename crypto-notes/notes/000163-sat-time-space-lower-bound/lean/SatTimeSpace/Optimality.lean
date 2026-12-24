import SatTimeSpace.FullExponent.ThreeSteps
import SatTimeSpace.Optimality.Existence
import SatTimeSpace.Optimality.AlternationTrading
/-!
# Optimality within a system of rules (Section 11)

The four rules may be applied in any order, and no order does better than the proof of the main
theorem. They reach c* because they can take every step of that proof (`Optimality/Existence.lean`).
That they go no further is an induction on derivations (`Optimality/Nonexistence.lean`). Without
hiding the limit is 2 cos(π/7), which gives the theorem of Buss and Williams for their reduced rules.
-/
namespace SatTimeSpace
namespace RuleSystem

variable {sys : System} {c : ℝ}

/-! ## The rules reach the limits -/

/-- Without hiding, the rules run the loop with segments verified step by step. -/
theorem loop_steps (hc : 1 ≤ c) :
    Loop.Steps c (fun _ _ => 1) {ν | DerivesSpeedup sys c ν} {γ | DerivesComplement sys c γ} where
  speedup_one := derives_speedup_one
  complementation_one := derives_complement_one
  lower ν speedup γ complement hν hγ := by
    have γ_pos : 0 < γ := by linarith
    rw [show c * ν / (ν + γ) = c * (ν * 1 / γ) / (1 + ν * 1 / γ) by field_simp; ring]
    exact (DerivesSpeedup.batch speedup hν.le γ_pos complement).speedup (by positivity)
  raise _ _ _ complement _ _ _ _ hη _ fast :=
    DerivesJoined.by_intervals complement hc hη.le le_rfl (interval_step_by_step (by linarith))

theorem succeeds_below_c₀ (hc : 1 < c) (below : c < c₀) : Succeeds sys c := by
  obtain ⟨ν, speedup, -, fast⟩ := (loop_steps (sys := sys) hc.le).reach_goal hc
    Loop.regular_step_by_step ((Loop.progress_step_by_step hc).2 below)
  exact ⟨ν * 1, by linarith, speedup 1 zero_le_one⟩

/-- With hiding, they make every improvement of the main proof. -/
theorem improvements {c : ℚ} (hc : (1 : ℝ) ≤ c) :
    Improvements c (DerivesSpeedup .withHiding c ·) (DerivesComplement .withHiding c ·)
      (DerivesBatch .withHiding c ·) (DerivesJoined .withHiding c · ·) where
  speedup_one := by push_cast; exact derives_speedup_one
  complement_one := by push_cast; exact derives_complement_one
  batch_of_speedup hν hγ speedup complement := by
    simpa using speedup.batch (mod_cast hν) (mod_cast one_pos.trans_le hγ) complement
  speedup_of_batch hβ batch := by push_cast; exact batch.speedup (mod_cast hβ)
  complement_of_batch hβ _ hη _ enough fast batch complement :=
    complement.by_intervals hc (mod_cast hη) le_rfl
      (interval_in_batches (mod_cast hβ) (mod_cast hη) (mod_cast enough) (mod_cast fast) batch)
  less_time hβ _ hη _ hz hκ enough fast batch complement joined := by
    rw [Rat.cast_mul] at joined
    exact joined.by_intervals hc (mod_cast hη) (mod_cast hκ) (interval_by_complementation (mod_cast hβ)
      (mod_cast hη) (mod_cast hz) (mod_cast enough) (mod_cast fast) batch complement)
  joined_of_complement hγ γ_le complement := by
    push_cast; exact derives_joined (mod_cast one_pos.trans_le hγ) (mod_cast γ_le) complement
  batch_of_joined hν hη _ speedup joined := by
    push_cast; exact speedup.batch (mod_cast hν) (mod_cast hη) joined

theorem succeeds_below_cStar (hc : 1 < c) (below : c < cStar) : Succeeds .withHiding c := by
  obtain ⟨q, above, below⟩ :=
    exists_rat_btwn (max_lt below (by linarith [value_cStar.1] : 1.9 < cStar))
  obtain ⟨above, large⟩ := max_lt_iff.1 above
  obtain ⟨ν, -, fast, speedup⟩ := (improvements (c := q) (by linarith)).reach_fast_speedup large.le below
  refine Succeeds.mono ⟨ν * 1, ?_, speedup 1 zero_le_one⟩ hc.le above.le
  rw [mul_one, lt_div_iff₀' (by linarith)]
  exact_mod_cast fast

/-! ## They go no further -/

theorem Critical.lt_of_succeeds {critical γ ν μ : ℝ} (K : Critical sys critical γ ν μ) (hc : 1 < c) :
    Succeeds sys c → c < critical := fun ⟨_, fast, derivation⟩ => not_le.1 fun above =>
  not_le.2 ((lt_div_iff₀' (by linarith)).1 fast) (K.no_fast_speedup above zero_le_one derivation)

end RuleSystem

open RuleSystem in
/-- **Theorem 11.2.** -/
theorem limit_of_the_rules : LimitOfTheRules := fun _ hc =>
  ⟨⟨critical_withoutHiding.lt_of_succeeds hc, succeeds_below_c₀ hc⟩,
    ⟨critical_withHiding.lt_of_succeeds hc, succeeds_below_cStar hc⟩⟩

open RuleSystem in
/-- **The end of Section 11.3.** From the limit on, the rules do not put nondeterministic or
co-nondeterministic time t^τ₀, on inputs of length t^L, into a smaller nondeterministic time. -/
theorem no_faster_verification {c L τ₀ τ : ℝ} (hL : 0 ≤ L) (long : L ≤ τ₀) :
    (c₀ ≤ c → Derivable .withoutHiding c ⟨0, 0, L, c * τ₀, rhoBar .withoutHiding c L τ₀⟩ τ → τ₀ ≤ τ) ∧
      (cStar ≤ c → Derivable .withHiding c ⟨0, 0, L, c * τ₀, rhoBar .withHiding c L τ₀⟩ τ → τ₀ ≤ τ) :=
  ⟨fun above => critical_withoutHiding.no_faster_verification above hL long,
    fun above => critical_withHiding.no_faster_verification above hL long⟩

open AlternationTrading in
/-- **Corollary 11.4** and its converse. -/
theorem limit_of_alternation_trading : LimitOfAlternationTrading := fun _ hc =>
  ⟨fun refutes => not_le.1 fun above => no_refutation above refutes, refutation hc⟩

end SatTimeSpace
