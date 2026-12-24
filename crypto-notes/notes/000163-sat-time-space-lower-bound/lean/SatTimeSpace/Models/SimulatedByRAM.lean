import SatTimeSpace.Models.RAM
import SatTimeSpace.Models.Bounds
/-!
# Models that a RAM simulates (Appendix B.2)
-/
namespace SatTimeSpace
open Filter Shared

variable {M : Model} {c δ : ℝ}

/-- If the space is small enough, a simulation by a RAM costs a factor n^δ. -/
theorem Model.SimulatedByRAM.solvesIn (h : M.SimulatedByRAM) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ A, M.SolvesIn A c ε → RAM.SolvesIn A (c + δ) δ := by
  obtain ⟨k, simulates⟩ := h
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, δ = ε * k + ε := ⟨δ / (k + 1), by positivity, by field_simp⟩
  refine ⟨ε, hε, fun A ⟨P, n₀, solves⟩ => ?_⟩
  obtain ⟨Q, polylog, bounded, simulates⟩ := simulates P
  obtain ⟨n₁, small⟩ := eventually_atTop.1 <|
    eventually_polylog_le (f := fun n => 2 ^ (k + 1) * polylog n) (by fun_prop) hε
  refine ⟨Q, n₀ + n₁ + 1, fun x b asked long => ?_⟩
  obtain ⟨T, s, hT, hs, answers⟩ := solves x b asked (by omega)
  have one : (1 : ℝ) ≤ x.length := by exact_mod_cast (by omega : 1 ≤ x.length)
  have time : (T : ℝ) + 1 ≤ 2 * (x.length : ℝ) ^ c := by linarith [Real.one_le_rpow one hc]
  have space : (s : ℝ) + 1 ≤ 2 * (x.length : ℝ) ^ ε := by linarith [Real.one_le_rpow one hε.le]
  have overhead : 2 * ((s + 1) ^ k * polylog x.length) ≤ (x.length : ℝ) ^ (ε * k + ε) := calc
    _ ≤ 2 * ((2 * (x.length : ℝ) ^ ε) ^ k * polylog x.length) := by gcongr
    _ = ((x.length : ℝ) ^ ε) ^ k * (2 ^ (k + 1) * polylog x.length : ℕ) := by push_cast; ring
    _ ≤ ((x.length : ℝ) ^ ε) ^ k * (x.length : ℝ) ^ ε := by gcongr; exact small _ (by omega)
    _ = _ := by rw [Real.rpow_add (by linarith), Real.rpow_mul (by linarith), Real.rpow_natCast]
  have nonneg : (0 : ℝ) ≤ (s + 1) ^ k * polylog x.length := by positivity
  refine ⟨_, _, ?_, ?_, simulates x b T s answers⟩ <;> push_cast
  · rw [Real.rpow_add (by linarith)]
    nlinarith [Real.one_le_rpow one hc]
  · linarith

/-- A RAM may be given more time and space. -/
theorem RAM.answers_mono {P : List Instruction} {x : List Bool} {b : Bool} {T T' s s' : ℕ}
    (h : RAM.Answers P x b T s) (longer : T ≤ T') (larger : s ≤ s') : RAM.Answers P x b T' s' := by
  obtain ⟨halts, space⟩ := h
  have stays : ∀ {t}, T ≤ t → run P x 0 t = run P x 0 T := run_halted (by rw [halts]; rfl)
  refine ⟨by rw [stays longer]; exact halts, fun t _ => ?_⟩
  obtain ⟨few, short⟩ : (run P x 0 t).InSpace s := by
    rcases le_total t T with early | late
    · exact space t early
    · rw [stays late]; exact space T le_rfl
  exact ⟨few.trans (mod_cast larger), fun r => (short r).trans_le (Nat.pow_le_pow_right two_pos larger)⟩

/-- A simulation with no overhead. -/
theorem Model.SimulatedByRAM.of_answers
    (h : ∀ P, ∃ Q, ∀ x b T s, M.Answers P x b T s → RAM.Answers Q x b T s) : M.SimulatedByRAM :=
  ⟨1, fun P => (h P).imp fun _ same => ⟨fun _ => 1, by fun_prop, fun x b T s answers =>
    RAM.answers_mono (same x b T s answers) (T.le_succ.trans (Nat.le_mul_of_pos_right _ (by simp)))
      (by simp)⟩⟩

/-- The hypothesis can be met. `LogCostRAM.lean` has another example. -/
theorem RAM.simulatedByRAM : RAM.SimulatedByRAM := .of_answers fun P => ⟨P, fun _ _ _ _ h => h⟩

end SatTimeSpace
