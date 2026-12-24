import OneWayToHiding.Memory.Theorems

/-! # The walk costs O(1) runs

With k kinds of gate, a step costs at most (36 + 24 k) h, and she costs about n h. The further factor 520 in the constant below
covers the memory, and an attacker so small that 128 blocks are far more than she needs. -/

noncomputable section
namespace OneWayToHiding
open Shared.Quantum
variable {a b k h n l t T : ℕ} {A : Attacker a b}

theorem Attacker.fits_of_gates {gates : List QGate} (hers : ∀ g, .gate g ∈ A.circuit → g.gate ∈ gates)
    (one : ∀ m m', .access m ∈ A.circuit → .access m' ∈ A.circuit → m = m') (width : 2 * (a + b) ≤ h)
    (cost : A.circuit.cost ⟨h, h, h⟩ < n * h) : A.Fits gates.length h n where
  gates := ⟨0, gates, le_rfl, fun g mem => .inr (hers g mem)⟩
  oneArray := one
  width := width
  cost := cost

/-- The budget for `t` steps, in terms of any bound `T` on four times the cost of n + 1 steps. -/
theorem Extractor.WithinSteps.uses {E : Extractor A} (within : E.WithinSteps k h n l t)
    (total : 4 * (n + 1) * (stepGates k h l + 4 * h) ≤ T) :
    E.Uses ⟨h, h, h⟩ (T * ((t + 1) / (n + 1))) (T + 4 * A.circuit.memory) := by
  intro P hP
  obtain ⟨cost, memory⟩ := within ⟨h, h, h⟩ P hP
  generalize stepGates k h l = step at *
  refine ⟨cost.trans ?_, memory.trans (Nat.add_le_add_right (le_trans (by gcongr <;> omega) total) _)⟩
  have total : (4 * (n + 1) * (step + 4 * h) : ℝ) ≤ T := by exact_mod_cast total
  calc ((t + 1) * step + t * (h + h + 2 * h) : ℝ)
      ≤ 4 * (t + 1) * (step + 4 * h) := by
        linarith [show (0 : ℝ) ≤ 3 * (t + 1) * (step + 4 * h) + 4 * h by positivity]
    _ = 4 * (n + 1) * (step + 4 * h) * ((t + 1) / (n + 1)) := by field_simp
    _ ≤ T * ((t + 1) / (n + 1)) := mul_le_mul_of_nonneg_right total (by positivity)

theorem constant_overhead : ConstantOverhead := by
  refine fun gates => ⟨520 * (36 + 24 * gates.length), ?_⟩
  intro a b A h T n l cost memory hers one cheap width dear some
  have many : 128 ≤ n := Nat.le_add_left ..
  have few : n ≤ 2 ^ l := Nat.le_pow_clog one_lt_two n
  have seven : 7 ≤ h := ((Nat.pow_le_pow_iff_right one_lt_two).1 (many.trans few)).trans dear
  have blocks : T < n * h ∧ (n + 1) * h ≤ 130 * T := by
    have := Nat.div_add_mod' T h
    have := Nat.mod_lt T (show 0 < h by omega)
    simp only [n, add_mul]; omega
  have step : stepGates gates.length h l + 4 * h ≤ (36 + 24 * gates.length) * h := by simp only [stepGates, add_mul]; omega
  have uses {E : Extractor A} {t} (within : E.WithinSteps gates.length h n l t) :
      E.Uses ⟨h, h, h⟩ (cost t) memory := by
    have := within.uses (T := 520 * (36 + 24 * gates.length) * T) (by
      linarith only [Nat.mul_le_mul_left (4 * (n + 1)) step, Nat.mul_le_mul_left (4 * (36 + 24 * gates.length)) blocks.2])
    rwa [Nat.cast_mul] at this
  have fits := A.fits_of_gates hers one width (cheap.trans_lt blocks.1)
  obtain ⟨detector, resources, detects⟩ := detecting_circuit a b A _ h n l fits many few
  obtain ⟨finder, within, finds⟩ := finding_circuit a b A _ h n l fits few
  exact ⟨⟨detector, fun t => ⟨uses (resources t).1, (resources t).2⟩, detects⟩, finder, fun t => uses (within t), finds⟩

end OneWayToHiding
