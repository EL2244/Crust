import Bisection.Certificate.LastStep
import Bisection.Run.Final

/-! # The kernel runs the last step

These are the four numbers of (7.11), before the factor `κ²`. Each is within 10⁻⁶ of the paper's. -/

namespace Bisection.Certificate

-- One computation at a time, to save memory.
set_option Elab.async false

/-- The result of the last step, in ten-millionths. -/
noncomputable def lastBound (c : Bool) (tables : Stored) (F : Bool → Bool → Bool) : Nat :=
  10 ^ 7 * lastStepFrom c (finalState c) tables F / 2 ^ 80

store redLast := lastTables true (finalState true)

theorem redLast_eq : redLast = lastTables true (finalState true) := by decide +kernel
theorem one_red : 5000008 ≤ lastBound true redLast fun a _ => a := by decide +kernel
theorem both_red : 4599419 ≤ lastBound true redLast and := by decide +kernel

store blueLast := lastTables false (finalState false)

theorem blueLast_eq : blueLast = lastTables false (finalState false) := by decide +kernel
theorem one_blue : 4999977 ≤ lastBound false blueLast fun a _ => a := by decide +kernel
theorem both_blue : 4599387 ≤ lastBound false blueLast and := by decide +kernel

end Bisection.Certificate
