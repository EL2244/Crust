import MALowerBound.Definitions.Oracles
import Shared.Complexity.Machines.Basic

/-! # Runs of an oracle machine -/

namespace MALowerBound.OracleMachine

open Complexity

variable {M : OracleMachine} {A : Lang} {x : List Bool}

theorem runWith_succ (t : ℕ) : M.runWith A x (t + 1) = M.stepWith A x (M.runWith A x t) :=
  Function.iterate_succ_apply' ..

theorem stepWith_of_halted {c : M.Config} (halted : c.state = none) : M.stepWith A x c = c := by
  rw [stepWith, halted]
  exact TuringMachine.step_of_halted halted

/-- A machine that has halted stays as it is. -/
theorem runWith_eq_of_halted {t u : ℕ} (ht : (M.runWith A x t).state = none) (hu : (M.runWith A x u).state = none) :
    M.runWith A x t = M.runWith A x u := by
  have stays {t : ℕ} (u : ℕ) (h : (M.runWith A x t).state = none) : M.runWith A x (u + t) = M.runWith A x t :=
    (Function.iterate_add_apply ..).trans (Function.iterate_fixed (stepWith_of_halted h) u)
  rw [← stays u ht, add_comm, stays t hu]

/-- The input head stays on the input. -/
theorem inputHead_runWith_le (t : ℕ) : (M.runWith A x t).inputHead ≤ x.length + 1 := by
  induction t with
  | zero => exact Nat.le_add_left ..
  | succ t ih =>
    rw [runWith_succ, stepWith, TuringMachine.step]
    repeat' split
    exacts [ih, ih, min_le_right ..]

end MALowerBound.OracleMachine
