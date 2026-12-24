import RamLinearTime.Definitions

/-! # An addition RAM that has halted stays as it is -/

namespace RamLinearTime.AdditionRAM

theorem run_of_halted {p : Program} {x : Input} {g : ℕ → ℕ} {t t' : ℕ} (halted : p.fetch (p.run x g t) ∈ [.accept, .reject])
    (le : t ≤ t') : p.run x g t' = p.run x g t := by
  induction t', le using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    obtain eq | eq : p.fetch (p.run x g t) = .accept ∨ p.fetch (p.run x g t) = .reject := by simpa using halted
    all_goals rw [Program.run, ih, eq, Instr.exec]

end RamLinearTime.AdditionRAM
