import QuantumIdealCipher.Gates.Exploring
import QuantumIdealCipher.Gates.Recovering
import QuantumIdealCipher.Simulator

/-! # The simulator runs in polynomial time

It is a sequence of routines that explore, store and recover, and each of these runs in polynomial time. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Complexity
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s : α → ℕ}
  {E : α → Type} [∀ a, Coded (E a)] (hnet : PNetwork e net) (hs : PTime e s)
include hnet hs

@[ptime] theorem pprogram_build : PProgram e fun a => (build : Routine (net a) (s a) _) := by
  unfold build
  ptime

@[ptime] theorem pslots_flagged : PSlots e fun a => flagged (net := net a) (s := s a) := by
  have := listed_reg hnet hs
  constructor <;> dsimp only [flagged] <;> ptime

@[ptime] theorem pprogram_forget : PProgram e fun a => (forget : Routine (net a) (s a) (E a)) := by
  have := listed_reg hnet hs
  simp only [forget, compare]
  ptime

/-- **The simulator is a polynomial-time program**, if its tables have polynomially many cells. -/
theorem pprogram_simulator : PProgram e fun a => simulator (net a) (s a) := by
  have := listed_reg hnet hs
  unfold simulator decompress respond
  ptime

end QuantumIdealCipher.Sim
