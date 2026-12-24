import QuantumIdealCipher.Gates.Registers
import QuantumIdealCipher.Simulator.Explore

/-! # The simulator completes its chains in polynomial time

We go through the routines of `Simulator/Explore` in their order. The control functions search through tuples of
boundedly many cells. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Complexity
set_option synthInstance.maxSize 4096
variable {α : Type} {e : α → Complexity.Tree} {net : α → Network} [∀ a, Coded (net a).Key] {s n : α → ℕ}
  {E : α → Type} [∀ a, Coded (E a)] {c : ∀ a, Control (net a) (s a)} (hnet : PNetwork e net) (hs : PTime e s)
include hnet hs

@[ptime] theorem pslots_known (hn : PTime e n) : PSlots e fun a => known (net := net a) (s := s a) (n a) := by
  have := listed_reg hnet hs
  have : PTime e fun a => (default : (net a).roundShape.Request) := (PTime.const false).pair hnet.roundShape.blank
  constructor <;> dsimp only [known] <;> ptime

@[ptime] theorem pslots_available (hn : PTime e n) : PSlots e fun a => available (net := net a) (s := s a) (n a) := by
  have := listed_reg hnet hs
  constructor <;> dsimp only [available] <;> ptime

@[ptime] theorem ptime_knownRound (hn : PTime e n) (hc : PTime e c) : PTime e fun a => knownRound (n a) (c a) := by
  unfold knownRound
  ptime

@[ptime] theorem ptime_knownPoint (hn : PTime e n) (hc : PTime e c) : PTime e fun a => knownPoint (n a) (c a) := by
  have := listed_reg hnet hs
  unfold knownPoint
  ptime

@[ptime] theorem ptime_knownCipher (hn : PTime e n) (hc : PTime e c) : PTime e fun a => knownCipher (n a) (c a) := by
  have := listed_reg hnet hs
  unfold knownCipher
  ptime

@[ptime] theorem pprogram_check {pairs : ∀ a, List (Slot (net a) (s a) × Slot (net a) (s a))} (hn : PTime e n)
    (hp : PTime e pairs) : PProgram e fun a => (check (n a) (pairs a) : Routine _ _ (E a)) := by
  unfold check
  ptime

@[ptime] theorem pprogram_logNext {j : ∀ a, Fin (s a)} (hj : PTime e j) :
    PProgram e fun a => (logNext (j a) : Routine (net a) _ (E a)) := by
  have := listed_reg hnet hs
  have := listed_candidate (ι := fun a => Slot (net a) (s a)) hnet (by ptime)
  have : PTime e fun a => (default : (net a).Key × ℕ) := hnet.blank.pair (.const 0)
  simp only [logNext]
  ptime

@[ptime] theorem pprogram_fetch : PProgram e fun a => (fetch : Routine (net a) (s a) _) := by
  have := listed_reg hnet hs
  unfold fetch
  ptime

@[ptime] theorem pprogram_explore : PProgram e fun a => (explore : Routine (net a) (s a) _) := by
  unfold explore pairsWith
  ptime

end QuantumIdealCipher.Sim
