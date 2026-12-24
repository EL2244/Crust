import Shared.Complexity.Machines.Commands

/-!
# Stack machines and commands

This file tests `StackMachine`, `RunIn` and `Cmd.RunBy`, which serve to build Turing machines. A known machine runs as it should,
and so does the Turing machine that follows it. The types of states and stacks have to be finite for the notion to have a
meaning, and `StackMachine.exists_machine` asks for that.
-/

noncomputable section

namespace Complexity.Sanity.StackMachineCommands

open StackMachine

/-- Push the input, and then pop and print. -/
def reverser : StackMachine Bool Unit where
  start := false
  action
    | false, some b, _ => { next := some false, inputMove := .right, op := fun _ => .push b }
    | false, none, _ => { next := some true }
    | true, _, top => { next := (top ()).map fun _ => true, op := fun _ => .pop, print := top () }

/-- The machine reverses a string of three bits in 8 steps, no fewer. -/
theorem reverser_example : (reverser.run [true, false, false] 8).state = none ∧
    (reverser.run [true, false, false] 8).output = [false, false, true] ∧ (reverser.run [true, false, false] 7).state ≠ none := by
  decide

/-- Some Turing machine does the same within 16 steps, and has not halted after 14. -/
theorem reverser_turing : ∃ M : TuringMachine, M.Outputs [true, false, false] [false, false, true] 16 ∧
    ∀ y, ¬ M.Outputs [true, false, false] y 14 :=
  let ⟨M, out, _⟩ := reverser.exists_machine
  ⟨M, (out _ _ 8).2 ⟨reverser_example.1, reverser_example.2.1⟩, fun y h => reverser_example.2.2 ((out _ y 7).1 h).1⟩

/-- With infinitely many states a stack machine decides every language in linear time. -/
theorem infinite_states_decide (L : List Bool → Bool) : ∃ S : StackMachine (List Bool) Empty, ∀ x,
    (S.run x (x.length + 1)).state = none ∧ (S.run x (x.length + 1)).output = [L x] := by
  let S : StackMachine (List Bool) Empty :=
    { start := []
      action := fun | q, some b, _ => { next := some (q ++ [b]), inputMove := .right } | q, none, _ => { next := none, print := L q } }
  refine ⟨S, fun x => ?_⟩
  have reads (i) (le : i ≤ x.length) : S.run x i = ⟨some (x.take i), i + 1, fun _ => [], []⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_succ, ih (by omega)]
      simp only [step, TuringMachine.inputCell, List.getElem?_eq_getElem le, S, List.take_succ_eq_append_getElem le]
      exact congrArg (Config.mk _ · _ _) (by simp only [Move.offset]; omega)
  rw [run_succ, reads _ le_rfl]
  simp [step, TuringMachine.inputCell, S]

open Stacks

/-- A machine for the empty command copies its input in linear time and space. -/
theorem skip_copies {T : TuringMachine} (h : Cmd.skip.RunBy T) (x : List Bool) :
    T.Outputs x x (6 * x.length + 8) ∧ T.UsesSpace x (2 * x.length + 2) :=
  ⟨(h.time .skip).mono (by omega), (h.space (.of_run .skip (by rintro ⟨_ | _, _ | _⟩ <;> simp [St.get] <;> omega)) le_rfl (by omega)).2⟩

/-- No machine carries out both the empty command and the command that pushes a bit on the stack `B`. -/
theorem runBy_separates (T : TuringMachine) : ¬ (Cmd.skip.RunBy T ∧ (Cmd.push B true).RunBy T) := fun ⟨h, h'⟩ => by
  simpa using (h.time (x := []) .skip).unique (h'.time (x := []) (y := [true]) .push)

/-- A run within the height `h` begins and ends within it. -/
theorem runIn_ends_low {h c s s'} (run : RunIn h c s s') (k : Name) : (s.get k).length ≤ h ∧ (s'.get k).length ≤ h :=
  let ⟨j, e, low⟩ := run.stays (w := []) _ _ c.contains
  ⟨low 0 j.zero_le k, by have := low j le_rfl k; rwa [e] at this⟩

end Complexity.Sanity.StackMachineCommands
