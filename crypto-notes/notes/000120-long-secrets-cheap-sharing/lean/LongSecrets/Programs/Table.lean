import LongSecrets.Programs.Paths
/-!
# Two turns with an enormous memory (Section 4.2)

The memory is a table with one bit at each address in `{0,1}ⁿ`. The servers move the marked entry to the address `y`, the truth table
of `f` is added to the memory, and the servers move the entry back.
-/
namespace LongSecrets
open Finset Equiv Function
variable {n : ℕ}

/-- The states of the memory. -/
abbrev Table (n : ℕ) := (Fin n → Bool) → ZMod 2

/-- If its input is `1`, server `i` swaps every two entries whose addresses differ only in position `i`. -/
def swaps (i : Fin n) : Reads (fun _ : Fin n => Bool) (Perm (Table n)) where
  server := i
  choose y := Involutive.toPerm (fun table a => table (update a i (a i ^^ y))) fun table => by simp

theorem run_swaps {l : List (Fin n)} (hl : l.Nodup) (y : Fin n → Bool) (table : Table n) (a : Fin n → Bool) :
    run (l.map swaps) y table a = table fun i => if i ∈ l then a i ^^ y i else a i := by
  induction l generalizing table with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, run_cons, ih hl.2]
    refine congrArg table (funext fun i => ?_)
    by_cases h : i = j <;> simp [h, hl.1, swaps]

/-- Two rounds of swaps. The server that begins the second round first adds the truth table of `f`. -/
def tableProgram (f : (Fin (n + 1) → Bool) → Bool) : Program (fun _ : Fin (n + 1) => Bool) (Table (n + 1)) :=
  (List.finRange (n + 1)).map swaps ++
    ⟨0, fun y => (Equiv.addRight fun a => if f a then 1 else 0).trans ((swaps 0).choose y)⟩ ::
      ((List.finRange n).map Fin.succ).map swaps

variable (f : (Fin (n + 1) → Bool) → Bool)

theorem computes_tableProgram : ComputesFromEveryState (tableProgram f) f := by
  refine ⟨fun table => table fun _ => false, card_equiv (Equiv.addRight 1) (by simp), fun y table => ?_⟩
  have rounds : run (tableProgram f) y table = run ((List.finRange (n + 1)).map swaps) y
      (run ((List.finRange (n + 1)).map swaps) y table + fun a => if f a then 1 else 0) := by
    rw [tableProgram, run_append, List.finRange_succ]
    rfl
  simp [rounds, run_swaps (List.nodup_finRange _)]

theorem turns_tableProgram (i : Fin (n + 1)) : turns (tableProgram f) i = 2 := by
  have schedule : (tableProgram f).map (·.server) = List.finRange (n + 1) ++ List.finRange (n + 1) := by
    simp [tableProgram, List.finRange_succ, swaps, comp_def]
  rw [turns, schedule, List.count_append, List.count_finRange]

end LongSecrets
