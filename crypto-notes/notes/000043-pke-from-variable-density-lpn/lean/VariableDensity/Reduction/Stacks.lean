import VariableDensity.Reduction.Stacks.Cut
import VariableDensity.Reduction.Stacks.TruePaths

/-!
# The program with two stacks (Sections 4.3 to 4.5)

The program sweeps back and forth over the blocks, and opens the locks of one block after the other (`Stacks.Schedule`). A
path holds only two strings of the keys in transit (`Stacks.Step`). The pads can cancel only around a loop through the cut
(`Stacks.Cut`), and if the locks are correct, then the true paths form such a loop (`Stacks.TruePaths`).
-/

noncomputable section
namespace VariableDensity.Stacks
open Complexity Cryptography Finset Function

variable {Guess Copy Counter : Type} [Zero Guess] [Zero Counter] {n m w l : ℕ} {M : Reader Copy Counter (Str l) (m + 1)}
  {κ : Keys (Time n m) Guess w l} {locks : Locks Guess Copy n w l} {r : Fin (n + 1) → Guess}

/-- The node `o`, whose entries are all 0. -/
def start : Node (Time n m) (State Guess Counter n w l) l := ⟨.last, ⟨⟨none, 0, 0, 0⟩, fun _ => none, 0⟩, 0⟩

/-- The only true path that crosses the cut is the one that carries no part of any key, and its memory is clear there. -/
theorem Opening.crosses_once (O : Opening M κ locks r) (v : Node (Time n m) (State Guess Counter n w l) l) :
    v ∈ O.secret ∧ Cut v ↔ v = start := by
  have clear : O.node .last (fun _ => none, none) = start := by
    simp [node, control, bottoms, start, Time.last, O.memory_last, keyIndex_none, carry]
  refine ⟨fun ⟨mem, cut⟩ => ?_, fun eq => eq ▸ ⟨O.mem_secret.2 ⟨_, _, _, clear⟩, rfl, rfl, fun _ _ => rfl⟩⟩
  obtain ⟨t, ν, p, rfl⟩ := O.mem_secret.1 mem
  obtain ⟨rfl : t = .last, rfl : p = none, others⟩ := cut
  have nothing : update ν (Time.last : Time n m).block none = fun _ => none :=
    update_eq_iff.2 ⟨rfl, fun B other => (update_of_ne other ..).symm.trans (others B other)⟩
  rw [← O.node_update _ _ _ none, nothing, clear]

variable [Finite Guess] [Finite Copy]

variable (Guess n w M) in
/-- The program that opens the locks of `n + 1` blocks with the reader `M`. -/
def program : Program (Time n m) (State Guess Counter n w l) (Fin (n + 1)) Guess (Locks Guess Copy n w l) w l where
  block := Time.block
  read := read M
  read_isProj _ _ := by unfold read; fun_prop
  step := step M
  chains := ⟨Time.visits, step_congr M⟩
  cut := Cut
  acyclic := ⟨rank, fun _ _ _ _ _ _ => rank_lt⟩
  start := start

/-- Both sides of the paper's equation list every true path exactly once. -/
theorem Opening.closesUp (O : Opening M κ locks r) : (program Guess n w M).ClosesUp κ locks r O.secret where
  cancel g := by
    rw [O.sum_secret, O.sum_secret]
    calc _ = ∑ t : Time n m, ∑ π, g (O.path t.next (rename t π)) :=
          sum_congr rfl fun t _ => sum_congr rfl fun π _ => congrArg g (O.step_node t π)
      _ = ∑ t : Time n m, ∑ π, g (O.path t.next π) :=
          sum_congr rfl fun t _ => (rename_involutive t).bijective.sum_comp fun π => g (O.path t.next π)
      _ = ∑ t, ∑ π, g (O.path t π) := Time.next_bijective.sum_comp fun t => ∑ π, g (O.path t π)
  crosses_once := O.crosses_once

/-- **The secret.** Suppose that the reader finds the strings of the keys for the times `t₀` in the locks of the right
guesses. Then the true paths close up, and they have `T (W + 1) ^ J` nodes. -/
theorem exists_secret
    (correct : ∀ B p, M.Finds (fun c => vote r (locks (B, r B, p) c)) (carry (κ (.locked B, r B, 0)) 0 p)) :
    ∃ secret, #secret = Fintype.card (Time n m) * (w * l + 1) ^ (n + 1) ∧
      (program Guess n w M).ClosesUp κ locks r secret := by
  choose memory zero succ last using correct
  let O : Opening M κ locks r := ⟨memory, zero, succ, last⟩
  exact ⟨O.secret, O.card_secret, O.closesUp⟩

end VariableDensity.Stacks
