import RamSpace.Background.Universal.Step
import Shared.Complexity.Machines.Basic

/-! # Every Turing machine has a description

With its description, `step` follows the run of the machine exactly, and a snapshot is about as long as the space in use. -/

namespace RamSpace.Universal

open Complexity

noncomputable def table {ι : Type} [Numbered ι] [Counted ι] (f : ι → ℕ) : ℕ := (exists_table f).choose

theorem entry_table {ι : Type} [Numbered ι] [Counted ι] (f : ι → ℕ) (i : ι) : entry (table f) (num i) = f i :=
  (exists_table f).choose_spec i

theorem entry_table_fin {n i : ℕ} (f : Fin n → ℕ) (h : i < n) : entry (table f) i = f ⟨i, h⟩ := entry_table f ⟨i, h⟩

noncomputable def row (l : List ℕ) : ℕ := table l.get

theorem entry_row {l : List ℕ} {i : ℕ} (h : i < l.length) : entry (row l) i = l[i] := entry_table_fin _ h

def moveNumber : Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

noncomputable def actionNumber {q k : ℕ} (a : TuringMachine.Action q k) : ℕ :=
  row [num a.next, moveNumber a.inputMove, table fun k => num (a.write k), table fun k => moveNumber (a.move k), num a.print]

noncomputable def description (T : TuringMachine) : ℕ :=
  row [2 ^ T.tapes, num (some T.start), table fun q => table fun b => table fun cells => actionNumber (T.action q b cells)]

theorem distance_neighbor (p : ℕ) (m : Move) : distance (neighbor p (moveNumber m)) = m.offset + distance p := by
  cases m <;> simp only [distance, neighbor, moveNumber, Move.offset] <;> grind

theorem distance_eq_zero {p : ℕ} : distance p = 0 ↔ p = 0 := by unfold distance; omega

variable {T : TuringMachine} {z : List Bool} {c : T.Config} {σ : Snapshot}

/-- The snapshot `σ` stands for the configuration `c`. -/
structure Shows (σ : Snapshot) (c : T.Config) : Prop where
  state : σ.1 = num c.state
  inputHead : σ.2.1 = c.inputHead
  tape (k : Fin T.tapes) (p : ℕ) : digit σ.2.2.1 (T.tapes * p + k) = num (c.tape k (c.head k + distance p))
  no_tape (j : ℕ) : T.tapes = 0 → digit σ.2.2.1 j = 0
  output : σ.2.2.2 = c.output

theorem Shows.halted (h : Shows σ c) : σ.1 = 0 ↔ c.state = none := h.state ▸ num_injective.eq_iff (b := none)

theorem Shows.scanned (h : Shows σ c) : σ.2.2.1 % 3 ^ T.tapes = num fun k => c.tape k (c.head k) :=
  (ofDigits_digits ..).symm.trans (congrArg (ofDigits 3) (funext fun k => by simpa [distance, digit] using h.tape k 0))

theorem Shows.step (h : Shows σ c) : Shows (step (description T) z σ) (T.step z c) := by
  rcases hq : c.state with _ | q
  · rwa [Universal.step, ite_eq_left (h.halted.2 hq), TuringMachine.step_of_halted hq]
  have state : σ.1 = num q + 1 := h.state.trans (congrArg num hq)
  have tapes : (entry (description T) 0).log2 = T.tapes := by simp [description, entry_row]
  have action : entry (entry (entry (entry (description T) 2) (σ.1 - 1)) (num (TuringMachine.inputCell z σ.2.1)))
      (σ.2.2.1 % 3 ^ T.tapes) = actionNumber (T.act z c q) := by
    simp [description, entry_row, state, h.scanned, h.inputHead, entry_table, TuringMachine.act]
  rw [Universal.step, ite_eq_right (by omega), tapes, action, TuringMachine.step_of_running hq]
  generalize T.act z c q = a
  constructor
  case state => simp [actionNumber, entry_row]
  case inputHead =>
    have : (moveNumber a.inputMove : ℤ) = a.inputMove.offset + 1 := by cases a.inputMove <;> rfl
    have : entry (actionNumber a) 1 = moveNumber a.inputMove := entry_row (by simp)
    have := h.inputHead
    dsimp only
    omega
  case tape =>
    intro k p
    have writes : entry (entry (actionNumber a) 2) k = num (a.write k) := by simp [actionNumber, entry_row, entry_table_fin]
    have moves : entry (entry (actionNumber a) 3) k = moveNumber (a.move k) := by
      simp [actionNumber, entry_row, entry_table_fin]
    dsimp only
    rw [digit_newTapes, newDigit, ite_eq_right k.pos.ne', Nat.mul_add_div k.pos, Nat.div_eq_of_lt k.2, Nat.mul_add_mod,
      Nat.mod_eq_of_lt k.2, add_zero, writes, moves, h.tape, add_assoc, ← distance_neighbor, apply_ite num,
      Nat.mod_eq_of_lt (show num (a.write k) < 3 from num_lt _)]
    simp only [add_eq_left, distance_eq_zero]
  case no_tape => exact fun j zero => (digit_newTapes ..).trans (ite_eq_left zero)
  case output =>
    dsimp only
    rw [h.output, show entry (actionNumber a) 4 = num a.print from entry_row (by simp)]
    rcases a.print with _ | _ | _ <;> rfl

theorem shows_run (T : TuringMachine) (z : List Bool) (t : ℕ) :
    Shows ((step (description T) z)^[t] (start (description T))) (T.run z t) := by
  induction t with
  | zero =>
    have blank (j) : digit 0 j = 0 := by simp [digit]
    exact ⟨entry_row (by simp), rfl, fun _ _ => blank _, fun _ _ => blank _, rfl⟩
  | succ t ih => exact Function.iterate_succ_apply' .. ▸ ih.step

/-- The tapes of a run in space `s` are blank from the place `4s + 1` on. -/
theorem Shows.size_tapes_le {t s : ℕ} (h : Shows σ (T.run z t)) (within : T.UsesSpace z s) :
    size σ.2.2.1 ≤ 2 * (T.tapes * (4 * s + 1)) := by
  suffices σ.2.2.1 < 3 ^ (T.tapes * (4 * s + 1)) from
    Nat.size_le.2 (this.trans_le (pow_mul 2 2 _ ▸ Nat.pow_le_pow_left (by decide) _))
  refine lt_three_pow_iff.2 fun j le => ?_
  rcases Nat.eq_zero_or_pos T.tapes with zero | pos
  · exact h.no_tape j zero
  have far : 4 * s + 1 ≤ j / T.tapes := (Nat.le_div_iff_mul_le pos).2 (Nat.mul_comm .. ▸ le)
  have cell := h.tape ⟨j % T.tapes, Nat.mod_lt j pos⟩ (j / T.tapes)
  rw [Nat.div_add_mod, TuringMachine.tape_eq_none fun u _ => ?_] at cell
  · exact cell
  have := within u ⟨j % T.tapes, Nat.mod_lt j pos⟩
  have := within t ⟨j % T.tapes, Nat.mod_lt j pos⟩
  generalize j / T.tapes = p at far
  unfold distance
  omega

theorem Shows.size_le {t s : ℕ} {y : List Bool} (h : Shows σ (T.run z t)) (run : OutputsInSpace T z y s) :
    size σ ≤ (2 * T.states + 16 * T.tapes + 6) * (s + y.length + Nat.size z.length + 1) := by
  obtain ⟨⟨time, out⟩, within⟩ := run
  have state : size σ.1 ≤ T.states :=
    (natSize_le_self σ.1).trans (h.state ▸ Nat.le_of_lt_succ (num_lt (T.run z t).state))
  have inputHead : size σ.2.1 ≤ Nat.size z.length + 1 :=
    (Nat.size_le_size (h.inputHead.trans_le (T.inputHead_le z t))).trans (natSize_add_le ..)
  have tapes := h.size_tapes_le within
  have output : size σ.2.2.2 ≤ y.length + 1 := (size_string_le _).trans <| Nat.succ_le_succ <| by
    rw [h.output, ← (out.mono (le_max_left time t)).2]
    exact (T.output_prefix z (le_max_right ..)).length_le
  have : size σ ≤ _ := size_pair_le σ.1 σ.2
  have : size σ.2 ≤ _ := size_pair_le σ.2.1 σ.2.2
  have : size σ.2.2 ≤ _ := size_pair_le σ.2.2.1 σ.2.2.2
  ring_nf at tapes ⊢
  omega

end RamSpace.Universal
