import Shared.Complexity.Machines.ObliviousCircuits
import Shared.Complexity.Machines.Simulation

/-!
# A Turing machine has circuits of nearly linear size

For every `δ > 0`, a run of `t` steps has a circuit with `O(t ^ (1 + δ))` gates that is written in polynomial time. This is
the theorem of Pippenger and Fischer with a constant number of levels; with `log t` levels they obtain `O(t log t)`.

The input and the output are treated as two more tapes. Each cell also records whether its position is negative, which
lets the input head tell the two ends of its tape apart.
-/

noncomputable section
namespace Complexity.Oblivious
open TuringMachine

/-- A list that is written on a tape from cell 0 on. -/
def listCell {β : Type} (x : List β) (i : ℤ) : Option β := if i < 0 then none else x[i.toNat]?

theorem listCell_natCast {β : Type} (x : List β) (n : ℕ) : listCell x n = x[n]? := by
  rw [listCell, ite_eq_right (by omega), Int.toNat_natCast]

theorem listCell_map {β γ : Type} (x : List β) (f : β → γ) (i : ℤ) : listCell (x.map f) i = (listCell x i).map f := by
  unfold listCell
  split_ifs <;> simp

theorem listCell_append (y : List Bool) (v : Option Bool) (i : ℤ) :
    listCell (y ++ v.toList) i = if i = y.length then v else listCell y i := by
  by_cases negative : i < 0
  · simp only [listCell, ite_eq_left negative, ite_eq_right (show i ≠ y.length by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  rw [listCell_natCast, listCell_natCast]
  rcases lt_trichotomy n y.length with lt | rfl | gt
  · rw [ite_eq_right (by omega), List.getElem?_append_left lt]
  · cases v <;> simp
  · have : v.toList.length ≤ 1 := by cases v <;> simp
    rw [ite_eq_right (by omega), List.getElem?_eq_none (l := y) gt.le, List.getElem?_eq_none (by rw [List.length_append]; omega)]

/-- The input head does not move past either end. -/
def inputMove (γ : Option Bool × Bool) (d : ℤ) : ℤ := if γ.2 = true then max 0 d else if γ.1 = none then min 0 d else d

theorem add_inputMove {x : List Bool} {p : ℕ} {d : ℤ} (h : p ≤ x.length + 1) (hd : d.natAbs ≤ 1) :
    (p - 1 : ℤ) + inputMove (listCell x (p - 1), decide ((p - 1 : ℤ) < 0)) d =
      (min (p + d).toNat (x.length + 1) : ℕ) - 1 := by
  by_cases negative : (p - 1 : ℤ) < 0
  · simp only [inputMove, decide_eq_true_eq, ite_eq_left negative]
    omega
  · simp only [inputMove, listCell, decide_eq_true_eq, ite_eq_right negative, List.getElem?_eq_none_iff]
    split_ifs <;> omega

variable (M : TuringMachine)

/-- The input tape is `none`, and the output tape is `some none`. -/
abbrev TapeName : Type := Option (Option (Fin M.tapes))

def actionOn (q : Option (Fin M.states)) (γ : TapeName M → Option Bool × Bool) : Action M.states M.tapes :=
  M.totalAction (q, (γ none).1, fun k => (γ (some (some k))).1)

def ruleOf : Rule (Option (Fin M.states)) (TapeName M) (Option Bool × Bool) where
  next q γ := (actionOn M q γ).next
  write q γ κ := (κ.elim (γ none).1 fun κ => κ.elim (actionOn M q γ).print (actionOn M q γ).write, (γ κ).2)
  move q γ κ := κ.elim (inputMove (γ none) (actionOn M q γ).inputMove.offset) fun κ =>
    κ.elim ((actionOn M q γ).print.toList.length : ℤ) fun k => ((actionOn M q γ).move k).offset
  slow q γ := by
    rintro (_ | _ | k)
    · have := (actionOn M q γ).inputMove.natAbs_offset_le
      simp only [Option.elim_none, inputMove]
      split_ifs <;> omega
    · cases (actionOn M q γ).print <;> simp
    · exact Move.natAbs_offset_le _

variable {M}

def tapesOf (x : List Bool) (c : M.Config) : Tapes (Option (Fin M.states)) (TapeName M) (Option Bool × Bool) where
  state := c.state
  head κ := κ.elim (c.inputHead - 1 : ℤ) fun κ => κ.elim (c.output.length : ℤ) c.head
  cell κ i := (κ.elim (listCell x i) fun κ => κ.elim (listCell c.output i) (c.tape · i), decide (i < 0))

theorem step_tapesOf {x : List Bool} {c : M.Config} (h : c.inputHead ≤ x.length + 1) :
    (ruleOf M).step (tapesOf x c) = tapesOf x (M.step x c) := by
  have input : listCell x (c.inputHead - 1) = inputCell x c.inputHead := by
    cases c.inputHead with
    | zero => rfl
    | succ n => rw [show ((n + 1 : ℕ) - 1 : ℤ) = n by omega, listCell_natCast]; rfl
  have action : actionOn M c.state (tapesOf x c).scanned = M.totalAction (c.view x) :=
    congrArg (fun s => M.totalAction (c.state, s, fun k => c.tape k (c.head k))) input
  have overwrite {old new v : Option Bool} {i p : ℤ} (eq : new = if i = p then v else old) :
      (if i = p then (v, decide (p < 0)) else (old, decide (i < 0))) = (new, decide (i < 0)) := by
    by_cases here : i = p <;> simp [eq, here]
  rw [step_eq h, ← action]
  refine Tapes.ext rfl (funext ?_) (funext fun κ => funext fun i => ?_)
  · rintro (_ | _ | k)
    · exact add_inputMove h (Move.natAbs_offset_le _)
    · exact (congrArg (Nat.cast : ℕ → ℤ) List.length_append).symm
    · rfl
  · refine overwrite ?_
    rcases κ with _ | _ | k
    · by_cases here : i = (tapesOf x c).head none
      · rw [ite_eq_left here, here]
        rfl
      · rw [ite_eq_right here]
        rfl
    · exact listCell_append ..
    · rfl

theorem iterate_tapesOf (x : List Bool) (t : ℕ) : (ruleOf M).step^[t] (tapesOf x (M.run x 0)) = tapesOf x (M.run x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, step_tapesOf (M.inputHead_le x t), run_succ]

variable {α : Type} {e : α → Tree} {X κ : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (κ a)]
  [∀ a, Finite (κ a)] {W : ∀ a, List (Idx (X a) ⊕ F2)}

/-- Each bit of the first configuration depends on at most one bit of the input. -/
theorem uCircO_start {k : α → TapeName M} {t : α → Track (Option (Fin M.states)) (Option Bool × Bool)} {i : α → ℤ}
    (hW : PTime e W) (hk : PTime e k) (ht : PTime e t) (hi : PTime e i) :
    UCircO e (fun a (x : X a) =>
      trackBit ((tapesOf ((W a).map fun w => decide (wire w x = 1)) (M.run [] 0)).content (k a) (i a)) (t a)) fun _ => 1 := by
  have source : PTime e fun a => listCell (W a) (i a) := by unfold listCell; ptime
  refine (UProj.op (op := fun a v _ => trackBit (if i a = 0 then some (some M.start) else none,
      if k a = none then (listCell (W a) (i a)).map fun _ => decide (v = 1) else none, decide (i a < 0)) (t a))
    (by unfold trackBit; ptime) (.wire (w := fun a => (listCell (W a) (i a)).getD (.inr 0)) (by ptime))
    (.wire (w := fun _ => .inr 0) (by ptime))).bigO.congr fun a x => congrArg (trackBit · (t a)) ?_
  rcases k a with _ | _ | k
  · simp only [Tapes.content, tapesOf, listCell_map]
    cases listCell (W a) (i a) <;> simp [run]
  · simp [Tapes.content, tapesOf, run, listCell]
  · simp [Tapes.content, tapesOf, run]

/-- **`b ^ k` steps take `O(b ^ (k + 2))` gates.** The input of the machine is a list `W` of constants and bits of `x`, and
its output is the list of the bits of `f x`. -/
theorem _root_.Complexity.TuringMachine.uCircO (M : TuringMachine) (k : ℕ) {b : α → ℕ} {f : ∀ a, X a → κ a → F2}
    (hW : PTime e W) (hκ : Listed e κ) (hb : PTime e b) (pos : ∀ a, 0 < b a)
    (outputs : ∀ a x, M.Outputs ((W a).map fun w => decide (wire w x = 1))
      ((allOf (κ a)).map fun j => decide (f a x j = 1)) (b a ^ k)) : UCircO e f fun a => b a ^ (k + 2) := by
  have : ∀ a, DecidableEq (κ a) := fun _ => Classical.decEq _
  obtain ⟨F, circuits, simulates⟩ := (ruleOf M).hasCircuits hb pos k
  have hT := hb.powConst k
  have hn : PTime e fun a => 3 * b a ^ k := (PTime.const 3).mulNat hT
  have start : UCircO e (fun a (x : X a) => (tapesOf ((W a).map fun w => decide (wire w x = 1)) (M.run [] 0)).window
      (3 * b a ^ k) fun _ => -(b a ^ k : ℕ)) fun a => b a ^ (k + 2) :=
    (uCircO_window hn (fun _ => 1) (uCircO_start hW.weaken PTime.var.fst PTime.var.snd.fst
      (hT.weaken.natCastInt.negInt.addInt PTime.var.snd.snd.finVal.natCastInt))).of_le_mul 6 fun a => by
        have := Nat.pow_le_pow_right (pos a) (k.le_add_right 2)
        omega
  refine ((circuits.comp start).outputs (fun a y (j : κ a) =>
    entry (y (some none) (some (none, some true, false))) (b a ^ k + (allOf (κ a)).idxOf j : ℕ))
    (by ptime [uProj_entry])).congr fun a x => funext fun j => ?_
  have short := (outputs a x).length_le
  have lt : (allOf (κ a)).idxOf j < (allOf (κ a)).length := List.idxOf_lt_length_of_mem (mem_allOf j)
  rw [List.length_map] at short
  rw [simulates a _ _ (by rintro (_ | _ | _) <;> (have := Nat.pow_pos (n := k) (pos a); simp only [tapesOf, run,
      Option.elim_none, Option.elim_some, List.length_nil]; omega)),
    show M.run [] 0 = M.run ((W a).map fun w => decide (wire w x = 1)) 0 from rfl, iterate_tapesOf, entry_window,
    ite_eq_left (by beta_reduce; omega), Nat.cast_add, neg_add_cancel_left]
  simp only [Tapes.content, tapesOf, Option.elim_some, Option.elim_none, (outputs a x).2, listCell_natCast,
    List.getElem?_map, List.getElem?_idxOf (mem_allOf j), List.length_map, Nat.cast_inj, ite_eq_right lt.ne]
  rcases F2.eq_zero_or_one (f a x j) with h | h <;> simp [trackBit, h]

end Complexity.Oblivious
