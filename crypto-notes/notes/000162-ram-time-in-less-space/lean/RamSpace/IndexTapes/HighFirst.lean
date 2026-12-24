import RamSpace.IndexTapes.Residues

/-!
# Remark 7.3: addresses with the most significant bit first

A change under the index head can now shift or cut off all later digits. So each cell of the index tape stores a *summary* of
the tape on its far side from the head. For the part to the left of a cell this is the value of its leading bits and whether
another symbol has occurred. The part to the right acts on that value as a map `a ↦ m * a + r`.
-/

noncomputable section

namespace RamSpace.RandomAccessTM.HighFirst

open Complexity Context

/-! ## Summaries -/

section Summaries

variable {k q : ℕ} {index index' : ℕ → Letter k} {i j : ℕ}

/-- The value of the leading bits among the first `i` cells, and whether these cells hold only bits. -/
def before (index : ℕ → Letter k) : (i : ℕ) → ℕ × Bool
  | 0 => (0, true)
  | i + 1 =>
    match index i, before index i with
    | some (.inl b), (a, true) => (2 * a + b.toNat, true)
    | _, (a, _) => (a, false)

/-- The bits from the cell `i` up to the first other symbol turn the value `a` into `m * a + r`. -/
inductive After (index : ℕ → Letter k) : ℕ → ZMod q → ZMod q → Prop
  | stop {i : ℕ} : (∀ b, index i ≠ some (.inl b)) → After index i 1 0
  | bit {i : ℕ} {b : Bool} {m r : ZMod q} : index i = some (.inl b) → After index (i + 1) m r → After index i (2 * m) (b.toNat * m + r)

theorem before_congr (h : ∀ j < i, index' j = index j) : before index' i = before index i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [before, before, ih fun j lt => h j (by omega), h i i.lt_succ_self]

theorem After.congr {m r : ZMod q} (after : After index i m r) (h : ∀ j ≥ i, index' j = index j) : After index' i m r := by
  induction after with
  | stop other => exact .stop (h _ le_rfl ▸ other)
  | bit eq _ ih => exact .bit (h _ le_rfl ▸ eq) (ih fun j le => h j (by omega))

theorem leadingBits_of_ne {v : Letter k} (other : ∀ b, v ≠ some (.inl b)) (l : List (Letter k)) (a : ℕ) :
    leadingBits (v :: l) a = a := by
  rcases v with _ | b | _
  exacts [rfl, absurd rfl (other b), rfl]

theorem After.cast {m r : ZMod q} (after : After index i m r) {n : ℕ} (blank : index (i + n) = none) (a : ℕ) :
    (leadingBits ((List.range' i n).map index) a : ZMod q) = m * a + r := by
  induction after generalizing n a with
  | stop other => cases n <;> simp [List.range'_succ, leadingBits, leadingBits_of_ne other]
  | bit eq _ ih =>
    cases n with
    | zero => exact nomatch eq.symm.trans blank
    | succ n =>
      rw [List.range'_succ, List.map_cons, eq, leadingBits, ih (Nat.add_right_comm .. ▸ blank)]
      push_cast
      ring

theorem highAddress_add (index : ℕ → Letter k) (i n : ℕ) : highAddress index (i + n) =
    if (before index i).2 then leadingBits ((List.range' i n).map index) (before index i).1 else (before index i).1 := by
  induction i generalizing n with
  | zero => simp [highAddress, before, List.range_eq_range']
  | succ i ih =>
    rw [Nat.add_right_comm, add_assoc, ih, List.range'_succ, List.map_cons, before]
    rcases before index i with ⟨a, _ | _⟩ <;> rcases index i with _ | b | _ <;> rfl

theorem leadingBits_lt (l : List (Letter k)) (a : ℕ) : leadingBits l a < (a + 1) * 2 ^ l.length := by
  fun_induction leadingBits l a with
  | case1 b l a ih =>
    have := b.toNat_lt
    rw [List.length_cons, pow_succ', ← mul_assoc]
    exact ih.trans_le (Nat.mul_le_mul_right _ (by omega))
  | case2 l a => exact (Nat.lt_succ_self a).trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- The four numbers of a summary. All of them are 0 for a blank tape. -/
inductive Part
  /-- The value of the leading bits on the left, modulo `q`. -/
  | value
  /-- 0 if there are only bits on the left. -/
  | ended
  /-- The factor `m`, less 1. -/
  | factor
  /-- The summand `r`. -/
  | rest
  deriving DecidableEq

variable (q) in
/-- `s` summarizes the cells to the left of `i`. -/
def Left (index : ℕ → Letter k) (i : ℕ) (s : Part → ℕ) : Prop :=
  (s .value : ZMod q) = (before index i).1 ∧ (s .ended = 0 ↔ (before index i).2)

variable (q) in
/-- `s` summarizes the cells to the right of `i`. -/
def Right (index : ℕ → Letter k) (i : ℕ) (s : Part → ℕ) : Prop := After index (i + 1) (s .factor + 1 : ZMod q) (s .rest)

variable (q) in
/-- The address modulo `q`, from the summaries and the scanned symbol. -/
def residue (s : Part → ℕ) : Letter k → ZMod q
  | some (.inl b) => if s .ended = 0 then (s .factor + 1) * (2 * s .value + b.toNat) + s .rest else s .value
  | _ => s .value

variable (q) in
/-- The summary after a move to the right from a cell with the given symbol. -/
def growLeft (s : Part → ℕ) : Letter k → Part → ℕ
  | some (.inl b), .value => if s .ended = 0 then (2 * s .value + b.toNat : ZMod q).val else s .value
  | some (.inl _), p => s p
  | _, .ended => 1
  | _, p => s p

variable (q) in
/-- The summary after a move to the left from a cell with the given symbol. -/
def growRight (s : Part → ℕ) : Letter k → Part → ℕ
  | some (.inl _), .factor => (2 * s .factor + 1 : ZMod q).val
  | some (.inl b), .rest => (b.toNat * (s .factor + 1) + s .rest : ZMod q).val
  | _, .factor | _, .rest => 0
  | _, p => s p

variable {s : Part → ℕ}

theorem cast_highAddress (left : Left q index i s) (right : Right q index i s) {t : ℕ} (le : i ≤ t) (blank : index t = none) :
    (highAddress index t : ZMod q) = residue q s (index i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [highAddress_add]
  obtain ⟨value, ended⟩ := left
  cases n with
  | zero => simp [show index i = none from blank, residue, leadingBits, value]
  | succ n =>
    rw [List.range'_succ, List.map_cons]
    rcases index i with _ | b | _ <;> simp only [residue, leadingBits, ite_self, value, ended, apply_ite (Nat.cast (R := ZMod q))]
    rw [After.cast right (Nat.add_right_comm .. ▸ blank)]
    push_cast
    rfl

theorem Left.congr (h : Left q index i s) (same : ∀ j < i, index' j = index j) : Left q index' i s := by
  rwa [Left, before_congr same]

theorem Right.congr (h : Right q index i s) (same : ∀ j > i, index' j = index j) : Right q index' i s := After.congr h same

theorem Right.blank (h : index (i + 1) = none) : Right q index i fun _ => 0 := by
  simpa [Right] using After.stop (q := q) fun b => h ▸ nofun

variable [NeZero q]

theorem Left.grow (h : Left q index i s) : Left q index (i + 1) (growLeft q s (index i)) := by
  obtain ⟨value, ended⟩ := h
  rw [Left, before]
  revert value ended
  rcases before index i with ⟨a, _ | _⟩ <;> rcases index i with _ | b | _ <;> simp +contextual [growLeft]

theorem Right.grow (h : Right q index (i + 1) s) : Right q index i (growRight q s (index (i + 1))) := by
  rw [Right]
  rcases eq : index (i + 1) with _ | b | _ <;> simp only [growRight, ZMod.natCast_zmod_val, Nat.cast_zero, zero_add]
  · exact .stop fun b => eq ▸ nofun
  · exact (show 2 * ((s .factor : ZMod q) + 1) = 2 * s .factor + 1 + 1 by ring) ▸ After.bit eq h
  · exact .stop fun b => eq ▸ nofun

end Summaries

/-! ## The run with residues -/

/-- The numbers that are kept for each tape. -/
inductive Role
  /-- The position of the head, modulo `q`. -/
  | head
  /-- The position of the index head. -/
  | offset
  /-- The time. No cell from this one on has been used. -/
  | clock
  /-- 1 or 2 if the index head has just moved to the right or to the left, and otherwise 0. -/
  | moved
  /-- Where the cell under the index head is stored. -/
  | cell
  /-- The same place, on a tape that stores one part of the summaries. -/
  | stored (p : Part)
  /-- The summary that the last step has computed. -/
  | held (p : Part)
  deriving DecidableEq, Inhabited

instance : Fintype Role :=
  ⟨{.head, .offset, .clock, .moved, .cell, .stored .value, .stored .ended, .stored .factor, .stored .rest, .held .value,
    .held .ended, .held .factor, .held .rest}, by rintro (_ | _ | _ | _ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp⟩

variable (T : RandomAccessTM) (x : List Bool) (q : ℕ)

def act (s : Fin T.states) (cells : Fin T.tapes × Role → Letter T.symbols) : Action T.states T.tapes T.symbols :=
  T.action s (fun k => cells (k, .head)) fun k => cells (k, .cell)

def control : FreeHeads.Control (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols) where
  start := .inl T.start
  next
    | .inl s, cells => (act T s cells).next
    | .inr answer, _ => .inr answer
  write
    | .inl s, cells, (k, .head) => (act T s cells).write k
    | .inl s, cells, (k, .cell) => (act T s cells).indexWrite k
    | _, _, _ => none

/-- The summaries on both sides of the index head. After a move, the one in the direction of the move is found in the cell. -/
def summary (old number : Role → ℕ) : Part → ℕ
  | .value => if old .moved = 2 then number (.stored .value) else old (.held .value)
  | .ended => if old .moved = 2 then number (.stored .ended) else old (.held .ended)
  | .factor => if old .moved = 1 then number (.stored .factor) else old (.held .factor)
  | .rest => if old .moved = 1 then number (.stored .rest) else old (.held .rest)

/-- The new numbers of a tape, when `s` is the summary and the symbol `v` under the index head is replaced by `v'`. -/
def shift {k : ℕ} (move indexMove : Option Move) (v v' : Letter k) (old : Role → ℕ) (s : Part → ℕ) : Role → ℕ
  | .head => (move.elim (residue q s v) fun m => old .head + m.offset).val
  | .offset => indexMove.elim 0 fun m => (old .offset + m.offset).toNat
  | .clock => old .clock + 1
  | .moved => match indexMove with
    | some .right => 1
    | some .left => if old .offset = 0 then 0 else 2
    | _ => 0
  | .cell | .stored _ => indexMove.elim (old .clock + 1) fun m => old .cell - old .offset + (old .offset + m.offset).toNat
  | .held p => match indexMove with
    | some .right => growLeft q s v' p
    | some .left => if old .offset = 0 then s p else growRight q s v' p
    | some .stay => s p
    | none => 0

def motion : FreeHeads.Numbers.Motion (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols) where
  init j α := if j = (T.input, .head) then x[α]?.map .inl else none
  move
    | .inl s, cells, old, number, (k, role) =>
      let a := act T s cells
      shift q (a.move k) (a.indexMove k) (cells (k, .cell)) (a.indexWrite k) (fun r => old (k, r))
        (summary (fun r => old (k, r)) fun r => number (k, r)) role
    | .inr _, _, _, _, _ => 0
  store _ _ old number
    | (k, .stored p) => summary (fun r => old (k, r)) (fun r => number (k, r)) p
    | _ => 0

def runMod (t : ℕ) := FreeHeads.Numbers.run (control T) (motion T x q) t

variable {T x q}

theorem runMod_le [NeZero q] (t : ℕ) : (∀ j, (runMod T x q t).head j ≤ q + t) ∧ ∀ j α, (runMod T x q t).number j α ≤ q + t := by
  induction t with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | succ t ih =>
    have := NeZero.pos q
    have small (z : ZMod q) : z.val ≤ q + (t + 1) := z.val_lt.le.trans (Nat.le_add_right ..)
    have now (old number : Role → ℕ) (le : ∀ r, old r ≤ q + t) (le' : ∀ r, number r ≤ q + t) (p) :
        summary old number p ≤ q + (t + 1) := by
      cases p <;> simp only [summary] <;> split <;> exact Nat.le_succ_of_le (by apply_assumption)
    have left (s : Part → ℕ) (le : ∀ p, s p ≤ q + (t + 1)) (v : Letter T.symbols) (p) : growLeft q s v p ≤ q + (t + 1) := by
      unfold growLeft
      split <;> (try split) <;> first | exact small _ | exact le _ | omega
    have right (s : Part → ℕ) (le : ∀ p, s p ≤ q + (t + 1)) (v : Letter T.symbols) (p) : growRight q s v p ≤ q + (t + 1) := by
      unfold growRight
      split <;> first | exact small _ | exact le _ | omega
    have bound (move indexMove) (v v' : Letter T.symbols) (old : Role → ℕ) (s) (le : ∀ r, old r ≤ q + t)
        (le' : ∀ p, s p ≤ q + (t + 1)) (r) : shift q move indexMove v v' old s r ≤ q + (t + 1) := by
      have := le .offset; have := le .cell; have := le .clock
      cases r <;> rcases indexMove with _ | _ | _ | _ <;> simp only [shift, Option.elim, small, Move.offset, left, le'] <;>
        (try split) <;> first | omega | exact le' _ | exact right _ le' .. | exact left _ le' ..
    refine ⟨fun j => ?_, fun j α => ?_⟩
    · show (motion T x q).move (runMod T x q t).state _ _ _ j ≤ _
      cases (runMod T x q t).state
      exacts [bound _ _ _ _ _ _ (fun _ => ih.1 _) (now _ _ (fun _ => ih.1 _) fun _ => ih.2 ..) _, Nat.zero_le _]
    · show (if _ then (motion T x q).store _ _ _ _ j else _) ≤ _
      split
      · obtain ⟨k, r⟩ := j
        cases r <;> first | exact Nat.zero_le _ | exact now _ (fun r => (runMod T x q t).read (k, r)) (fun r => ih.1 (k, r)) (fun r => ih.2 ..) _
      · exact Nat.le_succ_of_le (ih.2 ..)

/-! ## When it is faithful -/

section

variable {k i : ℕ} {index : ℕ → Letter k} {old number : Role → ℕ}

theorem left_summary (h : if old .moved = 2 then Left q index i fun p => number (.stored p) else Left q index i fun p => old (.held p)) :
    Left q index i (summary old number) := by
  split at h <;> simpa only [Left, summary, *, ite_true, ite_false] using h

theorem right_summary
    (h : if old .moved = 1 then Right q index i fun p => number (.stored p) else Right q index i fun p => old (.held p)) :
    Right q index i (summary old number) := by
  split at h <;> simpa only [Right, summary, *, ite_true, ite_false] using h

end

variable (q) in
/-- At the time `t`, the tape `k` of `c` is represented in `d`, as far as the positions in `S` are concerned. -/
structure Tracks (S : Finset ℤ) (t : ℕ) (c : T.Config)
    (d : FreeHeads.Numbers.Config (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols)) (k : Fin T.tapes)
    (base : ℕ) : Prop where
  head : d.head (k, .head) = (c.head k : ZMod q).val
  tape : ∀ z ∈ S, d.tape (k, .head) (z : ZMod q).val = c.tape k z
  offset : d.head (k, .offset) = c.indexHead k
  clock : d.head (k, .clock) = t
  cell : d.head (k, .cell) = base + c.indexHead k
  stored : ∀ p, d.head (k, .stored p) = base + c.indexHead k
  early : base + c.indexHead k ≤ t
  index : ∀ i, d.tape (k, .cell) (base + i) = c.index k i
  left : Left q (c.index k) (c.indexHead k) (summary (fun r => d.head (k, r)) fun r => d.read (k, r))
  right : Right q (c.index k) (c.indexHead k) (summary (fun r => d.head (k, r)) fun r => d.read (k, r))
  lefts : ∀ i < c.indexHead k, Left q (c.index k) i fun p => d.number (k, .stored p) (base + i)
  rights : ∀ i > c.indexHead k, Right q (c.index k) i fun p => d.number (k, .stored p) (base + i)
  fresh : ∀ α ≥ t, d.tape (k, .cell) α = none ∧ ∀ p, d.number (k, .stored p) α = 0

section Faithful

variable [NeZero q] {S : Finset ℤ} {t : ℕ} (separates : Set.InjOn (Int.cast : ℤ → ZMod q) S)
include separates

theorem tracks_zero (input : ∀ i < x.length, (i : ℤ) ∈ S) (k) : Tracks q S 0 (T.run x 0) (runMod T x q 0) k 0 := by
  refine ⟨by simp [runMod, FreeHeads.Numbers.run, run], fun z mem => ?_, rfl, rfl, rfl, fun _ => rfl, le_rfl, ?_,
    ⟨by simp [runMod, FreeHeads.Numbers.run, run, summary, before], by simp [runMod, FreeHeads.Numbers.run, run, summary, before]⟩,
    Right.blank rfl, nofun, fun _ _ => Right.blank rfl, ?_⟩
  · simpa [runMod, RandomAccessTM.runMod, FreeHeads.Numbers.run, FreeHeads.run, motion, RandomAccessTM.motion]
      using (RandomAccessTM.tracks_zero separates input k).tape z mem
  all_goals simp [runMod, FreeHeads.Numbers.run, motion, run]

theorem tracks_succ (high : T.highFirst = true) {s : Fin T.states} (running : (T.run x t).state = .inl s)
    (same : (runMod T x q t).state = .inl s) (mem : ∀ k, (T.run x t).head k ∈ S)
    (h : ∀ k, ∃ base, Tracks q S t (T.run x t) (runMod T x q t) k base) :
    (runMod T x q (t + 1)).state = (T.run x (t + 1)).state ∧
      ∀ k, ∃ base, Tracks q S (t + 1) (T.run x (t + 1)) (runMod T x q (t + 1)) k base := by
  rw [show runMod T x q (t + 1) = FreeHeads.Numbers.step (control T) (motion T x q) (runMod T x q t) from rfl, run]
  generalize T.run x t = c, runMod T x q t = d at *
  have scanned (k) : d.scanned (k, .head) = c.tape k (c.head k) ∧ d.scanned (k, .cell) = c.index k (c.indexHead k) := by
    obtain ⟨base, h⟩ := h k
    simp only [FreeHeads.Config.scanned, h.head, h.tape _ (mem k), h.cell, h.index, and_self]
  have action : T.action s (fun k => c.tape k (c.head k)) (fun k => c.index k (c.indexHead k)) = act T s d.scanned := by
    simp only [act, scanned]
  simp only [running, FreeHeads.Numbers.step, same, action]
  refine ⟨rfl, fun k => ?_⟩
  obtain ⟨base, head, tape, offset, clock, cell, stored, early, index, left, right, lefts, rights, fresh⟩ := h k
  have jump := cast_highAddress left right (t := t) (by omega) ((index t).symm.trans (fresh _ (by omega)).1)
  simp only [control, motion, scanned]
  simp only [FreeHeads.Numbers.Config.read] at left right jump
  generalize ha : act T s d.scanned = a
  generalize hnow : summary (fun r => d.head (k, r)) (fun r => d.number (k, r) (d.head (k, r))) = now at left right jump
  -- The written cell changes no summary, and the summaries at that cell are stored in it.
  let index' := Function.update (c.index k) (c.indexHead k) (a.indexWrite k)
  let number (i p) := if base + i = base + c.indexHead k then now p else d.number (k, .stored p) (base + i)
  have lefts' (i) (le : i ≤ c.indexHead k) : Left q index' i (number i) := by
    refine Left.congr (index := c.index k) ?_ fun j lt => Function.update_of_ne (by omega) ..
    rcases le.lt_or_eq with lt | rfl
    · simpa only [number, ite_eq_right (show base + i ≠ base + c.indexHead k by omega)] using lefts i lt
    · simpa only [number, ite_true] using left
  have rights' (i) (le : c.indexHead k ≤ i) : Right q index' i (number i) := by
    refine Right.congr (index := c.index k) ?_ fun j lt => Function.update_of_ne (by omega) ..
    rcases le.lt_or_eq with lt | rfl
    · simpa only [number, ite_eq_right (show base + i ≠ base + c.indexHead k by omega)] using rights i lt
    · simpa only [number, ite_true] using right
  have left' := lefts' _ le_rfl
  have right' := rights' _ le_rfl
  rw [show number (c.indexHead k) = now from funext fun _ => ite_eq_left rfl] at left' right'
  have written : index' (c.indexHead k) = a.indexWrite k := Function.update_self ..
  have up : (c.indexHead k + 1 : ℤ).toNat = c.indexHead k + 1 := by omega
  have down : (c.indexHead k + -1 : ℤ).toNat = c.indexHead k - 1 := by omega
  have unused (i p) : (if t + 1 + i = base + c.indexHead k then now p else d.number (k, .stored p) (t + 1 + i)) = 0 :=
    (ite_eq_right (by omega)).trans ((fresh _ (by omega)).2 p)
  refine ⟨(a.indexMove k).elim (t + 1) fun _ => base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, left_summary ?_, right_summary ?_, ?_, ?_, ?_⟩ <;>
    simp only [shift, FreeHeads.Numbers.Config.read, head, offset, clock, cell, stored, ha, hnow]
  · cases a.move k <;> simp only [Option.elim, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast, target, high, ite_true, jump]
  · exact fun z hz => (if_congr ⟨fun e => separates hz (mem k) (ZMod.val_injective q e), fun e => by rw [e]⟩
      rfl (tape z hz)).trans (Function.update_apply ..).symm
  · cases a.indexMove k <;> rfl
  · cases a.indexMove k <;> simp only [Option.elim, Nat.add_sub_cancel]
  · cases a.indexMove k <;> simp only [Option.elim, Nat.add_sub_cancel, implies_true]
  · rcases a.indexMove k with _ | _ | _ | _ <;> simp only [Option.elim, Move.offset] <;> omega
  · rcases a.indexMove k with _ | m <;> simp only [Option.elim]
    · exact fun i => (ite_eq_right (by omega)).trans (fresh _ (by omega)).1
    · exact fun i => (if_congr (by omega) rfl (index i)).trans (Function.update_apply ..).symm
  · rcases a.indexMove k with _ | _ | _ | _ <;>
      simp only [Option.elim, Move.offset, Nat.add_sub_cancel, up, down, Int.add_zero, Int.toNat_natCast, Nat.reduceEqDiff, ite_false]
    · simp [Left, before]
    · by_cases first : c.indexHead k = 0
      · simp only [ite_eq_left first, Nat.reduceEqDiff, ite_false, show c.indexHead k - 1 = c.indexHead k by omega]
        exact left'
      · simp only [ite_eq_right first, ite_true]
        exact lefts' (c.indexHead k - 1) (by omega)
    · exact left'
    · exact (congrArg (fun v => Left q index' _ (growLeft q now v)) written).mp left'.grow
  · rcases a.indexMove k with _ | _ | _ | _ <;>
      simp only [Option.elim, Move.offset, Nat.add_sub_cancel, up, down, Int.add_zero, Int.toNat_natCast, Nat.reduceEqDiff, ite_false,
        ite_true]
    · exact .blank rfl
    · by_cases first : c.indexHead k = 0
      · simp only [ite_eq_left first, Nat.reduceEqDiff, ite_false, show c.indexHead k - 1 = c.indexHead k by omega]
        exact right'
      · simp only [ite_eq_right first, Nat.reduceEqDiff, ite_false]
        rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero first)] at right' written
        exact (congrArg (fun v => Right q index' _ (growRight q now v)) written).mp right'.grow
    · exact right'
    · exact rights' (c.indexHead k + 1) (by omega)
  · rcases a.indexMove k with _ | _ | _ | _ <;> simp only [Option.elim, Move.offset]
    exacts [nofun, fun i _ => lefts' i (by omega), fun i _ => lefts' i (by omega), fun i _ => lefts' i (by omega)]
  · rcases a.indexMove k with _ | _ | _ | _ <;> simp only [Option.elim, Move.offset]
    exacts [fun i _ => (congrArg (Right q _ i) (funext (unused i))).mpr (.blank rfl), fun i _ => rights' i (by omega),
      fun i _ => rights' i (by omega), fun i _ => rights' i (by omega)]
  · exact fun α late => ⟨(ite_eq_right (by omega)).trans (fresh _ (by omega)).1,
      fun p => (ite_eq_right (by omega)).trans ((fresh _ (by omega)).2 p)⟩

/-- If `q` separates the cells of the input and the cells that are visited, then the run with residues is faithful. -/
theorem state_runMod (high : T.highFirst = true) (input : ∀ i < x.length, (i : ℤ) ∈ S)
    (visited : ∀ i < t, ∀ k, (T.run x i).head k ∈ S) : (runMod T x q t).state = (T.run x t).state := by
  suffices _ ∧ ((T.run x t).state.isLeft → ∀ k, ∃ base, Tracks q S t (T.run x t) (runMod T x q t) k base) from And.left this
  induction t with
  | zero => exact ⟨rfl, fun _ k => ⟨0, tracks_zero separates input k⟩⟩
  | succ t ih =>
    obtain ⟨same, tracks⟩ := ih fun i lt => visited i (by omega)
    rcases state : (T.run x t).state with s | answer <;> rw [state] at same tracks
    · exact (tracks_succ separates high state same (visited t t.lt_succ_self) (tracks rfl)).imp_right fun h _ => h
    · have halted : (runMod T x q (t + 1)).state = .inr answer := congrArg ((control T).next · _) same
      simp [halted, run, state]

end Faithful

/-! ## Its steps take little space -/

variable {ι : Type} {Γ : Context ι} {q : ι → ℕ} [∀ i, NeZero (q i)]

theorem computes_summary {old number : ι → Role → ℕ} (h : ∀ r, Γ.Computes fun i => old i r)
    (h' : ∀ r, Γ.Computes fun i => number i r) (p : Part) : Γ.Computes fun i => summary (old i) (number i) p := by
  cases p <;> exact .ite ((h _).eq (.const _)) (h' _) (h _)

theorem computes_shift {k : ℕ} {old : ι → Role → ℕ} {s : ι → Part → ℕ} (hq : Γ.Computes q) (h : ∀ r, Γ.Computes fun i => old i r)
    (hs : ∀ p, Γ.Computes fun i => s i p) (move indexMove : Option Move) (v v' : Letter k) (r : Role) :
    Γ.Computes fun i => shift (q i) move indexMove v v' (old i) (s i) r := by
  have integer (z : ℤ) : Γ.Computes fun i => (z : ZMod (q i)) := by
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp only [Int.cast_neg, Int.cast_natCast] <;> space
  have two : Γ.Computes fun i => (2 : ZMod (q i)) := (hq.zmodCast (.const 2)).congr fun _ => Nat.cast_two.symm
  have moved (m : Move) : Γ.Computes fun i => (old i .offset + m.offset).toNat :=
    (((h .offset).add (.const (m.offset + 1).toNat)).sub (.const 1)).congr fun _ => by
      cases m <;> simp only [Move.offset] <;> omega
  have jump : Γ.Computes fun i => residue (q i) (s i) v := by
    rcases v with _ | b | _ <;> simp only [residue] <;> space
  have left (p) : Γ.Computes fun i => growLeft (q i) (s i) v' p := by
    rcases v' with _ | b | _ <;> cases p <;> simp only [growLeft] <;> space
  have right (p) : Γ.Computes fun i => growRight (q i) (s i) v' p := by
    rcases v' with _ | b | _ <;> cases p <;> simp only [growRight] <;> space
  cases r
  case head => cases move <;> simp only [shift, Option.elim] <;> space
  all_goals rcases indexMove with _ | _ | _ | _ <;> simp only [shift, Option.elim] <;> space

theorem computed_motion (T : RandomAccessTM) {x : ι → List Bool} (hx : Γ.Reads x) (hq : Γ.Computes q) :
    FreeHeads.Numbers.Motion.Computed Γ fun i => motion T (x i) (q i) where
  init j v := FreeHeads.computes_cases (fun o => (hx.weaken.getElem? .var).eq (.const o)) _ fun o : Option Bool =>
    Decides.const ((if j = (T.input, .head) then o.map .inl else none) = v)
  next _ _ e h h' s _ j := by
    obtain ⟨k, r⟩ := j
    have now := computes_summary (fun r => h (k, r)) fun r => h' (k, r)
    refine ⟨?_, ?_⟩
    · cases s
      exacts [computes_shift (hq.pull e) (fun r => h (k, r)) now .., .const 0]
    · cases r <;> first | exact .const 0 | exact now _

end RamSpace.RandomAccessTM.HighFirst

/-! ## Both orders of the bits -/

namespace RamSpace.RandomAccessTM

open Context

/-- The state after `t` steps of the run with residues. -/
def stateMod (T : RandomAccessTM) (x : List Bool) (q t : ℕ) : Fin T.states ⊕ Bool :=
  if T.highFirst then (HighFirst.runMod T x q t).state else (T.runMod x q t).state

theorem stateMod_eq {T : RandomAccessTM} {x : List Bool} {q t : ℕ} [NeZero q] {S : Finset ℤ}
    (separates : Set.InjOn (Int.cast : ℤ → ZMod q) S) (input : ∀ i < x.length, (i : ℤ) ∈ S)
    (visited : ∀ i < t, ∀ k, (T.run x i).head k ∈ S) : T.stateMod x q t = (T.run x t).state := by
  unfold stateMod
  split
  next high => exact HighFirst.state_runMod separates high input visited
  next low => exact state_runMod separates (Bool.eq_false_iff.2 low) input visited

theorem target_lt (T : RandomAccessTM) (index : ℕ → Letter T.symbols) (n : ℕ) : T.target index n < 2 ^ n := by
  unfold target
  split
  exacts [by simpa [highAddress] using HighFirst.leadingBits_lt ((List.range n).map index) 0, Nat.ofBits_lt_two_pow _]

theorem decides_stateMod (T : RandomAccessTM) {ι : Type} {Γ : Context ι} {x : ι → List Bool} {q b t : ι → ℕ} [∀ i, NeZero (q i)]
    (hx : Γ.Reads x) (hq : Γ.Computes q) (hb : Γ.Computes b) (ht : Γ.Computes t) (pos : ∀ i, 1 ≤ t i)
    (short : ∀ i, q i + t i < 2 ^ b i) (room : ∀ c c', Γ.Fits fun i => spaceBound (t i) (c + c' * b i)) (s : Fin T.states ⊕ Bool) :
    Γ.Decides fun i => T.stateMod (x i) (q i) (t i) = s := by
  have fits (i) {j m} (le : j ≤ t i) (h : m ≤ q i + j) : m < 2 ^ b i := (h.trans (Nat.add_le_add_left le _)).trans_lt (short i)
  cases order : T.highFirst <;> simp only [stateMod, order, ite_true, Bool.false_eq_true, ite_false]
  · exact FreeHeads.decides_state T.control (T.computed_motion hx hq) hb ht pos
      (fun i _ le j => fits i le (head_runMod_le _ j)) room s
  · exact FreeHeads.Numbers.decides_state (HighFirst.control T) (HighFirst.computed_motion T hx hq) hb ht pos
      (fun i _ le => ⟨fun j => fits i le ((HighFirst.runMod_le _).1 j), fun j α => fits i le ((HighFirst.runMod_le _).2 j α)⟩) room s

end RamSpace.RandomAccessTM
