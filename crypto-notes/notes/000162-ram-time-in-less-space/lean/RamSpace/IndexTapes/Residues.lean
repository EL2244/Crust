import RamSpace.IndexTapes.FreeHeads
import RamSpace.IndexTapes.Statement

/-!
# A random-access Turing machine, with its addresses reduced modulo `q`

An address may have as many bits as the machine has taken steps. Its residue is short, and is kept up to date as the index
tape changes. The run with residues is faithful as long as the positions in play are distinct modulo `q`.
-/

noncomputable section

namespace RamSpace.RandomAccessTM

open Complexity Context Finset

/-- The five numbers that are kept for each tape. Each is the position of a free head, but only two read and write. -/
inductive Role
  /-- The position of the head, modulo `q`. -/
  | head
  /-- The address on the index tape, modulo `q`. -/
  | address
  /-- The position of the index head. -/
  | offset
  /-- Where the cell under the index head is stored. An erased index tape is moved to fresh memory. -/
  | cell
  /-- The time. No cell from this one on has been used. -/
  | clock
  deriving DecidableEq, Inhabited

instance : Fintype Role := ⟨{.head, .address, .offset, .cell, .clock}, fun r => by cases r <;> simp⟩

variable (T : RandomAccessTM) (x : List Bool) (q : ℕ)

instance : Nonempty (Fin T.tapes) := ⟨T.input⟩

def act (s : Fin T.states) (cells : Fin T.tapes × Role → Letter T.symbols) : Action T.states T.tapes T.symbols :=
  T.action s (fun k => cells (k, .head)) fun k => cells (k, .cell)

def control : FreeHeads.Control (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols) where
  start := .inl T.start
  next
    | .inl s, cells => (T.act s cells).next
    | .inr answer, _ => .inr answer
  write
    | .inl s, cells, (k, .head) => (T.act s cells).write k
    | .inl s, cells, (k, .cell) => (T.act s cells).indexWrite k
    | _, _, _ => none

def digit {k : ℕ} (v : Letter k) : ℤ := if v = some (.inl true) then 1 else 0

/-- The new values of the five numbers of a tape, when the digit under the index head grows by `change`. -/
def shift (move indexMove : Option Move) (change : ℤ) (old : Role → ℕ) : Role → ℕ
  | .head => move.elim (old .address) fun m => (old .head + m.offset : ZMod q).val
  | .address => indexMove.elim 0 fun _ => (old .address + change * 2 ^ old .offset : ZMod q).val
  | .offset => indexMove.elim 0 fun m => (old .offset + m.offset).toNat
  | .cell => indexMove.elim (old .clock + 1) fun m => old .cell - old .offset + (old .offset + m.offset).toNat
  | .clock => old .clock + 1

def motion : FreeHeads.Motion (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols) where
  init j α := if j = (T.input, .head) then x[α]?.map .inl else none
  move
    | .inl s, cells, old, (k, role) =>
      let a := T.act s cells
      shift q (a.move k) (a.indexMove k) (digit (a.indexWrite k) - digit (cells (k, .cell))) (fun r => old (k, r)) role
    | .inr _, _, _, _ => 0

/-- The run with residues. -/
def runMod (t : ℕ) := FreeHeads.run T.control (T.motion x q) t

variable {T x q}

theorem head_runMod_le [NeZero q] (t : ℕ) (j) : (T.runMod x q t).head j ≤ q + t := by
  induction t generalizing j with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have bound (move indexMove change) (old : Role → ℕ) (le : ∀ r, old r ≤ q + t) (r) :
        shift q move indexMove change old r ≤ q + (t + 1) := by
      have := le .address; have := le .offset; have := le .cell; have := le .clock
      have residue (z : ZMod q) : z.val ≤ q + (t + 1) := z.val_lt.le.trans (Nat.le_add_right ..)
      cases r <;> cases move <;> rcases indexMove with _ | _ | _ | _ <;>
        simp only [shift, Option.elim, residue, Move.offset] <;> omega
    show (T.motion x q).move (T.runMod x q t).state _ _ j ≤ _
    cases (T.runMod x q t).state
    exacts [bound _ _ _ _ (fun _ => ih _) _, Nat.zero_le _]

/-! ## When it is faithful -/

theorem cast_address {k : ℕ} (index : ℕ → Letter k) (n : ℕ) :
    (address index n : ZMod q) = ∑ i ∈ range n, (digit (index i) : ZMod q) * 2 ^ i := by
  rw [address, ofBits_eq_ofDigits, ofDigits, Nat.cast_sum, sum_range]
  exact sum_congr rfl fun i _ => by by_cases one : index i = some (.inl true) <;> simp [digit, one]

theorem cast_address_blank (k n : ℕ) : (address (k := k) (fun _ => none) n : ZMod q) = 0 := by simp [cast_address, digit]

theorem cast_address_write {k : ℕ} {index : ℕ → Letter k} {i t : ℕ} (le : i ≤ t) (blank : index t = none) (v : Letter k) :
    (address (Function.update index i v) (t + 1) : ZMod q) = address index t + (digit v - digit (index i) : ℤ) * 2 ^ i := by
  have mem : i ∈ range (t + 1) := mem_range.2 (by omega)
  have longer : (address index t : ZMod q) = address index (t + 1) := by simp [cast_address, sum_range_succ, blank, digit]
  rw [longer, cast_address, cast_address, ← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem, Function.update_self,
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  push_cast
  ring

variable (q) in
/-- At the time `t`, the tape `k` of `c` is represented in `d`, as far as the positions in `S` are concerned. -/
structure Tracks (S : Finset ℤ) (t : ℕ) (c : T.Config)
    (d : FreeHeads.Config (Fin T.states ⊕ Bool) (Fin T.tapes × Role) (Letter T.symbols)) (k : Fin T.tapes) : Prop where
  head : d.head (k, .head) = (c.head k : ZMod q).val
  tape : ∀ z ∈ S, d.tape (k, .head) (z : ZMod q).val = c.tape k z
  address : d.head (k, .address) = (address (c.index k) t : ZMod q).val
  offset : d.head (k, .offset) = c.indexHead k
  clock : d.head (k, .clock) = t
  index : ∃ base, d.head (k, .cell) = base + c.indexHead k ∧ base + c.indexHead k ≤ t ∧
    ∀ i, d.tape (k, .cell) (base + i) = c.index k i
  fresh : ∀ α ≥ t, d.tape (k, .cell) α = none

section Faithful

variable [NeZero q] {S : Finset ℤ} {t : ℕ} (separates : Set.InjOn (Int.cast : ℤ → ZMod q) S)
include separates

theorem tracks_zero (input : ∀ i < x.length, (i : ℤ) ∈ S) (k) : Tracks q S 0 (T.run x 0) (T.runMod x q 0) k := by
  refine ⟨?_, fun z mem => ?_, ?_, rfl, rfl, ⟨0, rfl, le_rfl, ?_⟩, ?_⟩ <;> simp only [runMod, FreeHeads.run, motion, run]
  · simp
  · have same (lt : (z : ZMod q).val < x.length) : ((z : ZMod q).val : ℤ) = z :=
      separates (input _ lt) mem (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    have below (nonneg : 0 ≤ z) : (z : ZMod q).val ≤ z.toNat := by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
      rw [Int.cast_natCast, ZMod.val_natCast]
      exact Nat.mod_le ..
    grind
  all_goals simp [cast_address_blank]

theorem tracks_succ (low : T.highFirst = false) {s : Fin T.states} (running : (T.run x t).state = .inl s)
    (same : (T.runMod x q t).state = .inl s)
    (mem : ∀ k, (T.run x t).head k ∈ S) (h : ∀ k, Tracks q S t (T.run x t) (T.runMod x q t) k) :
    (T.runMod x q (t + 1)).state = (T.run x (t + 1)).state ∧
      ∀ k, Tracks q S (t + 1) (T.run x (t + 1)) (T.runMod x q (t + 1)) k := by
  rw [show T.runMod x q (t + 1) = FreeHeads.step T.control (T.motion x q) (T.runMod x q t) from rfl, run]
  generalize T.run x t = c, T.runMod x q t = d at *
  have scanned (k) : d.scanned (k, .head) = c.tape k (c.head k) ∧ d.scanned (k, .cell) = c.index k (c.indexHead k) := by
    obtain ⟨base, cell, -, index⟩ := (h k).index
    simp only [FreeHeads.Config.scanned, (h k).head, (h k).tape _ (mem k), cell, index, and_self]
  have action : T.action s (fun k => c.tape k (c.head k)) (fun k => c.index k (c.indexHead k)) = T.act s d.scanned := by
    simp only [act, scanned]
  simp only [running, FreeHeads.step, same, action]
  refine ⟨rfl, fun k => ?_⟩
  obtain ⟨head, tape, residue, offset, clock, ⟨base, cell, early, index⟩, fresh⟩ := h k
  constructor <;> simp only [control, motion, shift, head, residue, offset, clock, cell, scanned, Function.update_apply] <;>
    generalize T.act s d.scanned = a
  · cases a.move k <;> simp only [Option.elim, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast, target, low, Bool.false_eq_true,
      ite_false]
  · exact fun z hz => if_congr ⟨fun e => separates hz (mem k) (ZMod.val_injective q e), fun e => by rw [e]⟩
      rfl (tape z hz)
  · cases a.indexMove k
    · simp [cast_address_blank]
    · simp only [Option.elim, ZMod.natCast_zmod_val]
      rw [cast_address_write (by omega) ((index t).symm.trans (fresh _ (by omega)))]
  · cases a.indexMove k <;> rfl
  · rcases a.indexMove k with _ | m <;> simp only [Option.elim]
    · exact ⟨t + 1, rfl, le_rfl, fun i => (ite_eq_right (by omega)).trans (fresh _ (by omega))⟩
    · exact ⟨base, by omega, by cases m <;> simp only [Move.offset] <;> omega,
        fun i => (if_congr (by omega) rfl (index i)).trans (Function.update_apply ..).symm⟩
  · exact fun α late => (ite_eq_right (by omega)).trans (fresh _ (by omega))

/-- If `q` separates the cells of the input and the cells that are visited, then the run with residues is faithful. -/
theorem state_runMod (low : T.highFirst = false) (input : ∀ i < x.length, (i : ℤ) ∈ S)
    (visited : ∀ i < t, ∀ k, (T.run x i).head k ∈ S) :
    (T.runMod x q t).state = (T.run x t).state := by
  suffices _ ∧ ((T.run x t).state.isLeft → ∀ k, Tracks q S t (T.run x t) (T.runMod x q t) k) from And.left this
  induction t with
  | zero => exact ⟨rfl, fun _ => tracks_zero separates input⟩
  | succ t ih =>
    obtain ⟨same, tracks⟩ := ih fun i lt => visited i (by omega)
    rcases state : (T.run x t).state with s | answer <;> rw [state] at same tracks
    · exact (tracks_succ separates low state same (visited t t.lt_succ_self) (tracks rfl)).imp_right fun h _ => h
    · have halted : (T.runMod x q (t + 1)).state = .inr answer := congrArg (T.control.next · _) same
      simp [halted, run, state]

end Faithful

/-! ## Its steps take little space -/

variable {ι : Type} {Γ : Context ι} {q : ι → ℕ} [∀ i, NeZero (q i)]

theorem computes_shift {old : ι → Role → ℕ} (hq : Γ.Computes q) (h : ∀ r, Γ.Computes fun i => old i r)
    (move indexMove : Option Move) (change : ℤ) (r : Role) :
    Γ.Computes fun i => shift (q i) move indexMove change (old i) r := by
  have integer (z : ℤ) : Γ.Computes fun i => (z : ZMod (q i)) := by
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp only [Int.cast_neg, Int.cast_natCast] <;> space
  have power : Γ.Computes fun i => (2 : ZMod (q i)) ^ old i .offset :=
    (Small.zmod hq).recurrence (fun _ n => 2 ^ n) (fun _ _ z => z + z) (fun _ _ => by ring) (h _)
      (hq.zmodOne.congr fun _ => pow_zero _) (by space)
  have moved (m : Move) : Γ.Computes fun i => (old i .offset + m.offset).toNat :=
    (((h .offset).add (.const (m.offset + 1).toNat)).sub (.const 1)).congr fun _ => by
      cases m <;> simp only [Move.offset] <;> omega
  cases r <;> cases move <;> cases indexMove <;> simp only [shift, Option.elim] <;> space

theorem computed_motion (T : RandomAccessTM) {x : ι → List Bool} (hx : Γ.Reads x) (hq : Γ.Computes q) :
    FreeHeads.Motion.Computed Γ fun i => T.motion (x i) (q i) where
  init j v := FreeHeads.computes_cases (fun o => (hx.weaken.getElem? .var).eq (.const o)) _ fun o : Option Bool =>
    Decides.const ((if j = (T.input, .head) then o.map .inl else none) = v)
  move _ e h
    | .inl _, _, (k, _) => computes_shift (hq.pull e) (fun r => h (k, r)) ..
    | .inr _, _, _ => .const 0

end RamSpace.RandomAccessTM
