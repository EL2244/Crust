import Shared.Complexity.WordRAM.Basic
import Shared.Complexity.WordRAM.Language

/-! # Compiling expressions

The variable with the number `n` lives in the register `2 * n`, and the odd registers are a stack for intermediate values.
The arrays are interleaved in the memory by a pairing function. -/

namespace Complexity.WordRAM.Compile

variable {N : Type} {w : ℕ}

/-- The address of the entry `i` of the array with the number `a`. -/
def address (a i : ℕ) : ℕ := (i + a) * (i + a) + a

theorem address_inj {a b i j : ℕ} : address a i = address b j ↔ a = b ∧ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have lt {a b i j : ℕ} (lt : i + a < j + b) : address a i < address b j := by
    have := Nat.mul_le_mul (Nat.add_one_le_of_lt lt) (Nat.add_one_le_of_lt lt)
    have : (i + a + 1) * (i + a + 1) = (i + a) * (i + a) + 2 * (i + a) + 1 := by ring
    unfold address
    omega
  have sum : i + a = j + b := by have := @lt a b i j; have := @lt b a j i; omega
  rw [address, address, sum] at h
  omega

theorem address_mono (a : ℕ) {i j : ℕ} (h : i ≤ j) : address a i ≤ address a j := by
  unfold address
  gcongr

theorem toNat_word {n : ℕ} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem word_inj {m n : ℕ} (hm : m < 2 ^ w) (hn : n < 2 ^ w) : BitVec.ofNat w m = .ofNat w n ↔ m = n := by
  rw [← BitVec.toNat_inj, toNat_word hm, toNat_word hn]

/-! ## Instructions that change only registers -/

@[simp] def isLocal : Instr → Bool
  | .const .. | .op .. | .load .. | .input .. | .length _ => true
  | _ => false

@[simp] def onRegs (x : List ℕ) (mem : BitVec w → BitVec w) (reg : ℕ → BitVec w) (i : Instr) : ℕ → BitVec w :=
  (i.exec x ⟨0, reg, mem, [], []⟩).reg

theorem iterate_local {p : Program} {x : List ℕ} {l : List Instr} (h : l.all isLocal = true) {c : Config w}
    (placed : Placed p c.pc l) :
    (p.next x)^[l.length] c = { c with pc := c.pc + l.length, reg := l.foldl (onRegs x c.mem) c.reg } := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have one : p.next x c = { c with pc := c.pc + 1, reg := onRegs x c.mem c.reg i } := by
      rw [Program.next, placed.1]
      cases i <;> first | rfl | exact absurd h.1 Bool.false_ne_true
    rw [List.length_cons, Function.iterate_succ_apply, one, ih h.2 placed.2]
    simp only [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The register `k` has received `v`, and the variables and the stack below `k` are unchanged. -/
def Leaves (k v : ℕ) (reg reg' : ℕ → BitVec w) : Prop := reg' k = .ofNat w v ∧ ∀ r, r % 2 = 0 ∨ r < k → reg' r = reg r

/-- Apply an operation to the registers `k` and `k + 2`. -/
def opCode (k : ℕ) : NatOp → List Instr
  | .add => [.op .add k k (k + 2)]
  | .sub => [.op .less (k + 4) (k + 2) k, .op .sub k k (k + 2), .op .mul k k (k + 4)]
  | .mul => [.op .mul k k (k + 2)]
  | .div => [.op .div k k (k + 2)]
  | .mod => [.op .mod k k (k + 2)]
  | .and => [.op .and k k (k + 2)]
  | .or => [.op .or k k (k + 2)]
  | .xor => [.op .xor k k (k + 2)]
  | .shiftRight => [.op .shiftRight k k (k + 2)]
  | .less => [.op .less k k (k + 2)]

theorem opCode_leaves (x : List ℕ) (mem : BitVec w → BitVec w) (o : NatOp) {k a b : ℕ} {reg : ℕ → BitVec w}
    (odd : k % 2 = 1) (ha : a < 2 ^ w) (hb : b < 2 ^ w) (ra : reg k = .ofNat w a) (rb : reg (k + 2) = .ofNat w b) :
    Leaves k (o.eval a b) reg ((opCode k o).foldl (onRegs x mem) reg) := by
  constructor
  · have lt {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : BitVec.ofNat w a < .ofNat w b ↔ a < b := by
      rw [BitVec.lt_def, toNat_word ha, toNat_word hb]
    have word {u : BitVec w} {n : ℕ} (h : u.toNat = n) : u = .ofNat w n := by simp [← h]
    cases o <;> simp only [opCode, List.foldl, onRegs, Instr.exec, Config.assign, Op.eval, NatOp.eval, ra, rb, ↓reduceIte,
      Nat.left_eq_add, Nat.add_eq_left, Nat.add_left_cancel_iff, Nat.reduceEqDiff, lt ha hb, lt hb ha]
    case add => rw [BitVec.ofNat_add]
    case mul => rw [BitVec.ofNat_mul]
    case sub =>
      split
      · next h =>
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h.le
        simp [BitVec.ofNat_add, BitVec.add_sub_cancel]
      · simp [show a - b = 0 by omega]
    case less => split <;> rfl
    all_goals
      apply word
      simp only [BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
        BitVec.toNat_ushiftRight, toNat_word ha, toNat_word hb]
  · intro r hr
    have h : r ≠ k := by omega
    have h' : r ≠ k + 4 := by omega
    cases o <;> simp [opCode, Instr.exec, Config.assign, h, h']

/-! ## Expressions -/

variable (ν : N → ℕ) (B : ℕ)

/-- Put the value of an expression in the register `k`. -/
def exprCode (k : ℕ) : Expr N → List Instr
  | .const c => [.const k c]
  | .var v => [.op .or k (2 * ν v) (2 * ν v)]
  | .get a i => exprCode k i ++
    [.const (k + 2) (ν a), .op .add k k (k + 2), .op .mul k k k, .op .add k k (k + 2), .load k k]
  | .input i => exprCode k i ++ [.input k k]
  | .length => [.length k]
  | .op o a b => exprCode k a ++ exprCode (k + 2) b ++ opCode k o

theorem exprCode_local (k : ℕ) (e : Expr N) : (exprCode ν k e).all isLocal = true := by
  induction e generalizing k with
  | op o _ _ a b => simp only [exprCode, List.all_append, a, b]; cases o <;> rfl
  | get _ _ a | input _ a => simp only [exprCode, List.all_append, a]; rfl
  | _ => rfl

/-- A bound on all values and addresses in the evaluation of an expression. -/
def exprBound : Expr N → ℕ
  | .const c => c
  | .var _ | .length => B
  | .get a i => address (ν a) (exprBound i) + exprBound i + B
  | .input i => exprBound i + B
  | .op _ a b => (exprBound a + exprBound b + 2) * (exprBound a + exprBound b + 2) + (exprBound a + exprBound b)

/-- The registers and the memory hold the state `s`, all of whose numbers are at most `B`. -/
structure Holds (s : State N) (reg : ℕ → BitVec w) (mem : BitVec w → BitVec w) : Prop where
  var : ∀ v, reg (2 * ν v) = .ofNat w (s.var v)
  arr : ∀ a i, address (ν a) i < 2 ^ w → mem (.ofNat w (address (ν a) i)) = .ofNat w (s.arr a i)
  var_le : ∀ v, s.var v ≤ B
  arr_le : ∀ a i, s.arr a i ≤ B
  input_le : ∀ i, s.input.getD i 0 ≤ B
  length_le : s.input.length ≤ B

variable {ν B} {s : State N} {reg reg' : ℕ → BitVec w} {mem : BitVec w → BitVec w}

theorem Holds.leaves {k v : ℕ} (h : Holds ν B s reg mem) (l : Leaves k v reg reg') : Holds ν B s reg' mem :=
  { h with var := fun v => (l.2 _ (by omega)).trans (h.var v) }

theorem Holds.eval_le (h : Holds ν B s reg mem) (e : Expr N) : e.eval s ≤ exprBound ν B e := by
  induction e with
  | const c => exact le_rfl
  | var v => exact h.var_le v
  | length => exact h.length_le
  | get a i => exact (h.arr_le ..).trans (Nat.le_add_left ..)
  | input i => exact (h.input_le _).trans (Nat.le_add_left ..)
  | op o a b ha hb => exact (o.eval_le (by omega) (by omega)).trans (Nat.le_add_right ..)

theorem Holds.exprCode_leaves (h : Holds ν B s reg mem) (e : Expr N) (fits : exprBound ν B e < 2 ^ w) {k : ℕ}
    (odd : k % 2 = 1) : Leaves k (e.eval s) reg ((exprCode ν k e).foldl (onRegs s.input mem) reg) := by
  have ne {k : ℕ} (odd : k % 2 = 1) {r : ℕ} (hr : r % 2 = 0 ∨ r < k) : r ≠ k ∧ r ≠ k + 2 := by omega
  induction e generalizing k reg with
  | const c | length | var v =>
    exact ⟨by simp [exprCode, Instr.exec, Config.assign, Op.eval, h.var],
      fun r hr => by simp [exprCode, Instr.exec, Config.assign, ne odd hr]⟩
  | input i ih =>
    rw [exprBound] at fits
    have le := h.eval_le i
    have l := ih h (by omega) odd
    rw [exprCode, List.foldl_append]
    generalize List.foldl _ reg (exprCode ν k i) = reg' at l
    exact ⟨by simp [Instr.exec, Config.assign, l.1, Nat.mod_eq_of_lt (show i.eval s < 2 ^ w by omega)],
      fun r hr => by simp [Instr.exec, Config.assign, ne odd hr, l.2 r hr]⟩
  | get a i ih =>
    rw [exprBound] at fits
    have le := address_mono (ν a) (h.eval_le i)
    have l := ih h (by omega) odd
    rw [exprCode, List.foldl_append]
    generalize List.foldl _ reg (exprCode ν k i) = reg' at l
    refine ⟨Eq.trans ?_ (h.arr a (i.eval s) (by omega)), fun r hr => by simp [Instr.exec, Config.assign, ne odd hr, l.2 r hr]⟩
    simp [Instr.exec, Config.assign, l.1, Op.eval, address, BitVec.ofNat_add, BitVec.ofNat_mul]
  | op o a b iha ihb =>
    rw [exprBound] at fits
    have lea := h.eval_le a
    have leb := h.eval_le b
    have la := iha h (by omega) odd
    have lb := ihb (h.leaves la) (by omega) (k := k + 2) (by omega)
    have lo := opCode_leaves s.input mem o odd (by omega) (by omega) ((lb.2 k (by omega)).trans la.1) lb.1
    rw [exprCode, List.foldl_append, List.foldl_append]
    exact ⟨lo.1, fun r hr => (lo.2 r hr).trans ((lb.2 r (by omega)).trans (la.2 r hr))⟩

end Complexity.WordRAM.Compile
