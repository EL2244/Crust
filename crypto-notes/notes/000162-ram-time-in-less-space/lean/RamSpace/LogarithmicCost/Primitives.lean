import RamSpace.LogarithmicCost.Trie
import Shared.Complexity.WordRAM.Language

/-!
# Long integers on a word RAM

A word RAM that keeps a trie can be viewed as a machine with two integer registers `a` and `b`, an integer memory `X`, and a
stack and a carry for doing sums. This file gives the steps that it can take in constant time. Later files see only the view,
and never the trie.
-/

namespace RamSpace.LogarithmicCost

open Complexity.WordRAM

/-- The variables and the arrays of the word RAM. -/
inductive Name
  | a | b | carry | height | pc | position | left | count | slot
  | stack | key | child | negative | cell
  deriving DecidableEq, Countable

structure View where
  pc : ℕ
  X : ℤ → ℤ
  position : ℕ
  /-- The number of instructions that may still be carried out. -/
  left : ℕ
  (a b carry : ℤ := 0)
  stack : List ℤ := []

/-- After `n` units of work on the input `x`, the state `s` stands for the view `v`. -/
structure Shows (x : List Bool) (n : ℕ) (val : ℕ → ℤ) (s : State Name) (v : View) : Prop where
  trie : Trie (s.var .count) (s.arr .key) (s.arr .child) (s.arr .negative) (s.arr .cell) val v.X
  a : s.var .a < s.var .count ∧ val (s.var .a) = v.a
  b : s.var .b < s.var .count ∧ val (s.var .b) = v.b
  carry : s.var .carry ≤ 1 ∧ s.var .carry = v.carry
  stack : (List.range (s.var .height)).reverse.map (fun i => (s.arr .stack i : ℤ)) = v.stack
  pc : s.var .pc = v.pc
  position : s.var .position = v.position
  left : s.var .left = v.left
  input : s.input = x.map Bool.toNat
  output : s.output = []
  time_le : s.time ≤ n
  count_le : s.var .count ≤ n + 2
  height_le : s.var .height ≤ n
  position_le : s.var .position ≤ n
  left_le : s.var .left ≤ n

/-- The command leads from the view `v` to `v'` with `k` units of work, provided that the total work fits in a word. -/
def Does (x : List Bool) (c : Cmd Name) (k : ℕ) (v v' : View) : Prop :=
  ∀ ⦃B n val s⦄, Shows x n val s v → 2 * (n + k) + 4 ≤ B → c.Ends B s fun s' => ∃ val', Shows x (n + k) val' s' v'

/-- In the view `v` the expression has the value `z`. -/
def Gives (x : List Bool) (e : Expr Name) (v : View) (z : ℤ) : Prop := ∀ ⦃n val s⦄, Shows x n val s v → e.eval s = z

/-- In the view `v` the expression tells whether `P` holds. -/
def Tests (x : List Bool) (e : Expr Name) (v : View) (P : Prop) : Prop := ∀ ⦃n val s⦄, Shows x n val s v → (e.eval s ≠ 0 ↔ P)

variable {x : List Bool} {n k k' : ℕ} {val : ℕ → ℤ} {s : State Name} {v v' v'' : View} {c d : Cmd Name} {e : Expr Name}
  {z : ℤ} {P : Prop}

theorem Shows.mono (h : Shows x n val s v) (le : n ≤ k) : Shows x k val s v :=
  { h with
    time_le := h.time_le.trans le
    count_le := h.count_le.trans (by omega)
    height_le := h.height_le.trans le
    position_le := h.position_le.trans le
    left_le := h.left_le.trans le }

/-! ## Control -/

theorem Does.skip : Does x .skip 0 v v := fun _ _ val _ h _ => Cmd.ends_skip.2 ⟨val, h⟩

theorem Does.mono (h : Does x c k v v') (le : k ≤ k') : Does x c k' v v' := fun _ _ _ _ shows room =>
  (h shows (by omega)).mono fun _ ⟨val, h⟩ => ⟨val, h.mono (by omega)⟩

theorem Does.cast (h : Does x c k v v') (eq : v' = v'') : Does x c k v v'' := eq ▸ h

theorem Does.seq (hc : Does x c k v v') (hd : Does x d k' v' v'') : Does x (c ;; d) (k + k') v v'' := fun _ n _ _ shows room =>
  Cmd.ends_seq.2 ((hc shows (by omega)).mono fun _ ⟨_, h⟩ => add_assoc n k k' ▸ hd h (by omega))

theorem Does.yes (test : Tests x e v P) (holds : P) (h : Does x c k v v') : Does x (.ite e c d) k v v' := fun _ _ _ _ shows room =>
  Cmd.ends_ite.2 ⟨fun _ => h shows room, fun zero => absurd zero ((test shows).2 holds)⟩

theorem Does.no (test : Tests x e v P) (fails : ¬ P) (h : Does x d k v v') : Does x (.ite e c d) k v v' := fun _ _ _ _ shows room =>
  Cmd.ends_ite.2 ⟨fun ne => absurd ((test shows).1 ne) fails, fun _ => h shows room⟩

theorem Does.done (test : Tests x e v P) (fails : ¬ P) : Does x (.while e c) 0 v v := fun _ _ val s shows _ =>
  ⟨s, .done (not_not.1 (mt (test shows).1 fails)), val, shows⟩

theorem Does.again (test : Tests x e v P) (holds : P) (body : Does x c k v v') (rest : Does x (.while e c) k' v' v'') :
    Does x (.while e c) (1 + (k + k')) v v'' := by
  intro B n val s shows room
  have tick : Shows x (n + 1) val s.tick v := { shows.mono n.le_succ with time_le := Nat.succ_le_succ shows.time_le }
  obtain ⟨_, first, s', later, h⟩ := Cmd.ends_seq.1 (body.seq rest (B := B) tick (by omega))
  exact ⟨s', .again ((test shows).2 holds) first later, add_assoc n .. ▸ h⟩

/-! ## Registers and memory -/

theorem gives_const (m : ℕ) : Gives x (.const m) v m := fun _ _ _ _ => rfl

/-- `a := 0` or `a := -1` -/
theorem does_root (he : Gives x e v z) (le : z ≤ 1) : Does x (.set .a e) 0 v { v with a := -z } := fun B n val s h room => by
  obtain rfl := he h
  exact Cmd.ends_set.2 ⟨by omega, val, { h with a := h.trie.root (e.eval s) (by omega) }⟩

/-- `b := a` -/
def save : Cmd Name := .set .b (.var .a)

theorem does_save : Does x save 0 v { v with b := v.a } := fun B n val s h room =>
  Cmd.ends_set.2 ⟨h.a.1.le.trans (h.count_le.trans (by omega)), val, { h with b := h.a }⟩

/-- `a := X[a]` -/
def follow : Cmd Name := .set .a (.get .cell (.var .a))

theorem does_follow : Does x follow 0 v { v with a := v.X v.a } := fun B n val s h room =>
  have ⟨node, eq⟩ := h.trie.content _ h.a.1
  Cmd.ends_set.2 ⟨node.le.trans (h.count_le.trans (by omega)), val, { h with a := ⟨node, eq.trans (congrArg v.X h.a.2)⟩ }⟩

/-- `X[a] := b` -/
def write : Cmd Name := .put .cell (.var .a) (.var .b)

theorem does_write : Does x write 0 v { v with X := Function.update v.X v.a v.b } := fun B n val s h room => by
  have trie := h.trie.write h.a.1 h.b.1
  rw [h.a.2, h.b.2] at trie
  exact Cmd.ends_put.2 ⟨h.b.1.le.trans (h.count_le.trans (by omega)), val, { h with trie := by simpa using trie }⟩

def goto (target : ℕ) : Cmd Name := .set .pc (.const target)

theorem does_goto (target : ℕ) : Does x (goto target) target v { v with pc := target } := fun B n val s h room =>
  Cmd.ends_set.2 ⟨show target ≤ B by omega, val, { h.mono (n.le_add_right target) with pc := rfl }⟩

/-- Go to the next symbol of the input. -/
def advance : Cmd Name := .set .position (.var .position + .const 1)

theorem does_advance : Does x advance 1 v { v with position := v.position + 1 } := fun B n val s h room =>
  have le := Nat.succ_le_succ h.position_le
  Cmd.ends_set.2 ⟨le.trans (by omega), val, { h.mono n.le_succ with position := congrArg (· + 1) h.position, position_le := le }⟩

def countDown : Cmd Name := .set .left (.var .left - .const 1)

theorem does_countDown : Does x countDown 0 v { v with left := v.left - 1 } := fun B n val s h room =>
  have le := (Nat.sub_le _ 1).trans h.left_le
  Cmd.ends_set.2 ⟨le.trans (by omega), val, { h with left := congrArg (· - 1) h.left, left_le := le }⟩

/-! ## Bits -/

/-- `a := 2a + e % 2`. This is a step down the trie, and the only place where a node is made. -/
def append (e : Expr Name) : Cmd Name :=
  .set .slot (.const 2 * .var .a + e % .const 2) ;;
  .ite (.eq (.get .key (.get .child (.var .slot))) (.var .slot)) .skip
    (.put .key (.var .count) (.var .slot) ;; .put .child (.var .slot) (.var .count) ;;
      .put .negative (.var .count) (.get .negative (.var .a)) ;; .set .count (.var .count + .const 1)) ;;
  .set .a (.get .child (.var .slot))

theorem does_append (he : Gives x e v z) : Does x (append e) 1 v { v with a := 2 * v.a + z % 2 } := by
  intro B n val s h room
  obtain ⟨k, hk⟩ : ∃ k, 2 * s.var .a + e.eval s % 2 = k := ⟨_, rfl⟩
  have half : k / 2 = s.var .a := by omega
  have value : 2 * val (k / 2) + k % 2 = 2 * v.a + z % 2 := by rw [half, h.a.2, ← he h]; omega
  have := h.a.1; have := h.count_le; have node := h.trie.child_lt k
  rw [append, Cmd.ends_seq, Cmd.ends_set, show Expr.eval s (.const 2 * .var .a + e % .const 2) = k from hk]
  simp only [Cmd.ends_seq, Cmd.ends_set, Cmd.ends_put, Cmd.ends_ite, Cmd.ends_skip]
  refine ⟨by omega, fun found => ?_, fun missing => ?_⟩
  · have bits := (h.trie.parent _ node).2.1
    rw [show s.arr .key (s.arr .child k) = k by simpa using found, value] at bits
    exact ⟨node.le.trans (by omega), val, { h.mono n.le_succ with a := ⟨node, bits⟩ }⟩
  · have trie := h.trie.allocate (k := k) (by omega) (by simpa using missing)
    rw [value, half] at trie
    have sign : s.arr .negative (s.var .a) ≤ B := by rw [h.trie.sign _ h.a.1]; split <;> omega
    exact ⟨show k ≤ B by omega, show s.var .count ≤ B by omega, sign, show s.var .count + 1 ≤ B by omega, by simp; omega,
      fun i => if i = s.var .count then 2 * v.a + z % 2 else val i,
      { h.mono n.le_succ with
        trie := by simpa using trie
        a := by simp
        b := ⟨Nat.lt_succ_of_lt h.b.1, (ite_eq_right h.b.1.ne).trans h.b.2⟩
        count_le := Nat.succ_le_succ h.count_le }⟩

theorem does_carry (bit : Bool) : Does x (.set .carry (.const bit.toNat)) 0 v { v with carry := bit.toNat } :=
  fun B n val s h room => Cmd.ends_set.2 ⟨bit.toNat_le.trans (by omega), val, { h with carry := ⟨bit.toNat_le, rfl⟩ }⟩

/-- One column of a sum: `a` and `b` lose their last bits, which are added to the carry, and the total goes on the stack. If
`flip` is set, the bit of `b` is flipped first. -/
def column (flip : Bool) : Cmd Name :=
  .put .stack (.var .height)
    (.get .key (.var .a) % .const 2 + (.get .key (.var .b) + .const flip.toNat) % .const 2 + .var .carry) ;;
  .set .carry (.get .stack (.var .height) / .const 2) ;;
  .set .height (.var .height + .const 1) ;;
  .set .a (.get .key (.var .a) / .const 2) ;;
  .set .b (.get .key (.var .b) / .const 2)

def View.column (v : View) (flip : Bool) : View :=
  let total := v.a % 2 + (v.b + flip.toNat) % 2 + v.carry
  { v with a := v.a / 2, b := v.b / 2, carry := total / 2, stack := total :: v.stack }

theorem does_column (flip : Bool) : Does x (column flip) 1 v (v.column flip) := by
  intro B n val s h room
  obtain ⟨a_lt, a_bits, -⟩ := h.trie.parent _ h.a.1
  obtain ⟨b_lt, b_bits, -⟩ := h.trie.parent _ h.b.1
  rw [h.a.2] at a_bits
  rw [h.b.2] at b_bits
  have := h.count_le; have := h.height_le
  rw [column, Cmd.ends_seq, Cmd.ends_put]
  generalize sum : Expr.eval s (_ + Expr.var .carry) = total
  obtain ⟨small, eq⟩ : total ≤ 3 ∧ v.a % 2 + (v.b + flip.toNat) % 2 + v.carry = total := by
    have := h.carry
    simp only [Expr.eval_add, Expr.eval_mod, Expr.eval, NatOp.eval] at sum
    omega
  simp only [Cmd.ends_seq, Cmd.ends_set, View.column, eq]
  exact ⟨by omega, by simp; omega, show s.var .height + 1 ≤ B by omega, a_lt.le.trans (by omega), b_lt.le.trans (by omega), val,
    { h.mono n.le_succ with
      a := ⟨a_lt, show val (s.arr .key (s.var .a) / 2) = v.a / 2 by omega⟩
      b := ⟨b_lt, show val (s.arr .key (s.var .b) / 2) = v.b / 2 by omega⟩
      carry := by simp; omega
      stack := by simp +contextual [List.range_succ, ← h.stack, Nat.ne_of_lt]
      height_le := Nat.succ_le_succ h.height_le }⟩

def top : Expr Name := .get .stack (.var .height - .const 1)

def pop : Cmd Name := .set .height (.var .height - .const 1)

theorem Shows.of_cons {l : List ℤ} (h : Shows x n val s v) (eq : v.stack = z :: l) :
    s.arr .stack (s.var .height - 1) = z ∧ (List.range (s.var .height - 1)).reverse.map (fun i => (s.arr .stack i : ℤ)) = l := by
  have stack := h.stack.trans eq
  generalize s.var .height = m at stack
  cases m
  · exact nomatch stack
  · simpa [List.range_succ] using stack

theorem gives_top {l : List ℤ} (eq : v.stack = z :: l) : Gives x top v z := fun _ _ _ h => (h.of_cons eq).1

theorem does_pop {l : List ℤ} (eq : v.stack = z :: l) : Does x pop 0 v { v with stack := l } := fun B n val s h room =>
  have le := (Nat.sub_le _ 1).trans h.height_le
  Cmd.ends_set.2 ⟨le.trans (by omega), val, { h with stack := (h.of_cons eq).2, height_le := le }⟩

/-! ## Tests and expressions -/

theorem tests_stack : Tests x (.var .height) v (v.stack ≠ []) := fun _ _ _ h => by simp [← h.stack]

/-- Has one of the registers any bits left, apart from its sign? -/
def bitsLeft : Expr Name := (.var .a - .const 1) + (.var .b - .const 1)

theorem tests_bitsLeft : Tests x bitsLeft v (¬ (v.a ∈ Set.Ico (-1) 1 ∧ v.b ∈ Set.Ico (-1) 1)) := fun _ val s h => by
  have root {i} (hi : i < s.var .count) : val i ∈ Set.Ico (-1) 1 ↔ i - 1 = 0 := by
    have := h.trie.eq_root hi zero_le_one; have := h.trie.eq_root hi le_rfl
    rw [Set.mem_Ico]
    omega
  rw [← h.a.2, ← h.b.2, root h.a.1, root h.b.1]
  exact Nat.add_eq_zero_iff.not

/-- The sign of a sum, once the registers are down to their signs. -/
def sign (flip : Bool) : Expr Name := .var .a + (.var .b + .const flip.toNat) % .const 2 - .var .carry

theorem gives_sign (flip : Bool) (signs : v.a ∈ Set.Ico (-1) 1 ∧ v.b ∈ Set.Ico (-1) 1) :
    Gives x (sign flip) v (max (-v.a + (v.b + flip.toNat) % 2 - v.carry) 0) := fun _ val s h => by
  have root {i z} (node : i < s.var .count ∧ val i = z) (mem : -1 ≤ z ∧ z < 1) : i = -z := by
    have := h.trie.eq_root node.1 zero_le_one; have := h.trie.eq_root node.1 le_rfl
    omega
  have := root h.a signs.1; have := root h.b signs.2; have := h.carry
  simp only [sign, Expr.eval_sub, Expr.eval_add, Expr.eval_mod, Expr.eval, NatOp.eval]
  omega

def positive : Expr Name := .var .a * .not (.get .negative (.var .a))

theorem tests_positive : Tests x positive v (0 < v.a) := fun _ _ _ h => by
  simp [positive, h.trie.sign _ h.a.1, h.trie.eq_root h.a.1 zero_le_one, h.a.2]
  omega

theorem tests_pc_eq (m : ℕ) : Tests x (.eq (.var .pc) (.const m)) v (v.pc = m) := fun _ _ _ h => by simp [h.pc]

def running (m : ℕ) : Expr Name := .lt (.var .pc) (.const m) * .var .left

theorem tests_running (m : ℕ) : Tests x (running m) v (v.pc < m ∧ v.left ≠ 0) := fun _ _ _ h => by simp [running, h.pc, h.left]

def symbol : Expr Name := .input (.var .position) + .lt (.var .position) .length

theorem gives_symbol : Gives x symbol v (x[v.position]?.elim 0 fun b => b.toNat + 1) := fun _ _ _ h => by
  by_cases lt : v.position < x.length <;> simp [symbol, h.input, h.position, lt]

end RamSpace.LogarithmicCost
