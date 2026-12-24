import RamSpace.LogarithmicCost.Primitives

/-!
# Constants, sums and differences

Two integers are added as at school. Their bits are read on the way up the trie, and the bits of the sum go on the stack. They
come off it with the most significant first, and lead down the trie to the node of the sum. The work is linear in the number of
bits.
-/

namespace RamSpace.LogarithmicCost

open Complexity.WordRAM Set

variable {x : List Bool} {v : View} {flip : Bool}

/-- `a := z` -/
def constant (z : ℤ) : Cmd Name :=
  if z = 0 ∨ z = -1 then .set .a (.const z.natAbs) else constant (z / 2) ;; append (.const (z % 2).toNat)
termination_by z.natAbs
decreasing_by omega

theorem does_constant (z : ℤ) : Does x (constant z) z.natAbs v { v with a := z } := by
  fun_induction constant z with
  | case1 z root => exact ((does_root (gives_const _) (by omega)).mono (Nat.zero_le _)).cast (by congr 1; omega)
  | case2 z inner ih => exact ((ih.seq (does_append (gives_const _))).mono (by omega)).cast (by dsimp only; congr 1; omega)

/-- The integer `z`, followed by the last bits of the numbers in the list. -/
def followedBy (z : ℤ) (l : List ℤ) : ℤ := l.foldl (fun z d => 2 * z + d % 2) z

def descend : Cmd Name := .while (.var .height) (append top ;; pop)

theorem does_descend : Does x descend (2 * v.stack.length) v { v with a := followedBy v.a v.stack, stack := [] } := by
  obtain ⟨pc, X, position, left, a, b, carry, stack⟩ := v
  induction stack generalizing a with
  | nil => exact .done tests_stack (not_not.2 rfl)
  | cons d l ih =>
    exact (Does.again (v := ⟨pc, X, position, left, a, b, carry, d :: l⟩) tests_stack (l.cons_ne_nil d)
      ((does_append (gives_top rfl)).seq (does_pop rfl)) (ih _)).mono (by simp only [List.length_cons]; omega)

/-- The view at the end of a sum that is under way. Flipping all bits of `b` gives `-1 - b`. -/
def View.result (v : View) (flip : Bool) : View :=
  let sum := followedBy (v.a + (if flip then -1 - v.b else v.b) + v.carry) v.stack
  { v with a := sum, b := sum, carry := 0, stack := [] }

theorem View.result_column (v : View) (flip : Bool) : (v.column flip).result flip = v.result flip := by
  refine congrArg (fun z => { v with a := followedBy z v.stack, b := followedBy z v.stack, carry := 0, stack := [] }) ?_
  cases flip <;> simp [View.column] <;> omega

def ascend (flip : Bool) : Cmd Name := .while bitsLeft (column flip)

theorem does_ascend {L : ℕ} (ha : v.a ∈ Ico (-2 ^ L) (2 ^ L)) (hb : v.b ∈ Ico (-2 ^ L) (2 ^ L)) (carry : v.carry ∈ Icc 0 1) :
    ∃ u, Does x (ascend flip) (2 * L) v u ∧ (u.a ∈ Ico (-1) 1 ∧ u.b ∈ Ico (-1) 1) ∧ u.carry ∈ Icc 0 1 ∧
      u.stack.length ≤ v.stack.length + L ∧ u.result flip = v.result flip := by
  induction L generalizing v with
  | zero => exact ⟨v, .done tests_bitsLeft (not_not.2 ⟨ha, hb⟩), ⟨ha, hb⟩, carry, le_rfl, rfl⟩
  | succ L ih =>
    by_cases signs : v.a ∈ Ico (-1) 1 ∧ v.b ∈ Ico (-1) 1
    · exact ⟨v, (Does.done tests_bitsLeft (not_not.2 signs)).mono (Nat.zero_le _), signs, carry, Nat.le_add_right .., rfl⟩
    rw [mem_Ico] at ha hb
    rw [mem_Icc] at carry
    obtain ⟨u, rest, signs', carry', height, result⟩ := ih (v := v.column flip) (by simp only [View.column, mem_Ico]; omega)
      (by simp only [View.column, mem_Ico]; omega) (by simp only [View.column, mem_Icc]; omega)
    exact ⟨u, (Does.again tests_bitsLeft signs (does_column flip) rest).mono (by omega), signs', carry',
      height.trans_eq (Nat.succ_add_eq_add_succ ..), result.trans (v.result_column flip)⟩

/-- After one more column, what is left of the sum is `0` or `-1`. That is the root from which to descend. -/
def finish (flip : Bool) : Cmd Name := column flip ;; .set .a (sign flip) ;; descend ;; save ;; .set .carry (.const 0)

theorem does_finish (signs : v.a ∈ Ico (-1) 1 ∧ v.b ∈ Ico (-1) 1) (carry : v.carry ∈ Icc 0 1) :
    Does x (finish flip) (2 * v.stack.length + 3) v (v.result flip) := by
  rw [← v.result_column flip]
  set u := v.column flip
  simp only [mem_Ico, mem_Icc] at signs carry
  have root : Does x (.set .a (sign flip)) 0 u { u with a := u.a + (if flip then -1 - u.b else u.b) + u.carry } := by
    refine (does_root (gives_sign flip ?_) ?_).cast (congrArg (fun a => { u with a }) ?_) <;> cases flip <;>
      simp only [u, View.column, mem_Ico, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_true, ite_false] <;> omega
  exact ((does_column flip).seq <| root.seq <| does_descend.seq <| does_save.seq (does_carry false)).mono
    (by simp only [u, View.column, List.length_cons]; omega)

/-- `a := a + b`, or `a := a - b` if `flip` is set. -/
def combine (flip : Bool) : Cmd Name := .set .carry (.const flip.toNat) ;; ascend flip ;; finish flip

theorem does_combine (flip : Bool) (empty : v.stack = []) :
    Does x (combine flip) (4 * (v.a.natAbs.size + v.b.natAbs.size) + 3) v
      { v with a := if flip then v.a - v.b else v.a + v.b, b := if flip then v.a - v.b else v.a + v.b, carry := 0 } := by
  have short {z : ℤ} {L : ℕ} (le : z.natAbs.size ≤ L) : z ∈ Ico (-2 ^ L) (2 ^ L) := by
    have : (z.natAbs : ℤ) < 2 ^ L := by exact_mod_cast Nat.size_le.1 le
    rw [mem_Ico]
    omega
  obtain ⟨u, up, signs, carry, height, result⟩ := does_ascend (x := x) (flip := flip) (v := { v with carry := flip.toNat })
    (L := v.a.natAbs.size + v.b.natAbs.size) (short (Nat.le_add_right ..)) (short (Nat.le_add_left ..)) (by cases flip <;> simp)
  refine (((does_carry flip).seq (up.seq (does_finish signs carry))).mono ?_).cast (result.trans ?_)
  · simp only [empty, List.length_nil] at height
    omega
  · cases flip <;> simp [View.result, followedBy, empty]
    ring

end RamSpace.LogarithmicCost
