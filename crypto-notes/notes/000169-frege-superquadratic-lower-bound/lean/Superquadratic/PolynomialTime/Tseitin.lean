import Superquadratic.PolynomialTime.Formulas
import Superquadratic.Tautologies.Tseitin
/-!
# Tseitin's encoding takes polynomial time

It has two recursions. The subformulas are listed with a stack, and the balanced disjunction is built in rounds. In both
loops the state stays short.
-/
namespace Superquadratic
open ProofSystems.Frege Complexity

section
variable {V : Type}

/-- The immediate subformulas. -/
def children : Formula V → List (Formula V)
  | .var _ | .const _ => []
  | .not A => [A]
  | .and A B | .or A B | .imp A B => [A, B]

/-- Replaces the top of a stack by its children. -/
def descend (stack : List (Formula V)) : List (Formula V) := stack.head?.elim [] children ++ stack.tail

/-- After k steps, the top of the stack is subformula number k. -/
theorem head_iterate_descend (k : ℕ) (stack : List (Formula V)) :
    (descend^[k] stack).head? = (stack.flatMap Formula.subformulas)[k]? := by
  have unfold (A : Formula V) : A.subformulas = A :: (children A).flatMap Formula.subformulas := by
    cases A <;> rw [Formula.subformulas] <;> simp [children]
  induction k generalizing stack with
  | zero => cases stack; rfl; rw [List.flatMap_cons, unfold]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases stack with
    | nil => rfl
    | cons A rest => rw [List.flatMap_cons, unfold A]; simp [descend]

theorem getElem?_pairUp (l : List (Formula V)) (i : ℕ) :
    (pairUp l)[i]? = l[2 * i]?.map fun A => l[2 * i + 1]?.elim A (A ⋎ ·) := by
  induction i generalizing l <;> rcases l with _ | ⟨A, _ | ⟨B, rest⟩⟩ <;> simp [pairUp, Nat.mul_succ, *]

variable [Coded V]

theorem size_le_size_code (A : Formula V) : A.size ≤ (enc A).size := by
  induction A with
  | var | const => exact Nat.succ_pos _
  | _ => simp only [Formula.size, size_code_not, size_code_and, size_code_or, size_code_imp]; omega

theorem size_code_descend (stack : List (Formula V)) : (enc (descend stack)).size ≤ (enc stack).size := by
  rcases stack with _ | ⟨A, rest⟩
  · rfl
  · cases A <;> simp [descend, children, size_enc_cons, size_code_not, size_code_and, size_code_or, size_code_imp] <;> omega

/-- Each new ∨ shortens the list by one. -/
theorem size_code_pairUp (l : List (Formula V)) :
    (enc (pairUp l)).size + 10 * (pairUp l).length ≤ (enc l).size + 10 * l.length := by
  fun_induction pairUp l with
  | case1 A B rest ih => simp only [size_enc_cons, size_code_or, List.length_cons]; omega
  | case2 => rfl

end

variable {α : Type} {e : α → Tree} {V β : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (β a)]
  {A : ∀ a, Formula (V a)} {l : ∀ a, List (Formula (V a))}

/-- A list can be computed entry by entry. -/
theorem ptime_of_entries {l : ∀ a, List (β a)} {n : α → ℕ} (hn : PTime e n) (short : ∀ a, (l a).length ≤ n a)
    (entry : PTime (ext e fun _ => ℕ) fun p => (l p.1)[p.2]?) : PTime e l := by
  refine (hn.range.filterMap (f := fun a i => (l a)[i]?) entry).congr fun a => ?_
  have take (k : ℕ) : (List.range k).filterMap ((l a)[·]?) = (l a).take k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]; cases h : (l a)[k]? <;> simp [h]
  rw [take, List.take_of_length_le (short a)]

@[ptime] theorem ptime_children (h : PTime e A) : PTime e fun a => children (A a) := by
  apply ptime_cases (f := fun _ => children) h <;> simp only [children] <;> polytime

@[ptime] theorem ptime_subformulas (h : PTime e A) : PTime e fun a => (A a).subformulas := by
  refine ptime_of_entries (n := fun a => (enc (A a)).size) (PTime.pull (ptime_size (e := fun a => enc (A a))) id h)
    (fun a => (Formula.length_subformulas _).trans_le (size_le_size_code _)) ?_
  have start : PTime (ext e fun _ => ℕ) fun p => [A p.1] := by polytime
  refine (PTime.iterate_of_small (f := fun _ => descend) (n := fun p => p.2) (by polytime) .var start start.size
    fun p k _ => ?_).head?.congr fun p => by rw [head_iterate_descend, List.flatMap_singleton]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (size_code_descend _).trans (ih (by omega))

@[ptime] theorem ptime_pairUp (h : PTime e l) : PTime e fun a => pairUp (l a) := by
  refine ptime_of_entries h.length (fun a => by rw [length_pairUp]; omega) ?_
  simp only [getElem?_pairUp]
  polytime

@[ptime] theorem ptime_balancedOr (h : PTime e l) : PTime e fun a => balancedOr (l a) := by
  simp only [balancedOr_eq]
  refine (PTime.iterate_of_small (f := fun _ => pairUp) (by polytime) (by polytime) h
    (PBound.add h.size ((PBound.const 10).mul h.length.pbound)) fun a k _ => ?_).headD (ptime_const (.const _))
  refine le_trans (Nat.le_add_right _ (10 * (pairUp^[k] (l a)).length)) ?_
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (size_code_pairUp _).trans (ih (by omega))

variable [∀ a, DecidableEq (V a)]

@[ptime] theorem ptime_hasValue {c : α → Bool} (hl : PTime e l) (hA : PTime e A) (hc : PTime e c) :
    PTime e fun a => hasValue (l a) (A a) (c a) := by
  have literal (v : ℕ) (c : Bool) : Formula.literal (v, c) = cond c (.var v) ∼(.var v) := by cases c <;> rfl
  simp only [hasValue, literal]
  polytime

@[ptime] theorem ptime_tseitin (h : PTime e l) : PTime e fun a => tseitin (l a) := by
  refine ptime_balancedOr (l := fun a => violations (l a))
    (.append (by polytime) (PTime.flatMap (f := fun a => faults (hasValue (l a))) (by polytime) ?_))
  apply ptime_cases (f := fun p : Σ a, Formula (V a) => faults (hasValue (l p.1))) .var <;> simp only [faults] <;> polytime

end Superquadratic
