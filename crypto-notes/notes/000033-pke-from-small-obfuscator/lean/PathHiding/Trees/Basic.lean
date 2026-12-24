import PathHiding.Definitions.Trees
import Shared.Complexity.Math.F2

/-!
# Walks, sibling states and dummy roots

Every leaf other than `z` lies below a sibling of the path to `z`. The true root agrees off that path with the dummy that
stores the sibling states and the output, so a path-hiding encoding can be simulated from these (Lemma 8.4).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {State Out α : Type} {d : ℕ}

/-- The word `p` begins with a sibling of the path to `z`. -/
def BranchesOff (p : List F2) (z : Str d) : Prop := ∃ i q, p = sibling z i ++ q

theorem branchesOff_sibling (z : Str d) (i : Fin d) : BranchesOff (sibling z i) z := ⟨i, [], (List.append_nil _).symm⟩

theorem branchesOff_of_ne {z z' : Str d} (ne : z' ≠ z) : BranchesOff (List.ofFn z') z := by
  induction d with
  | zero => exact absurd (Subsingleton.elim _ _) ne
  | succ d ih =>
    by_cases head : z' 0 = z 0
    · obtain ⟨i, q, e⟩ := ih (z := Fin.tail z) (z' := Fin.tail z') fun e => ne (funext (Fin.cases head (congrFun e)))
      refine ⟨i.succ, q, ?_⟩
      rw [List.ofFn_succ, head, sibling, List.ofFn_succ (f := z)]
      exact congrArg (z 0 :: ·) e
    · refine ⟨0, List.ofFn (Fin.tail z'), ?_⟩
      rw [List.ofFn_succ, ← F2.add_one_eq_of_ne head]
      rfl

namespace TreeProgram
variable (P : TreeProgram State Out)

@[simp] theorem walk_nil (a : State) : P.walk a [] = a := rfl

@[simp] theorem walk_cons (a : State) (b : F2) (p : List F2) : P.walk a (b :: p) = P.walk (P.next a b) p := rfl

theorem walk_append (a : State) (p q : List F2) : P.walk a (p ++ q) = P.walk (P.walk a p) q := List.foldl_append

theorem coPath_cons (a : State) (b : F2) (z : Str d) :
    P.coPath a (Fin.cons b z : Str (d + 1)) = Fin.cons (P.next a (b + 1)) (P.coPath (P.next a b) z) :=
  funext fun i => Fin.cases rfl (fun _ => by simp [coPath, sibling]) i

theorem value_cons (a : State) (b : F2) (z : Str d) :
    P.value a (Fin.cons b z : Str (d + 1)) = P.value (P.next a b) z := by simp [value]

end TreeProgram

/-! ## Shift registers -/

theorem ofFn_shiftIn (v : Fin d → α) (b : α) : List.ofFn (shiftIn v b) = (List.ofFn v ++ [b]).tail := by
  cases d with
  | zero => simp
  | succ d =>
    rw [List.ofFn_succ (f := v), List.ofFn_succ', List.concat_eq_append]
    simp [shiftIn, Fin.succ]

theorem ofFn_foldl_shiftIn (v : Fin d → α) (p : List α) :
    List.ofFn (p.foldl shiftIn v) = (List.ofFn v ++ p).drop p.length := by
  induction p generalizing v with
  | nil => simp
  | cons b p ih =>
    rw [List.foldl_cons, ih, ofFn_shiftIn, ← List.tail_append_of_ne_nil (by simp), List.drop_tail]
    simp

/-- After `d` steps the register holds what was shifted in. -/
theorem foldl_shiftIn (v z : Fin d → α) : (List.ofFn z).foldl shiftIn v = z :=
  List.ofFn_injective (by simp [ofFn_foldl_shiftIn])

theorem front_foldl_shiftIn [Zero α] (v : Fin d → α) (b : α) (i : Fin d) :
    front ((List.replicate i b).foldl shiftIn v) = v i := by
  have head := congrArg (·[0]?) (ofFn_foldl_shiftIn v (List.replicate i b))
  beta_reduce at head
  rw [List.getElem?_drop, List.getElem?_append_left (by simp)] at head
  simpa [front, i.pos] using head

/-! ## The punctured form -/

namespace TreeProgram
variable [Zero State] [Zero Out] (P : TreeProgram State Out)

theorem next_whole (a : State) (b : F2) : (P.punctured d).next (whole a) b = whole (P.next a b) := rfl

theorem next_dummy (z : Str d) (L : Fin d → State) (o : Out) (b : F2) : (P.punctured d).next (dummy z L o) b =
    if b = front z then dummy (shiftIn z 0) (shiftIn L 0) o else whole (front L) := rfl

theorem walk_whole (a : State) (p : List F2) : (P.punctured d).walk (whole a) p = whole (P.walk a p) :=
  List.foldl_hom whole P.next_whole

@[simp] theorem value_whole (a : State) (z : Str d) : (P.punctured d).value (whole a) z = P.value a z := by
  rw [value, walk_whole]
  rfl

/-- Along its path a dummy only shifts its registers. -/
theorem walk_dummy_take (z : Str d) (L : Fin d → State) (o : Out) {k : ℕ} (hk : k ≤ d) :
    (P.punctured d).walk (dummy z L o) ((List.ofFn z).take k) =
      dummy ((List.replicate k 0).foldl shiftIn z) ((List.replicate k 0).foldl shiftIn L) o := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using hk), walk_append, ih (by omega), List.getElem_ofFn,
      List.replicate_succ', List.replicate_succ', List.foldl_append, List.foldl_append, walk_cons, next_dummy]
    exact ite_eq_left (front_foldl_shiftIn z 0 ⟨k, hk⟩).symm

theorem walk_dummy_sibling (z : Str d) (L : Fin d → State) (o : Out) (i : Fin d) (p : List F2) :
    (P.punctured d).walk (dummy z L o) (sibling z i ++ p) = whole (P.walk (L i) p) := by
  rw [walk_append, sibling, walk_append, walk_dummy_take _ _ _ _ i.2.le, walk_cons, next_dummy, front_foldl_shiftIn,
    front_foldl_shiftIn, ite_eq_right (succ_ne_self _), walk_nil, walk_whole]

@[simp] theorem value_dummy_self (z : Str d) (L : Fin d → State) (o : Out) :
    (P.punctured d).value (dummy z L o) z = o := by
  rw [value, ← List.take_of_length_le (l := List.ofFn z) List.length_ofFn.le, walk_dummy_take _ _ _ _ le_rfl]
  rfl

/-- Off its path, a dummy with the true sibling states leads to the true states. -/
theorem walk_dummy (a : State) (o : Out) {z : Str d} {p : List F2} (h : BranchesOff p z) :
    (P.punctured d).walk (dummy z (P.coPath a z) o) p = whole (P.walk a p) := by
  obtain ⟨i, q, rfl⟩ := h
  rw [walk_dummy_sibling, walk_append, coPath]

theorem value_dummy (a : State) (o : Out) (z z' : Str d) :
    (P.punctured d).value (dummy z (P.coPath a z) o) z' = if z' = z then o else P.value a z' := by
  split_ifs with h
  · rw [h, value_dummy_self]
  · rw [value, walk_dummy _ _ _ (branchesOff_of_ne h)]
    rfl

/-- The true root agrees with its dummy off the path. -/
theorem agreeOff_dummy (a : State) (z : Str d) :
    (P.punctured d).AgreeOff z (whole a) (dummy z (P.coPath a z) (P.value a z)) :=
  ⟨by rw [value_whole, value_dummy_self],
    funext fun i => (P.walk_whole a _).trans (P.walk_dummy a _ (branchesOff_sibling z i)).symm⟩

end TreeProgram
end PathHiding
