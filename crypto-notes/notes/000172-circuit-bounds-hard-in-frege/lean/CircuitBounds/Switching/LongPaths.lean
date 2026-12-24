import CircuitBounds.Switching.Cells
/-!
# The canonical procedure and its long paths

A candidate proposes contents for a few cells, and the valid candidates are the terms of a DNF in the contents. The
canonical procedure goes through the candidates in order. When it meets a valid one that agrees with all it knows, it
queries the unknown cells of that candidate. A long path is a run up to the moment when `h` cells have been queried.

What the procedure knows is given by the set `U` of unknown cells and the contents `x` of the others.
-/
noncomputable section
namespace CircuitBounds.Switching
open Finset
open Function (updateFinset)
variable {C : Type} {k : ℕ}

/-! ## Candidates -/

structure Candidate (C : Type) where
  cells : Finset C
  content : C → Content

/-- The candidate agrees with all known contents. -/
def Candidate.Agrees (c : Candidate C) (U : Finset C) (x : C → Content) : Prop := ∀ v ∈ c.cells, v ∉ U → x v = c.content v

/-- The list has every proposal for at most `k` cells, and nothing else. -/
structure AllCandidates (k : ℕ) (all : List (Candidate C)) : Prop where
  narrow : ∀ c ∈ all, #c.cells ≤ k
  complete : ∀ (S : Finset C) (x : C → Content), #S ≤ k → ∃ c ∈ all, c.cells = S ∧ ∀ v ∈ S, c.content v = x v

variable [DecidableEq C]

theorem exists_allCandidates (C : Type) [DecidableEq C] [Fintype C] (k : ℕ) :
    ∃ all : List (Candidate C), AllCandidates k all ∧ all.length ≤ (4 * Fintype.card C + 1) ^ k := by
  induction k with
  | zero =>
    exact ⟨[⟨∅, default⟩], ⟨by simp, fun S x small => by simp [card_eq_zero.1 (Nat.le_zero.1 small)]⟩, le_rfl⟩
  | succ k ih =>
    obtain ⟨old, ⟨narrow, complete⟩, short⟩ := ih
    let extend (c : Candidate C) (p : C × Content) : Candidate C := ⟨insert p.1 c.cells, Function.update c.content p.1 p.2⟩
    refine ⟨old.flatMap fun c => c :: univ.toList.map (extend c), ⟨?_, fun S x small => ?_⟩, ?_⟩
    · simp only [List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_map]
      exact fun c hc => ⟨(narrow c hc).trans k.le_succ, fun p _ => (card_insert_le _ _).trans (by simpa using narrow c hc)⟩
    · obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
      · obtain ⟨c, hc, right⟩ := complete ∅ x (by simp)
        exact ⟨c, List.mem_flatMap.2 ⟨c, hc, List.mem_cons_self⟩, right⟩
      obtain ⟨c, hc, cells, right⟩ := complete (S.erase v) x (by rw [card_erase_of_mem hv]; omega)
      refine ⟨extend c (v, x v), List.mem_flatMap.2 ⟨c, hc, List.mem_cons_of_mem _ (List.mem_map_of_mem (by simp))⟩,
        by simp [extend, cells, insert_erase hv], fun u hu => ?_⟩
      by_cases e : u = v
      · simp [extend, e]
      · simpa [extend, e] using right u (mem_erase.2 ⟨e, hu⟩)
    · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (4 * Fintype.card C + 1) short)
      simp [List.length_flatMap, mul_comm]

/-! ## Long paths -/

open Classical in
/-- The number of runs in which `h` more cells are queried, when the given candidates are left. The sum ranges over the
answers `a`. -/
def longPaths (valid : Candidate C → Prop) : List (Candidate C) → (h : ℕ) → Finset C → (C → Content) → ℕ
  | _, 0, _, _ => 1
  | [], _ + 1, _, _ => 0
  | c :: cs, h + 1, U, x =>
    if valid c ∧ c.Agrees U x then
      if c.cells ∩ U = ∅ then 0
      else ∑ a, longPaths valid cs (h + 1 - #(c.cells ∩ U)) (U \ (c.cells ∩ U)) (updateFinset x (c.cells ∩ U) a)
    else longPaths valid cs (h + 1) U x

variable (valid : Candidate C → Prop) (c : Candidate C) (cs : List (Candidate C)) (h : ℕ) (U : Finset C) (x : C → Content)

@[simp] theorem longPaths_zero : longPaths valid cs 0 U x = 1 := by cases cs <;> rfl

@[simp] theorem longPaths_nil : longPaths valid [] (h + 1) U x = 0 := rfl

/-- The sets of cells that the procedure might query for this candidate. -/
def Candidate.parts : Finset (Finset C) := c.cells.powerset.erase ∅

theorem Candidate.mem_parts {c : Candidate C} {S : Finset C} : S ∈ c.parts ↔ S ≠ ∅ ∧ S ⊆ c.cells := by
  simp [Candidate.parts]

open Classical in
/-- A long path skips the first candidate, or begins with some set `S` of its cells and some answers `a`. -/
theorem longPaths_cons : (longPaths valid (c :: cs) (h + 1) U x : ℝ) =
    (if ¬(valid c ∧ c.Agrees U x) then (longPaths valid cs (h + 1) U x : ℝ) else 0) +
    ∑ S ∈ c.parts, ∑ a : S → Content,
      if (valid c ∧ c.Agrees U x) ∧ c.cells ∩ U = S then (longPaths valid cs (h + 1 - #S) (U \ S) (updateFinset x S a) : ℝ)
      else 0 := by
  rw [longPaths]
  by_cases survives : valid c ∧ c.Agrees U x
  · rw [ite_eq_left survives, ite_eq_right (not_not.2 survives), zero_add]
    split_ifs with known
    · rw [Nat.cast_zero]
      exact (sum_eq_zero fun S hS => sum_eq_zero fun a _ =>
        ite_eq_right fun e => (Candidate.mem_parts.1 hS).1 (e.2 ▸ known)).symm
    · rw [sum_eq_single_of_mem (c.cells ∩ U) (Candidate.mem_parts.2 ⟨known, inter_subset_left⟩)
        fun S _ other => sum_eq_zero fun a _ => ite_eq_right fun e => other e.2.symm, Nat.cast_sum]
      exact sum_congr rfl fun a _ => (ite_eq_left ⟨survives, rfl⟩).symm
  · simp only [survives, ite_false, not_false_eq_true, ite_true, false_and, sum_const_zero, add_zero]

/-! ## Long paths for a table of records -/

variable {B Pos Tag : Type} [Fintype B] [Fintype Pos] [DecidableEq B] [DecidableEq Pos]

/-- The cells at which the pointers point. -/
def freeCells (pointer : B → Pos) : Finset (B × Pos) := univ.filter fun v => pointer v.1 = v.2

/-- At the start the fixed cells are known, and the tags say which candidates are valid. -/
def Table.longPaths (valid : (B × Pos → Tag) → Candidate (B × Pos) → Prop) (all : List (Candidate (B × Pos))) (h : ℕ)
    (z : Table B Pos Tag) : ℕ :=
  Switching.longPaths (valid z.tag) all h (freeCells fun b => (z b).1) z.content

end CircuitBounds.Switching
