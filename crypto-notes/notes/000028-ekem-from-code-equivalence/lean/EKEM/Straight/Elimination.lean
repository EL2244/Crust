import EKEM.Straight.Matrices

/-! # Gaussian elimination in a straight line

Each row in turn is scaled and used to clear the column of its first nonzero entry. No rows are exchanged, so the order
of the operations does not depend on the matrix. At the end the nonzero rows are those of the reduced echelon basis. -/

noncomputable section
namespace EKEM
open Complexity Finset Submodule

namespace Elimination
variable {a b : ℕ} {M : Fin a → Fin b → F} {i l : Fin a} {j : Fin b}

open Classical in
/-- The column in which row `i` begins. -/
def column (M : Fin a → Fin b → F) (i l : Fin a) : F := if h : ∃ j, Leads (M i) j then M l h.choose else 0

theorem column_eq (h : Leads (M i) j) (l : Fin a) : column M i l = M l j :=
  (dite_eq_left ⟨j, h⟩).trans (congrArg _ ((Exists.choose_spec ⟨j, h⟩).unique h))

/-- One round of the elimination. -/
def clear (M : Fin a → Fin b → F) (i l : Fin a) : Fin b → F :=
  M l + (((if l = i then 1 else 0) - column M i l) / column M i i) • M i

theorem clear_of_eq_zero (h : M i = 0) : clear M i = M := funext fun l => by simp [clear, h]

theorem clear_self (h : Leads (M i) j) : clear M i i = (M i j)⁻¹ • M i := by
  rw [clear, column_eq h, ite_eq_left rfl, sub_div, div_self h.ne_zero, sub_smul, one_smul, one_div, add_sub_cancel]

theorem span_clear (M : Fin a → Fin b → F) (i : Fin a) : span F (Set.range (clear M i)) = span F (Set.range M) := by
  by_cases zero : M i = 0
  · rw [clear_of_eq_zero zero]
  obtain ⟨j, hj⟩ := exists_leads zero
  have row (M : Fin a → Fin b → F) (l) : M l ∈ span F (Set.range M) := subset_span ⟨l, rfl⟩
  have self : M i ∈ span F (Set.range (clear M i)) := by
    simpa [clear_self hj, smul_smul, hj.ne_zero] using smul_mem _ (M i j) (row (clear M i) i)
  refine le_antisymm (span_le.2 (Set.range_subset_iff.2 fun l => ?_)) (span_le.2 (Set.range_subset_iff.2 fun l => ?_))
  · exact add_mem (row M l) (smul_mem _ _ (row M i))
  · exact (Submodule.add_mem_iff_left _ (smul_mem _ _ self)).1 (row (clear M i) l)

/-- The column in which row `i` begins is a unit vector. -/
def Cleared (M : Fin a → Fin b → F) (i : Fin a) : Prop := ∀ j, Leads (M i) j → ∀ l, M l j = if l = i then 1 else 0

theorem cleared_clear (M : Fin a → Fin b → F) (i : Fin a) : Cleared (clear M i) i := by
  by_cases zero : M i = 0
  · exact fun j h => absurd (by simp [clear, zero]) h.ne_zero
  obtain ⟨j, hj⟩ := exists_leads zero
  intro j' hj' l
  obtain rfl : j = j' := hj.unique (by simpa [Matrix.IsLeadingEntry, clear_self hj, hj.ne_zero] using hj')
  simp [clear, column_eq hj, hj.ne_zero]

theorem Cleared.clear (h : Cleared M l) (ne : i ≠ l) : Cleared (clear M i) l := by
  by_cases zero : M i = 0
  · rwa [clear_of_eq_zero zero]
  obtain ⟨j, hj⟩ := exists_leads zero
  by_cases zero' : M l = 0
  · exact fun j' h => absurd (by simp [Elimination.clear, column_eq hj, zero', ne.symm]) h.ne_zero
  obtain ⟨k, hk⟩ := exists_leads zero'
  have hik : M i k = 0 := (h k hk i).trans (ite_eq_right ne)
  have still : Leads (Elimination.clear M i l) k := by
    refine ⟨fun k' lt => ?_, by simpa [Elimination.clear, hik] using hk.ne_zero⟩
    by_cases hlj : M l j = 0
    · simp [Elimination.clear, column_eq hj, hlj, ne.symm, hk.eq_zero lt]
    · simp [Elimination.clear, hk.eq_zero lt, hj.eq_zero (lt.trans_le (hk.le hlj))]
  intro k' hk' l'
  simpa [← still.unique hk', Elimination.clear, hik] using h k hk l'

/-- The matrix after the first `m` rounds. -/
def rounds : ℕ → (Fin a → Fin b → F) → Fin a → Fin b → F
  | 0, M => M
  | m + 1, M => if h : m < a then clear (rounds m M) ⟨m, h⟩ else rounds m M

theorem rounds_spec (M : Fin a → Fin b → F) (m : ℕ) (hm : m ≤ a) :
    span F (Set.range (rounds m M)) = span F (Set.range M) ∧ ∀ i : Fin a, i.val < m → Cleared (rounds m M) i := by
  induction m with
  | zero => exact ⟨rfl, by simp⟩
  | succ m ih =>
    obtain ⟨same, cleared⟩ := ih (by omega)
    rw [rounds, dite_eq_left (show m < a from hm)]
    refine ⟨(span_clear _ _).trans same, fun i lt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    exacts [(cleared i lt).clear (Fin.ne_of_val_ne lt.ne'), cleared_clear _ _]

theorem mem_pivots_of_cleared (h : ∀ i, Cleared M i) (hj : j ∈ pivots (span F (Set.range M))) : ∃ i, Leads (M i) j := by
  obtain ⟨c, hc, leads⟩ := mem_pivots.1 hj
  obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun F).1 hc
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero
    ((Finset.sum_apply j univ fun i => x i • M i).symm.trans_ne leads.ne_zero)
  have hi : x i ≠ 0 ∧ M i j ≠ 0 := by simpa using hi
  obtain ⟨k, hk⟩ := exists_leads (c := M i) fun zero => hi.2 (congrFun zero j)
  exact ⟨i, le_antisymm (hk.le hi.2) (leads.le (by simpa [Finset.sum_apply, h i k hk] using hi.1)) ▸ hk⟩

theorem echelonRow_of_cleared (h : ∀ i, Cleared M i) (hj : Leads (M i) j) :
    echelonRow (span F (Set.range M)) j = M i := by
  refine echelonRow_eq (subset_span ⟨i, rfl⟩) fun k hk => ?_
  obtain ⟨l, hl⟩ := mem_pivots_of_cleared h hk
  split_ifs with eq
  · simpa [eq] using h i j hj i
  · exact (h l k hl i).trans (ite_eq_right fun same : i = l => eq ((same ▸ hl).unique hj))

end Elimination

open Elimination
variable {α : Type} [Bits α] {s a b : ℕ}

theorem Straight.leads {v : α → Fin b → F} (hv : Straight v s) :
    Straight (fun x => Leads (v x)) (s + (22 * b + 192)) := by
  have before := ((free fun v : Fin b → F => v).map (· = 0)).all_before
  have := before.bind ((free fun (r : (Fin b → F) × (Fin (b + 1) → Prop)) (j : Fin b) => (r.1 j, r.2 j.castSucc)).map
    fun r => r.2 ∧ r.1 ≠ 0)
  exact (this.comp hv).mono (by simp only [len_prod, len_F, len_prop, Fintype.card_fin]; omega)

theorem straight_clear {M : α → Fin a → Fin b → F} (input : Straight M 0) (i : Fin a) :
    Straight (fun x => clear (M x) i) (30 * (a + 1) * (b + 1) + 2 ^ 22) := by
  have pivotColumn : Straight (fun x => column (M x) i) (0 + (0 + (22 * b + 192)) + a * (6 * (b + 1))) :=
    (input.pair (input.then_free (· i)).leads).stage fun _ marked => .vector fun l =>
      ((marked.then_free (·.2)).select (marked.then_free (·.1 l)) (f := fun x => column (M x) i l)
        (fun _ _ _ => Matrix.IsLeadingEntry.unique) (fun _ _ h => column_eq h l)
        fun M h j => by rw [column, dite_eq_right (not_exists.2 h), bit_zero_F]).mono (by rw [len_F]; omega)
  have factors := (pivotColumn.then_free fun c (l : Fin a) => ((if l = i then 1 else 0 : F), c l, c i)).map
    fun r => (r.1 - r.2.1) / r.2.2
  refine ((input.addOuter factors (input.then_free (· i))).congr fun M => funext fun l => by rw [clear]).mono ?_
  simp only [len_prod, len_F, Fintype.card_fin, Nat.reduceAdd]
  linarith [b.zero_le]

/-- The cost of bringing an `a × b` matrix to reduced echelon form, about `30 a² b`. -/
def eliminationCost (a b : ℕ) : ℕ := a * (30 * (a + 3) * (b + 1) + 2 ^ 23) + 6 * b * (b + 2 ^ 17)

theorem Straight.echelon {M : α → Fin a → Fin b → F} (hM : Straight M s) (ha : a < 2 ^ 16) :
    Straight (fun x => echelonRow (span F (Set.range (M x)))) (s + eliminationCost a b) := by
  have all := loop (α := Fin a → Fin b → F) rounds (fun m r => if h : m < a then clear r.2 ⟨m, h⟩ else r.2) a
    (free fun M => M) (fun m h => (straight_clear (free (Prod.snd (α := Fin a → Fin b → F))) ⟨m, h⟩).congr
      (by simp [h]))
    fun _ _ _ => rfl
  let Done := {M : Fin a → Fin b → F // ∀ i, Cleared M i}
  let _ : Bits Done := .comap Subtype.val
  have val : Straight (fun M : Done => M.1) 0 := .free _ fun j => bit_mem_inputs (α := Done) j
  have done : Straight (fun M => (⟨rounds a M, fun i => (rounds_spec M a le_rfl).2 i i.2⟩ : Done)) _ := all
  have sort : Straight (fun M : Done => echelonRow (span F (Set.range M.1))) _ :=
    ((vector fun i => (val.then_free (· i)).leads).then_free fun p j i => p i j).selectMany val ha 0
      (fun M j i l hi hl => by_contra fun ne => hi.ne_zero ((M.2 l j hl i).trans (ite_eq_right ne)))
      (fun M _ _ => echelonRow_of_cleared M.2)
      fun M j h => echelonRow_of_notMem fun hj => not_exists.2 h (mem_pivots_of_cleared M.2 hj)
  refine (((sort.comp done).comp hM).congr fun x => congrArg _ (rounds_spec _ a le_rfl).1).mono ?_
  simp only [len_fun, len_F, Fintype.card_fin, eliminationCost]
  linarith [a.zero_le, b.zero_le, (a * b).zero_le]

end EKEM
