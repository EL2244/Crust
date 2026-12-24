import FregeModP.Counting.RobinsonSchensted.GrowthDiagrams
import FregeModP.Matchings.Good
/-!
# The matching of a growth diagram

If all labels start at zero, the marked cells form a matching, and every matching arises in this way. The label 0
records its unmatched rows and columns, and the label 1 its longest chains.
-/
namespace FregeModP.RobinsonSchensted.Diagram
open Finset
variable {m n i j : ℕ} {D : Diagram m n}

/-- The marked cells. -/
def cells (D : Diagram m n) : Finset (Cell m n) := {e | D.Marked e.1 e.2}

theorem mem_cells {e : Cell m n} : e ∈ D.cells ↔ D.Marked e.1 e.2 := mem_filter.trans (and_iff_right (mem_univ e))

theorem forall_mem_cells {P : ℕ → ℕ → Prop} : (∀ e ∈ D.cells, P e.1 e.2) ↔ ∀ i < m, ∀ j < n, D.Marked i j → P i j := by
  simp only [mem_cells, Prod.forall, Fin.forall_iff]

/-- Every matching has a diagram: let two zeros grow exactly where they meet in one of its cells. -/
theorem exists_of_isMatching {μ : Finset (Cell m n)} (hμ : IsMatching μ) :
    ∃ D : Diagram m n, D.Blank ∧ D.cells = μ := by
  obtain ⟨D, blank, mem⟩ : ∃ D : Diagram m n, D.Blank ∧
      ∀ e, e ∈ D.cells ↔ e ∈ μ ∧ D.column e.1 e.2 = 0 ∧ D.row e.2 e.1 = 0 := by
    obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Bool, ∀ e, e ∈ μ ↔ P e.1 e.2 :=
      ⟨fun i j => ∃ (hi : i < m) (hj : j < n), (⟨i, hi⟩, ⟨j, hj⟩) ∈ μ, by simp⟩
    obtain ⟨X, Y, X₀, Y₀, stepX, stepY⟩ :=
      exists_labels (fun i j x y => if x = y ∧ (x ≠ 0 ∨ P i j) then x + 1 else x) 0 0
    refine ⟨⟨X, Y, fun _ _ => ?_⟩, by simp [Blank, X₀, Y₀], fun e => ?_⟩
    · rw [stepX, stepY, LocalRule]
      grind
    · simp only [mem_cells, Marked, stepX, hP]
      grind
  refine ⟨D, blank, ext fun e => (mem e).trans (and_iff_left_of_imp fun he => ?_)⟩
  -- No other marked cell shares a row or a column with `e`, so both labels arrive there as zeros.
  have alone (e' : Cell m n) (marked : D.Marked e'.1 e'.2) := hμ e' ((mem e').1 (mem_cells.2 marked)).1 e he
  rw [blank.column_eq_zero e.1.2.le e.2.2, blank.row_eq_zero e.1.2 e.2.2.le]
  exact ⟨fun i hi marked => hi.ne (congrArg Fin.val ((alone (⟨i, by omega⟩, e.2) marked).2 rfl)),
    fun j hj marked => hj.ne (congrArg Fin.val ((alone (e.1, ⟨j, by omega⟩) marked).1 rfl))⟩

namespace Blank
variable (blank : D.Blank)
include blank

theorem isMatching : IsMatching D.cells := by
  have first {e e' : Cell m n} (he : e ∈ D.cells) (he' : e' ∈ D.cells) :
      (e.1 = e'.1 → e.2 ≤ e'.2) ∧ (e.2 = e'.2 → e.1 ≤ e'.1) := by
    rw [mem_cells] at he he'
    have row := (blank.row_eq_zero e.1.2 e.2.2.le).1 ((D.marked_transpose e.1.2 e.2.2).2 he).1
    have column := (blank.column_eq_zero e.1.2.le e.2.2).1 he.1
    exact ⟨fun same => not_lt.1 fun lt => row _ lt (same ▸ he'),
      fun same => not_lt.1 fun lt => column _ lt (same ▸ he')⟩
  intro e he e' he'
  have := first he he'
  have := first he' he
  omega

/-- The rows that end with the label 0 are the unmatched ones. -/
theorem mem_freeRows (i : Fin m) : i ∈ freeRows D.cells ↔ D.row n i = 0 := by
  rw [blank.row_eq_zero i.2 le_rfl, FregeModP.mem_freeRows]
  exact ⟨fun free j hj marked => free (i, ⟨j, hj⟩) (mem_cells.2 marked) rfl,
    fun free e he same => free e.2 e.2.2 (same ▸ mem_cells.1 he)⟩

/-- The columns that end with the label 0 are the unmatched ones. -/
theorem mem_freeColumns (j : Fin n) : j ∈ freeColumns D.cells ↔ D.column m j = 0 := by
  rw [blank.column_eq_zero le_rfl j.2, FregeModP.mem_freeColumns]
  exact ⟨fun free i hi marked => free (⟨i, hi⟩, j) (mem_cells.2 marked) rfl,
    fun free e he same => free e.1 e.1.2 (same ▸ mem_cells.1 he)⟩

/-- **Schensted's theorem.** The label 1 counts the longest chain above and to the left of a corner. -/
theorem longestChain_eq (hi : i ≤ m) (hj : j ≤ n) :
    longestChain {e ∈ D.cells | e.1.val < i ∧ e.2.val < j} = D.shape i j 1 := by
  apply le_antisymm
  · -- The count increases along a chain.
    obtain ⟨K, sub, chain, eq⟩ := exists_longestChain {e ∈ D.cells | e.1.val < i ∧ e.2.val < j}
    have mem {e} (he : e ∈ K) := mem_filter.1 (sub he)
    have increases {e e'} (he : e ∈ K) (h : Precedes e e') : D.shape e.1 e.2 1 < D.shape e'.1 e'.2 1 :=
      D.shape_one_lt (mem_cells.1 (mem he).1) h.1 h.2 e'.1.2.le e'.2.2.le
    rw [← eq, ← card_range (D.shape i j 1)]
    refine card_le_card_of_injOn (fun e => D.shape e.1 e.2 1) (fun e he => ?_) fun e he e' he' same => ?_
    · exact mem_range.2 (D.shape_one_lt (mem_cells.1 (mem he).1) (mem he).2.1 (mem he).2.2 hi hj)
    · by_contra ne
      exact (chain he he' ne).elim (fun h => (increases he h).ne same) fun h => (increases he' h).ne' same
  · -- It reaches a new value only at a marked cell, which extends the longest chain before it.
    refine grid_induction (fun i j => D.shape i j 1 ≤ longestChain {e ∈ D.cells | e.1.val < i ∧ e.2.val < j})
      (fun j hj => by simp [blank.shape_top hj]) (fun i hi => by simp [blank.shape_eq hi])
      (fun i hi j hj before right below => ?_) hi hj
    rw [D.shape_one hi hj]
    split_ifs with marked
    · obtain ⟨K, sub, chain, eq, -, ends⟩ := exists_chain_ending_at (mem_cells (e := (⟨i, hi⟩, ⟨j, hj⟩)) |>.2 marked)
      refine (Nat.succ_le_succ before).trans (eq.ge.trans (card_le_longestChain (fun e he => ?_) chain))
      exact mem_filter.2 ⟨sub he, by have := ends e he; grind⟩
    · exact max_le (right.trans (longestChain_mono (monotone_filter_right _ fun _ _ _ => by omega)))
        (below.trans (longestChain_mono (monotone_filter_right _ fun _ _ _ => by omega)))

theorem height_eq (e : Cell m n) : height D.cells e = D.shape e.1 e.2 1 + 1 :=
  congrArg (· + 1) (blank.longestChain_eq e.1.2.le e.2.2.le)

/-- **The matching is good if and only if both final words are lattice words.** -/
theorem good_iff : Good D.cells ↔ IsLatticeWord m (D.row n) ∧ IsLatticeWord n (D.column m) := by
  have rows (i : Fin m) : occurrences (D.row n) i 0 = #{k ∈ freeRows D.cells | k < i} :=
    occurrences_eq_card blank.mem_freeRows i.2.le
  have columns (j : Fin n) : occurrences (D.column m) j 0 = #{k ∈ freeColumns D.cells | k < j} :=
    occurrences_eq_card blank.mem_freeColumns j.2.le
  rw [blank.isLatticeWord_row, blank.isLatticeWord_column, ← forall_mem_cells, ← forall_mem_cells]
  simp only [rows, columns, Nat.lt_iff_add_one_le, ← blank.height_eq]
  exact ⟨fun good => ⟨good.rows, good.columns⟩, fun h => ⟨blank.isMatching, h.1, h.2⟩⟩

/-- **The gap is the number of columns that end with the label 0, minus the number that end with 1.** -/
theorem gap_eq : gap D.cells = occurrences (D.column m) n 0 - occurrences (D.column m) n 1 := by
  have zeros : occurrences (D.column m) n 0 = n - #D.cells := by
    rw [occurrences_eq_card blank.mem_freeColumns le_rfl, filter_true_of_mem fun j _ => j.2]
    exact Nat.eq_sub_of_add_eq blank.isMatching.card_free.2
  have ones : occurrences (D.column m) n 1 = longestChain D.cells := by
    rw [← blank.shape_eq le_rfl one_ne_zero, ← blank.longestChain_eq le_rfl le_rfl,
      filter_true_of_mem fun e _ => ⟨e.1.2, e.2.2⟩]
  rw [zeros, ones, gap]

end Blank
end FregeModP.RobinsonSchensted.Diagram
