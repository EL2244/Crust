import Mathlib

/-! # Consecutive accesses to a cell -/

namespace RamLinearTime

/-- The steps `i < j` access the same cell, and no step between them does. Here step `i` accesses `cell i`. -/
def Link (cell : ℕ → ℕ) (i j : ℕ) : Prop := i < j ∧ cell j = cell i ∧ ∀ k, i < k → k < j → cell k ≠ cell i

variable {cell : ℕ → ℕ} {i i' j j' : ℕ}

theorem Link.right_unique (h : Link cell i j) (h' : Link cell i j') : j = j' := by grind [Link]

theorem Link.left_unique (h : Link cell i j) (h' : Link cell i' j) : i = i' := by grind [Link]

/-- Unless a step is the first to access its cell, it ends a link. -/
theorem exists_link (lt : i < j) (same : cell i = cell j) : ∃ i', i ≤ i' ∧ Link cell i' j := by
  obtain ⟨i', mem, last⟩ := ((Finset.range j).filter (cell · = cell j)).exists_max_image id ⟨i, by simp [lt, same]⟩
  simp only [Finset.mem_filter, Finset.mem_range, id] at mem last
  exact ⟨i', last i ⟨lt, same⟩, mem.1, mem.2.symm, fun k after before eq => (last k ⟨before, eq.trans mem.2⟩).not_gt after⟩

end RamLinearTime
