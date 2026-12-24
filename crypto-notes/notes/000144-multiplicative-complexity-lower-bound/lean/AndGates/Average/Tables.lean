import AndGates.Average.Cells

/-!
# Tables and blocks (Section 5.5)

A table has a row for each shift `y`. Its entry in row `y` and column `t`, if there is one, stands for the input `y + t`.
Rows that are about equally full are grouped into blocks. Few entries are left over, so a sum over a table can be
estimated one block at a time.
-/

noncomputable section

namespace AndGates.Average

open Finset

/-- A table with `2 ^ (r + s)` columns, whose rows are made of cells of dimension `r`. -/
structure Table (q r s : ℕ) where
  columns : Finset (Vec q)
  /-- The columns in which the row `y` has an entry. -/
  row : Vec q → Finset (Vec q)
  /-- The directions of the cell in row `y` that contains the column `t`. -/
  dir : (y t : Vec q) → Submodule 𝔽₂ (Vec q)
  card_columns : #columns = 2 ^ (r + s)
  row_subset : ∀ y, row y ⊆ columns
  tiled : ∀ y, Tiled r (dir y) (row y)

/-- Items of weight at most `c` can be packed into groups of weight between `c` and `2 c`, with less than `c` left over. So
if no such group has a positive value, and no item is worth more than its weight, the total value is at most `c`. -/
theorem sum_le_of_groups {ι : Type} {weight : ι → ℕ} {value : ι → ℝ} {c : ℕ} (pos : 0 < c) (light : ∀ y, weight y ≤ c)
    (cheap : ∀ y, value y ≤ weight y) (S : Finset ι)
    (groups : ∀ B ⊆ S, c ≤ ∑ y ∈ B, weight y → ∑ y ∈ B, weight y ≤ 2 * c → ∑ y ∈ B, value y ≤ 0) :
    ∑ y ∈ S, value y ≤ c := by
  classical
  have pack (S : Finset ι) (heavy : c ≤ ∑ y ∈ S, weight y) : ∃ B ⊆ S, c ≤ ∑ y ∈ B, weight y ∧ ∑ y ∈ B, weight y ≤ 2 * c := by
    induction S using Finset.cons_induction with
    | empty => exact ⟨∅, subset_rfl, heavy, by simp⟩
    | cons y S hy ih =>
      by_cases h : c ≤ ∑ y ∈ S, weight y
      · exact (ih h).imp fun B hB => ⟨hB.1.trans (subset_cons hy), hB.2⟩
      · exact ⟨_, subset_rfl, heavy, by have := light y; rw [sum_cons]; omega⟩
  induction S using Finset.strongInduction with | _ S ih =>
  obtain small | heavy := le_total (∑ y ∈ S, weight y) c
  · exact (sum_le_sum fun y _ => cheap y).trans (by exact_mod_cast small)
  obtain ⟨B, sub, lower, upper⟩ := pack S heavy
  have rest := ih (S \ B) (sdiff_ssubset sub (nonempty_of_sum_ne_zero (f := weight) (by omega)))
    fun B' sub' => groups B' (sub'.trans sdiff_subset)
  linarith [sum_sdiff (f := value) sub, groups B sub lower upper]

namespace Table

variable {q r s ξ i : ℕ} (T : Table q r s) {B : Finset (Vec q)}

/-- The number of entries in the rows `B`. -/
def size (B : Finset (Vec q)) : ℕ := ∑ y ∈ B, #(T.row y)

/-- The density of the row `y` is greater than `2^(-i-1)` and at most `2^(-i)`. -/
def HasLevel (i : ℕ) (y : Vec q) : Prop := 2 ^ (r + s) < #(T.row y) * 2 ^ (i + 1) ∧ #(T.row y) * 2 ^ i ≤ 2 ^ (r + s)

/-- **Definition 5.8.** A block is a set of rows of one level, with total density between `2 ^ ξ` and twice that.
The paper's upper limit is `2 ^ ξ + 1`, but it uses only this one. -/
structure IsBlock (ξ i : ℕ) (B : Finset (Vec q)) : Prop where
  level_le : i ≤ s
  level : ∀ y ∈ B, T.HasLevel i y
  large : 2 ^ (ξ + (r + s)) ≤ T.size B
  small : T.size B ≤ 2 * 2 ^ (ξ + (r + s))

theorem card_row_le (y : Vec q) : #(T.row y) ≤ 2 ^ (r + s) := T.card_columns ▸ card_le_card (T.row_subset y)

/-- A row that is not empty contains a cell, so its level is at most `s`. -/
theorem exists_level (y : Vec q) (h : (T.row y).Nonempty) : ∃ i ≤ s, T.HasLevel i y := by
  obtain ⟨t, ht⟩ := h
  have full : 2 ^ r ≤ #(T.row y) := by
    have : cell t (T.dir y t) ⊆ T.row y := fun t' h =>
      Complexity.add_add_cancel_left t t' ▸ ((T.tiled y).slide t ht _ (mem_cell.1 h)).1
    simpa only [card_cell, (T.tiled y).finrank_eq t ht] using card_le_card this
  by_contra! none
  have sparse (i) (hi : i ≤ s + 1) : #(T.row y) * 2 ^ i ≤ 2 ^ (r + s) := by
    induction i with
    | zero => simpa using T.card_row_le y
    | succ i ih => exact not_lt.1 fun h => none i (by omega) ⟨h, ih (by omega)⟩
  have := (Nat.mul_le_mul_right _ full).trans (sparse _ le_rfl)
  rw [← pow_add, Nat.pow_le_pow_iff_right one_lt_two] at this
  omega

variable {T} in
theorem IsBlock.card_lt (h : T.IsBlock ξ i B) : #B < 2 ^ (ξ + i + 2) := by
  have nonempty : B.Nonempty := nonempty_of_sum_ne_zero ((Nat.two_pow_pos _).trans_le h.large).ne'
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (r + s)) ?_
  calc #B * 2 ^ (r + s) < T.size B * 2 ^ (i + 1) := by
        simpa [size, sum_mul] using sum_lt_sum_of_nonempty nonempty fun y hy => (h.level y hy).1
    _ ≤ 2 * 2 ^ (ξ + (r + s)) * 2 ^ (i + 1) := Nat.mul_le_mul_right _ h.small
    _ = _ := by ring

/-- The first half of **Lemma 5.9**. At each of the `s + 1` levels, the rows outside the blocks have total density less
than `2 ^ ξ`. So a function that is at most 1, and whose sum over each block is at most 0, has a small sum over the table. -/
theorem sum_le_of_blocks {φ : Vec q → Vec q → ℝ} (le_one : ∀ y t, φ y t ≤ 1)
    (blocks : ∀ i B, T.IsBlock ξ i B → ∑ y ∈ B, ∑ t ∈ T.row y, φ y t ≤ 0) :
    ∑ y, ∑ t ∈ T.row y, φ y t ≤ (s + 1) * 2 ^ (ξ + (r + s)) := by
  choose! level le hasLevel using T.exists_level
  rw [← sum_filter_of_ne (p := fun y => (T.row y).Nonempty) fun y _ => nonempty_of_sum_ne_zero,
    ← sum_fiberwise_of_maps_to (g := level) (t := range (s + 1)) fun y hy => mem_range_succ_iff.2 (le y (mem_filter.1 hy).2)]
  refine (sum_le_card_nsmul _ _ ((2 ^ (ξ + (r + s)) : ℕ) : ℝ) fun i hi => ?_).trans (by simp)
  refine sum_le_of_groups (weight := fun y => #(T.row y)) (Nat.two_pow_pos _)
    (fun y => (T.card_row_le y).trans (Nat.pow_le_pow_right two_pos (by omega)))
    (fun y => by simpa using sum_le_card_nsmul _ _ _ fun t _ => le_one y t) _
    fun B sub large small => blocks i B ⟨mem_range_succ_iff.1 hi, fun y hy => ?_, large, small⟩
  obtain ⟨mem, rfl⟩ := mem_filter.1 (sub hy)
  exact hasLevel y (mem_filter.1 mem).2

end Table

end AndGates.Average
