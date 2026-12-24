import FregeModP.Counting.Vectors
/-!
# Tableaux with given entries in the top row

Two operations compare the numbers of such tableaux: exchanging consecutive entries, and removing the largest.
Entries are counted from zero.
-/
noncomputable section
namespace FregeModP.Overlap
open Finset YoungDiagram
variable {n : ℕ} {η : YoungDiagram} {A : Finset ℕ}

/-- The entries of the top row. -/
def topRow (T : StandardTableau n) : Finset ℕ := ({i | (T.cell i).1 = 0} : Finset (Fin n)).image Fin.val

/-- The number of tableaux with `n` entries that have the entries `A` in the top row and the shape `η` below it. -/
def topCount (n : ℕ) (η : YoungDiagram) (A : Finset ℕ) : ℕ :=
  #{T : StandardTableau n | T.shape.tail = η ∧ A ⊆ topRow T}

theorem mem_topRow {T : StandardTableau n} (i : Fin n) : i.val ∈ topRow T ↔ (T.cell i).1 = 0 := by
  simp [topRow, Fin.val_inj]

/-! ## Exchanging consecutive entries -/

section Exchange
variable {i j : Fin n} (next : i.val + 1 = j)

/-- Exchange the consecutive entries `i` and `j`, unless they lie in the same row or column. -/
def exchange (T : StandardTableau n) : StandardTableau n :=
  if h : T.cell i ≤ T.cell j then T else T.swap i j next h

theorem exchange_involutive : Function.Involutive (exchange next) := by
  intro T
  by_cases h : T.cell i ≤ T.cell j
  · simp [exchange, h]
  · have h' : ¬T.cell j ≤ T.cell i := fun le => by have := T.le_of_cell_le le; omega
    exact StandardTableau.ext (funext fun k => by simp [exchange, h, h'])

/-- If `j` was in the top row, then `i` is there after the exchange. -/
theorem mem_topRow_exchange {T : StandardTableau n} (top : j.val ∈ topRow T) : i.val ∈ topRow (exchange next T) := by
  rw [mem_topRow] at top ⊢
  unfold exchange
  split_ifs with h
  · exact Nat.le_zero.1 (top ▸ h.1)
  · simpa using top

/-- The other entries stay where they are. -/
theorem mem_topRow_exchange_of_ne {T : StandardTableau n} {k : ℕ} (top : k ∈ topRow T) (hi : k ≠ i) (hj : k ≠ j) :
    k ∈ topRow (exchange next T) := by
  obtain ⟨k, -, rfl⟩ := mem_image.1 top
  rw [mem_topRow] at top ⊢
  unfold exchange
  split_ifs
  · exact top
  · simpa [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hi) (Fin.ne_of_val_ne hj)] using top

end Exchange

/-- The entry `i` lies in the top row at least as often as `i + 1`, whichever other entries have to be there. -/
theorem topCount_succ_le {i : ℕ} (hi : i ∉ A) (hi' : i + 1 ∉ A) (lt : i + 1 < n) :
    topCount n η (insert (i + 1) A) ≤ topCount n η (insert i A) := by
  have next : (⟨i, by omega⟩ : Fin n).val + 1 = (⟨i + 1, lt⟩ : Fin n) := rfl
  refine card_le_card_of_injOn (exchange next) (fun T hT => ?_) (exchange_involutive next).injective.injOn
  obtain ⟨-, tail, top⟩ := mem_filter.1 hT
  rw [insert_subset_iff] at top
  refine mem_filter.2 ⟨mem_univ _, ?_, insert_subset (mem_topRow_exchange next top.1) fun k hk => ?_⟩
  · unfold exchange
    split_ifs <;> simpa using tail
  · exact mem_topRow_exchange_of_ne next (top.2 hk) (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hi')

/-! ## Removing the largest entry -/

theorem subset_topRow_init (T : StandardTableau (n + 1)) (hA : ∀ i ∈ A, i < n) :
    A ⊆ topRow T.init ↔ A ⊆ topRow T :=
  forall₂_congr fun i hi => (mem_topRow ⟨i, hA i hi⟩).trans (mem_topRow (T := T) (Fin.castSucc ⟨i, hA i hi⟩)).symm

theorem tail_init {T : StandardTableau (n + 1)} (top : T.last.1 = 0) : T.init.shape.tail = T.shape.tail := by
  refine ext_mem fun c => ?_
  rw [mem_tail, mem_tail, T.shape_init, YoungDiagram.mem_erase T.last_mem_corners]
  exact and_iff_left fun h => by simp [← h] at top

/-- There is exactly one way to add a new largest entry to the top row. -/
theorem existsUnique_init_eq (S : StandardTableau n) : ∃! T : StandardTableau (n + 1), T.last.1 = 0 ∧ T.init = S := by
  let c := (0, S.shape.rowLen 0)
  let μ := S.shape ⊔ rectangle 1 (S.shape.rowLen 0 + 1)
  have mem (d : ℕ × ℕ) : d ∈ μ ↔ d.2 < S.shape.rowLen d.1 ∨ d.1 < 1 ∧ d.2 < S.shape.rowLen 0 + 1 := by
    rw [YoungDiagram.mem_sup, mem_rectangle, YoungDiagram.mem_iff]
  have corner : c ∈ μ.corners := by
    have := S.shape.rowLen_anti 0 1 zero_le_one
    simp only [mem_corners, mem, c, zero_add]
    omega
  have shape : S.shape = μ.erase c := ext_mem fun ⟨i, j⟩ => by
    rw [YoungDiagram.mem_erase corner, mem, mem_iff_lt_rowLen]
    grind
  obtain ⟨T, -, last, init⟩ := StandardTableau.exists_init_eq corner S shape
  refine ⟨T, ⟨by rw [last], init⟩, fun T' ⟨top, init'⟩ => StandardTableau.ext_init_last (init'.trans init.symm) ?_⟩
  have column : S.shape.rowLen 0 = T'.last.2 := by
    rw [← init', T'.shape_init, rowLen_erase T'.last_mem_corners, ite_eq_left top.symm]
  exact last ▸ Prod.ext top column.symm

theorem topCount_insert_last (hA : ∀ i ∈ A, i < n) : topCount (n + 1) η (insert n A) = topCount n η A := by
  have mem (T : StandardTableau (n + 1)) : T.shape.tail = η ∧ insert n A ⊆ topRow T ↔
      T.last.1 = 0 ∧ T.init.shape.tail = η ∧ A ⊆ topRow T.init := by
    have last : n ∈ topRow T ↔ T.last.1 = 0 := mem_topRow (Fin.last n)
    rw [insert_subset_iff, last, subset_topRow_init T hA, and_left_comm]
    exact and_congr_right fun top => by rw [tail_init top]
  refine card_bij (fun T _ => T.init) ?_ ?_ ?_ <;> simp only [mem_filter, mem_univ, true_and, mem]
  · exact fun T hT => hT.2
  · exact fun T hT T' hT' eq => (existsUnique_init_eq T'.init).unique ⟨hT.1, eq⟩ ⟨hT'.1, rfl⟩
  · intro S hS
    obtain ⟨T, top, rfl⟩ := (existsUnique_init_eq S).exists
    exact ⟨T, ⟨top, hS⟩, rfl⟩

/-- A tableau whose last `b` entries lie in the top row is determined by its first `r` entries, which form an
arbitrary tableau. -/
theorem topCount_last (r b : ℕ) : topCount (r + b) η (Ico r (r + b)) = tailCount r η := by
  induction b with
  | zero => simp [topCount, tailCount]
  | succ b ih =>
    rw [← add_assoc, ← insert_Ico_right_eq_Ico_add_one (r.le_add_right b), ← ih]
    exact topCount_insert_last fun i hi => (mem_Ico.1 hi).2

theorem tails_subset (r b : ℕ) : tails r ⊆ tails (r + b) := by
  intro η hη
  rw [mem_tails_iff_tailCount, ← topCount_last r b] at hη
  obtain ⟨T, hT⟩ := card_ne_zero.1 hη
  exact mem_image.2 ⟨T, mem_univ T, (mem_filter.1 hT).2.1⟩

end FregeModP.Overlap
