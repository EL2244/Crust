import Shared.Algebra.Representations.Young.Defs

/-! # Young diagrams: rows, columns and corners -/

open Finset

namespace YoungDiagram

variable {μ ν : YoungDiagram} {c d : ℕ × ℕ} {i j n : ℕ}

theorem ext_mem (h : ∀ c, c ∈ μ ↔ c ∈ ν) : μ = ν := YoungDiagram.ext (Finset.ext h)

theorem le_def : μ ≤ ν ↔ ∀ c, c ∈ μ → c ∈ ν := ⟨fun h _ hc => h hc, fun h c hc => h c hc⟩

theorem mem_of_le (h : d ≤ c) (hc : c ∈ μ) : d ∈ μ := μ.isLowerSet h hc

theorem card_le_card (h : μ ≤ ν) : μ.card ≤ ν.card := Finset.card_le_card h

theorem eq_of_le_of_card_le (h : μ ≤ ν) (hc : ν.card ≤ μ.card) : μ = ν :=
  YoungDiagram.ext (eq_of_subset_of_card_le h hc)

theorem notMem_of_card_eq_zero (h : μ.card = 0) : c ∉ μ := fun hc => card_ne_zero_of_mem (s := μ.cells) hc h

/-! ## Rows and columns -/

theorem mem_iff : c ∈ μ ↔ c.2 < μ.rowLen c.1 := mem_iff_lt_rowLen

theorem rowLen_eq (h : ∀ j, (i, j) ∈ μ ↔ j < n) : μ.rowLen i = n :=
  eq_of_forall_lt_iff fun j => mem_iff_lt_rowLen.symm.trans (h j)

@[simp] theorem mem_tail : c ∈ μ.tail ↔ (c.1 + 1, c.2) ∈ μ :=
  mem_filter.trans (and_iff_right_of_imp (up_left_mem _ (Nat.le_succ _) le_rfl))

@[simp] theorem rowLen_tail (μ : YoungDiagram) (i : ℕ) : μ.tail.rowLen i = μ.rowLen (i + 1) :=
  rowLen_eq fun _ => mem_tail.trans mem_iff_lt_rowLen

theorem card_tail_add_rowLen (μ : YoungDiagram) : μ.tail.card + μ.rowLen 0 = μ.card := by
  have h : μ.tail.card = #{c ∈ μ.cells | ¬c.1 = 0} := by
    refine card_bij (fun c _ => (c.1 + 1, c.2)) (fun c hc => ?_) (fun a _ b _ h => ?_) ?_
    · exact mem_filter.2 ⟨mem_tail.1 hc, Nat.succ_ne_zero _⟩
    · simpa [Prod.ext_iff] using h
    · rintro ⟨_ | i, j⟩ h
      · simp at h
      · exact ⟨(i, j), mem_tail.2 (mem_filter.1 h).1, rfl⟩
  rw [h, add_comm, rowLen_eq_card]
  exact card_filter_add_card_filter_not _

/-- A diagram contains the rectangle that any of its cells spans. -/
theorem succ_mul_succ_le_card (h : c ∈ μ) : (c.1 + 1) * (c.2 + 1) ≤ μ.card := by
  rw [← card_range (c.1 + 1), ← card_range (c.2 + 1), ← card_product]
  refine Finset.card_le_card fun d hd => mem_of_le ?_ h
  simpa [Prod.le_def, Nat.lt_succ_iff] using hd

theorem add_lt_card (h : c ∈ μ) : c.1 + c.2 < μ.card := by nlinarith [succ_mul_succ_le_card h, Nat.zero_le (c.1 * c.2)]

/-! ## The partitions of a number -/

theorem finite_setOf_card_eq (n : ℕ) : {μ : YoungDiagram | μ.card = n}.Finite := by
  refine ((range n ×ˢ range n).powerset.finite_toSet.preimage (f := cells) fun _ _ _ _ => YoungDiagram.ext).subset ?_
  rintro μ rfl
  refine mem_powerset.2 fun c hc => ?_
  have := add_lt_card hc
  simp only [mem_product, mem_range]
  omega

/-- The partitions of `n`. -/
noncomputable def ofCard (n : ℕ) : Finset YoungDiagram := (finite_setOf_card_eq n).toFinset

@[simp] theorem mem_ofCard : μ ∈ ofCard n ↔ μ.card = n := Set.Finite.mem_toFinset _

/-- The diagram with `a` rows of length `b`. -/
def rectangle (a b : ℕ) : YoungDiagram where
  cells := range a ×ˢ range b
  isLowerSet c d h hc := by
    simp only [mem_coe, mem_product, mem_range] at hc ⊢
    exact ⟨h.1.trans_lt hc.1, h.2.trans_lt hc.2⟩

@[simp] theorem mem_rectangle : c ∈ rectangle i j ↔ c.1 < i ∧ c.2 < j := by
  simp [← mem_cells, rectangle]

@[simp] theorem card_rectangle : (rectangle i j).card = i * j := by simp [YoungDiagram.card, rectangle]

/-! ## Corners -/

/-- The corners of a diagram: the cells that can be removed from it. -/
def corners (μ : YoungDiagram) : Finset (ℕ × ℕ) := {c ∈ μ.cells | (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ}

/-- The diagram without the cell `c`, and without what lies below it and to its right. -/
def erase (μ : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram where
  cells := {d ∈ μ.cells | ¬c ≤ d}
  isLowerSet _ _ h ha := mem_filter.2 ⟨μ.isLowerSet h (mem_filter.1 ha).1, fun hc => (mem_filter.1 ha).2 (hc.trans h)⟩

theorem mem_corners : c ∈ μ.corners ↔ c ∈ μ ∧ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ := mem_filter

theorem mem_corners_iff_rowLen : c ∈ μ.corners ↔ μ.rowLen c.1 = c.2 + 1 ∧ μ.rowLen (c.1 + 1) ≤ c.2 := by
  simp only [mem_corners, mem_iff]
  omega

theorem mem_corners_iff_maximal : c ∈ μ.corners ↔ c ∈ μ ∧ ∀ d, d ∈ μ → c ≤ d → d = c := by
  refine mem_corners.trans (and_congr_right fun _ => ⟨fun h d hd hcd => ?_, fun h => ⟨fun hd => ?_, fun hd => ?_⟩⟩)
  · exact Prod.ext (le_antisymm (not_lt.1 fun hlt => h.1 (up_left_mem _ hlt hcd.2 hd)) hcd.1)
      (le_antisymm (not_lt.1 fun hlt => h.2 (up_left_mem _ hcd.1 hlt hd)) hcd.2)
  · simpa [Prod.ext_iff] using h _ hd ⟨Nat.le_succ _, le_rfl⟩
  · simpa [Prod.ext_iff] using h _ hd ⟨le_rfl, Nat.le_succ _⟩

theorem mem_of_mem_corners (h : c ∈ μ.corners) : c ∈ μ := (mem_corners.1 h).1

theorem colLen_of_mem_corners (h : c ∈ μ.corners) : μ.colLen c.2 = c.1 + 1 := by
  have h₁ := mem_iff_lt_colLen.1 (mem_corners.1 h).1
  have h₂ := mt mem_iff_lt_colLen.2 (mem_corners.1 h).2.1
  omega

theorem exists_le_mem_corners (h : c ∈ μ) : ∃ d ∈ μ.corners, c ≤ d := by
  obtain ⟨d, hd, hmax⟩ := exists_max_image {d ∈ μ.cells | c ≤ d} (fun d => d.1 + d.2) ⟨c, mem_filter.2 ⟨h, le_rfl⟩⟩
  obtain ⟨hd, hcd⟩ := mem_filter.1 hd
  refine ⟨d, mem_corners_iff_maximal.2 ⟨hd, fun e he hde => ?_⟩, hcd⟩
  have := hmax e (mem_filter.2 ⟨he, hcd.trans hde⟩)
  obtain ⟨h₁, h₂⟩ := hde
  ext <;> omega

theorem erase_le (μ : YoungDiagram) (c : ℕ × ℕ) : μ.erase c ≤ μ := filter_subset _ _

theorem mem_erase (h : c ∈ μ.corners) : d ∈ μ.erase c ↔ d ∈ μ ∧ d ≠ c :=
  mem_filter.trans (and_congr_right fun hd => not_congr ⟨(mem_corners_iff_maximal.1 h).2 d hd, Eq.ge⟩)

theorem cells_erase (h : c ∈ μ.corners) : (μ.erase c).cells = μ.cells.erase c := by
  ext d
  rw [mem_cells, mem_erase h, Finset.mem_erase, and_comm, mem_cells]

theorem card_erase_add_one (h : c ∈ μ.corners) : (μ.erase c).card + 1 = μ.card := by
  rw [YoungDiagram.card, cells_erase h]
  exact Finset.card_erase_add_one (mem_of_mem_corners h)

theorem rowLen_erase (h : c ∈ μ.corners) (i : ℕ) : (μ.erase c).rowLen i = if i = c.1 then c.2 else μ.rowLen i := by
  refine rowLen_eq fun j => ?_
  have := (mem_corners_iff_rowLen.1 h).1
  rw [mem_erase h, mem_iff_lt_rowLen, Ne, Prod.ext_iff]
  split_ifs with hi
  · subst hi; simp only [true_and]; omega
  · simp [hi]

theorem erase_injOn (μ : YoungDiagram) : Set.InjOn μ.erase μ.corners := fun c hc d hd h => by
  by_contra hne
  exact ((mem_erase hc).1 (h ▸ (mem_erase hd).2 ⟨mem_of_mem_corners hc, hne⟩)).2 rfl

/-- The diagrams inside `μ` with one cell fewer arise by removing a corner. -/
theorem exists_eq_erase (h : ν ≤ μ) (hc : ν.card + 1 = μ.card) : ∃ c ∈ μ.corners, μ.erase c = ν := by
  obtain ⟨d, hd, hdν⟩ := exists_mem_notMem_of_card_lt_card (s := ν.cells) (t := μ.cells) (Nat.lt_of_succ_le hc.le)
  obtain ⟨c, hcμ, hdc⟩ := exists_le_mem_corners hd
  refine ⟨c, hcμ, (eq_of_le_of_card_le (le_def.2 fun e he => (mem_erase hcμ).2 ⟨h he, ?_⟩) ?_).symm⟩
  · rintro rfl
    exact hdν (mem_of_le hdc he)
  · have := card_erase_add_one hcμ
    omega

end YoungDiagram
