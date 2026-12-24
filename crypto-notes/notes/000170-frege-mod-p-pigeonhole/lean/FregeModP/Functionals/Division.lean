import FregeModP.Functionals.PlacedDesigns
import FregeModP.Matchings.Good
/-!
# Dividing the board into blocks

The bookkeeping for Lemma 9.2. We take off one square block at a time: the first layer of the matching, with the first
unmatched row and column. What remains is divided in the same way.
-/
noncomputable section
namespace FregeModP
open Finset
variable {m n ℓ : ℕ} {μ : Finset (Cell m n)} {layer : Cell m n → ℕ} {R : Finset (Fin m)} {C : Finset (Fin n)}

/-- The matching `μ` falls into `ℓ` antidiagonal layers, numbered from zero and possibly empty. Of the unmatched rows
`R`, and of the unmatched columns `C`, more than h come before the cells of layer h. -/
structure Layered (μ : Finset (Cell m n)) (layer : Cell m n → ℕ) (ℓ : ℕ) (R : Finset (Fin m)) (C : Finset (Fin n)) :
    Prop where
  matching : IsMatching μ
  layer_lt : ∀ e ∈ μ, layer e < ℓ
  antidiagonal : ∀ e ∈ μ, ∀ x ∈ μ, layer e = layer x → ¬Precedes e x
  unmatched : ∀ e ∈ μ, e.1 ∉ R ∧ e.2 ∉ C
  rows : ∀ e ∈ μ, layer e < #{i ∈ R | i < e.1}
  columns : ∀ e ∈ μ, layer e < #{j ∈ C | j < e.2}

/-- A good matching is layered by height. If its gap is at least `b`, its layers leave `b` columns. -/
theorem Good.layered {b : ℕ} (good : Good μ) (room : b ≤ gap μ) :
    Layered μ (fun e => height μ e - 1) (n - #μ - b) (freeRows μ) (freeColumns μ) := by
  have positive (e) : 0 < height μ e := Nat.succ_pos _
  refine ⟨good.matching, fun e he => ?_, fun e he x _ same precedes => ?_,
    fun e he => ⟨fun h => mem_freeRows.1 h e he rfl, fun h => mem_freeColumns.1 h e he rfl⟩, good.rows, good.columns⟩
  · have := (good.columns e he).trans (card_filter_le ..)
    have := height_le_longestChain he
    have := good.matching.card_free
    have := positive e
    unfold gap at room
    omega
  · have := height_lt_height he precedes
    have := positive e
    omega

namespace Layered

/-- The first unmatched row and column precede the first layer. -/
theorem corner_precedes (h : Layered μ layer ℓ R C) (hR : R.Nonempty) (hC : C.Nonempty) {e : Cell m n} (he : e ∈ μ) :
    Precedes (R.min' hR, C.min' hC) e := by
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt (h.rows e he))
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (h.columns e he))
  rw [mem_filter] at hi hj
  exact ⟨(R.min'_le i hi.1).trans_lt hi.2, (C.min'_le j hj.1).trans_lt hj.2⟩

/-- The other layers do without one unmatched row and column. -/
theorem tail (h : Layered μ layer (ℓ + 1) R C) (i : Fin m) (j : Fin n) :
    Layered {e ∈ μ | ¬layer e = 0} (layer · - 1) ℓ (R.erase i) (C.erase j) where
  matching := h.matching.subset (filter_subset ..)
  layer_lt e he := by
    obtain ⟨he, later⟩ := mem_filter.1 he
    have := h.layer_lt e he
    omega
  antidiagonal e he x hx same := by
    rw [mem_filter] at he hx
    exact h.antidiagonal e he.1 x hx.1 (by omega)
  unmatched e he := (h.unmatched e (mem_filter.1 he).1).imp (mt mem_of_mem_erase) (mt mem_of_mem_erase)
  rows e he := by
    rw [mem_filter] at he
    rw [filter_erase]
    exact (Nat.pred_lt_pred he.2 (h.rows e he.1)).trans_le pred_card_le_card_erase
  columns e he := by
    rw [mem_filter] at he
    rw [filter_erase]
    exact (Nat.pred_lt_pred he.2 (h.columns e he.1)).trans_le pred_card_le_card_erase

variable {i : Fin m} {j : Fin n}

private theorem coveredBy_insert (σ : Finset (Cell m n)) :
    coveredBy (insert (i, j) σ) = subBoard {i} {j} ∪ coveredBy σ := by
  ext (_ | _) <;> simp only [mem_coveredBy, exists_mem_insert, Set.mem_union] <;> simp [eq_comm]

/-- The first block and the rest have no vertex in common, -/
theorem blocks_disjoint (h : Layered μ layer ℓ R C) (hi : i ∈ R) (hj : j ∈ C) :
    Disjoint (coveredBy (insert (i, j) {e ∈ μ | layer e = 0}))
      (subBoard (R.erase i) (C.erase j) ∪ coveredBy {e ∈ μ | ¬layer e = 0}) := by
  rw [coveredBy_insert, Set.disjoint_left]
  rintro v (corner | ⟨e, he, at_e⟩) (spare | ⟨x, hx, at_x⟩)
  · cases v <;> simp_all
  · have := h.unmatched x (mem_filter.1 hx).1
    cases v <;> simp_all
  · have := h.unmatched e (mem_filter.1 he).1
    cases v <;> simp_all
  · rw [mem_filter] at he hx
    exact hx.2 (h.matching.eq_of_cellsAt he.1 hx.1 at_e at_x ▸ he.2)

/-- and together they have all the vertices. -/
theorem blocks_cover (μ : Finset (Cell m n)) (layer : Cell m n → ℕ) (hi : i ∈ R) (hj : j ∈ C) :
    coveredBy (insert (i, j) {e ∈ μ | layer e = 0}) ∪
      (subBoard (R.erase i) (C.erase j) ∪ coveredBy {e ∈ μ | ¬layer e = 0}) = subBoard R C ∪ coveredBy μ := by
  rw [coveredBy_insert, Set.union_union_union_comm, ← coveredBy_union, filter_union_filter_not_eq]
  conv_rhs => rw [← insert_erase hi, ← insert_erase hj]
  congr 1
  ext (_ | _) <;> simp only [Set.mem_union, mem_coe, inl_mem_disjSum, inr_mem_disjSum, mem_insert, mem_singleton]

end Layered
end FregeModP
