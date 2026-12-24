import FregeModP.Counting.Vectors
import FregeModP.Counting.RobinsonSchensted.MarkedCells
/-!
# Good matchings and tableaux (Section 10.1)

The Robinson–Schensted correspondence takes a matching to two tableaux of one shape. Write the unmatched pigeons and
the unmatched holes above them as new top rows. The results are standard exactly when the matching is good, and its gap
is the amount by which the top row of the holes overhangs the second.

The paper quotes the correspondence. Here it is constructed, by growth diagrams instead of row insertion. They treat
pigeons and holes alike, and they produce the new top rows along with the others.
-/
noncomputable section
namespace FregeModP
open Finset

namespace RobinsonSchensted
variable {m n g : ℕ} {μ μ' : Finset (Cell m n)} {P P' : StandardTableau m} {H H' : StandardTableau n}

/-- The growth diagram of `μ` ends with the tableau `P` of pigeons and the tableau `H` of holes. -/
def Corresponds (μ : Finset (Cell m n)) (P : StandardTableau m) (H : StandardTableau n) : Prop :=
  ∃ D : Diagram m n, D.Blank ∧ D.cells = μ ∧ IsWordOf (D.row n) P ∧ IsWordOf (D.column m) H

/-- Two tableaux have the same shape below the top row if their words have the same nonzero letters. -/
theorem tail_eq_iff {v w : ℕ → ℕ} (hP : IsWordOf v P) (hH : IsWordOf w H) :
    P.shape.tail = H.shape.tail ↔ ∀ a ≠ 0, occurrences v m a = occurrences w n a := by
  simp only [← hP.rowLen_eq, ← hH.rowLen_eq]
  refine ⟨fun same a ha => ?_, fun same => YoungDiagram.ext_mem fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [← YoungDiagram.rowLen_tail, ← YoungDiagram.rowLen_tail, same]
  · simp only [YoungDiagram.mem_iff, YoungDiagram.rowLen_tail, same _ c.1.succ_ne_zero]

/-! ## The correspondence is a bijection -/

/-- A good matching gives two standard tableaux with the same shape below the top row. -/
theorem exists_tableaux (good : Good μ) : ∃ P H, Corresponds μ P H ∧ P.shape.tail = H.shape.tail := by
  obtain ⟨D, blank, rfl⟩ := Diagram.exists_of_isMatching good.matching
  obtain ⟨rows, columns⟩ := blank.good_iff.1 good
  obtain ⟨P, hP⟩ := rows.exists_tableau
  obtain ⟨H, hH⟩ := columns.exists_tableau
  refine ⟨P, H, ⟨D, blank, rfl, hP, hH⟩, (tail_eq_iff hP hH).2 fun a ha => ?_⟩
  rw [← blank.shape_eq le_rfl ha, ← D.shape_transpose le_rfl le_rfl]
  exact (blank.transpose.shape_eq le_rfl ha).symm

/-- Two standard tableaux with the same shape below the top row come from a good matching. -/
theorem exists_matching (same : P.shape.tail = H.shape.tail) : ∃ μ, Corresponds μ P H ∧ Good μ := by
  obtain ⟨v, hv⟩ := exists_isWordOf P
  obtain ⟨w, hw⟩ := exists_isWordOf H
  obtain ⟨D, rows, columns⟩ := Diagram.exists_of_final m n v w
  have hP : IsWordOf (D.row n) P := fun i => (hv i).trans (rows i i.2).symm
  have hH : IsWordOf (D.column m) H := fun j => (hw j).trans (columns j j.2).symm
  have blank := D.blank_of_final hP.isLatticeWord hH.isLatticeWord ((tail_eq_iff hP hH).1 same)
  exact ⟨D.cells, ⟨D, blank, rfl, hP, hH⟩, blank.good_iff.2 ⟨hP.isLatticeWord, hH.isLatticeWord⟩⟩

theorem Corresponds.tableaux_unique (h : Corresponds μ P H) (h' : Corresponds μ P' H') : P = P' ∧ H = H' := by
  obtain ⟨D, blank, rfl, hP, hH⟩ := h
  obtain ⟨D', blank', same, hP', hH'⟩ := h'
  obtain ⟨rows, columns⟩ := blank'.final_eq blank fun i hi j hj => by
    simpa only [Diagram.mem_cells] using Finset.ext_iff.1 same (⟨i, hi⟩, ⟨j, hj⟩)
  exact ⟨hP.unique fun i => (hP' i).trans (rows i i.2), hH.unique fun j => (hH' j).trans (columns j j.2)⟩

theorem Corresponds.matching_unique (h : Corresponds μ P H) (h' : Corresponds μ' P H) : μ = μ' := by
  obtain ⟨D, -, rfl, hP, hH⟩ := h
  obtain ⟨D', -, rfl, hP', hH'⟩ := h'
  have same {i j} : i ≤ m → j < n → D.column i j = D'.column i j :=
    Diagram.column_eq_of_final (fun i hi => (hP ⟨i, hi⟩).symm.trans (hP' _))
      fun j hj => (hH ⟨j, hj⟩).symm.trans (hH' _)
  ext e
  simp only [Diagram.mem_cells, Diagram.Marked, same e.1.2.le e.2.2, same (Nat.succ_le_of_lt e.1.2) e.2.2]

/-! ## The gap -/

/-- The gap is the amount by which the top row of the tableau of holes overhangs the second. -/
theorem Corresponds.gap_eq (h : Corresponds μ P H) : gap μ = H.shape.rowLen 0 - H.shape.rowLen 1 := by
  obtain ⟨D, blank, rfl, -, hH⟩ := h
  rw [blank.gap_eq, hH.rowLen_eq, hH.rowLen_eq]

/-- The overhang is at least `g` if and only if the top row can be shortened by `g`. -/
theorem tail_mem_tails_iff (hg : g ≤ n) : H.shape.tail ∈ tails (n - g) ↔ g ≤ H.shape.rowLen 0 - H.shape.rowLen 1 := by
  have size := H.card_shape ▸ H.shape.card_tail_add_rowLen
  simp only [tails, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨T, same⟩
    have size' := T.shape.card_tail_add_rowLen
    have second := T.shape.rowLen_anti 0 1 zero_le_one
    rw [same, T.card_shape] at size'
    rw [← YoungDiagram.rowLen_tail, same, YoungDiagram.rowLen_tail, zero_add] at second
    omega
  · intro overhang
    let short := H.shape.erase (0, H.shape.rowLen 0 - g)
    have mem (c : ℕ × ℕ) : c ∈ short ↔ c.2 < H.shape.rowLen c.1 ∧ c.2 < H.shape.rowLen 0 - g :=
      mem_filter.trans (and_congr YoungDiagram.mem_iff (by simp only [Prod.le_def]; omega))
    have top : short.rowLen 0 = H.shape.rowLen 0 - g := YoungDiagram.rowLen_eq fun j => by simp only [mem]; omega
    have tail : short.tail = H.shape.tail := YoungDiagram.ext_mem fun c => by
      have := H.shape.rowLen_anti 0 1 zero_le_one
      have := H.shape.rowLen_anti _ _ (Nat.le_add_left 1 c.1)
      rw [YoungDiagram.mem_tail, YoungDiagram.mem_tail, mem, YoungDiagram.mem_iff]
      dsimp only
      omega
    obtain ⟨T, hT⟩ := StandardTableau.exists_shape_eq (μ := short) (n := n - g)
      (by rw [← short.card_tail_add_rowLen, top, tail]; omega)
    exact ⟨T, hT ▸ tail⟩

/-- The good matchings with gap at least `g` are as many as the pairs of standard tableaux whose shapes below the top
row are equal and occur with `n - g` entries. -/
theorem card_eq_card_pairs (hg : g ≤ n) :
    #(goodMatchings m n g) = #{T : StandardTableau m × StandardTableau n |
      T.1.shape.tail = T.2.shape.tail ∧ T.2.shape.tail ∈ tails (n - g)} := by
  choose P H corresponds same using fun μ (h : μ ∈ goodMatchings m n g) => exists_tableaux (mem_goodMatchings.1 h).1
  simp only [tail_mem_tails_iff hg]
  refine card_bij (fun μ h => (P μ h, H μ h)) (fun μ h => ?_) (fun μ h μ' h' eq => ?_) fun T hT => ?_
  · exact mem_filter.2 ⟨mem_univ _, same μ h, (corresponds μ h).gap_eq ▸ (mem_goodMatchings.1 h).2⟩
  · obtain ⟨eqP, eqH⟩ := Prod.mk.inj eq
    exact (corresponds μ h).matching_unique (eqP ▸ eqH ▸ corresponds μ' h')
  · obtain ⟨-, tails, overhang⟩ := mem_filter.1 hT
    obtain ⟨μ, hμ, good⟩ := exists_matching tails
    have h : μ ∈ goodMatchings m n g := mem_goodMatchings.2 ⟨good, hμ.gap_eq ▸ overhang⟩
    exact ⟨μ, h, Prod.ext_iff.2 ((corresponds μ h).tableaux_unique hμ)⟩

end RobinsonSchensted

/-- **Lemma 10.1.** The number of good matchings with gap at least `g` is the inner product of F_m and F_n on the
support of F_(n-g). -/
theorem card_goodMatchings {m n g : ℕ} (hg : g ≤ n) :
    #(goodMatchings m n g) = ∑ η ∈ tails (n - g), tailCount m η * tailCount n η := by
  rw [RobinsonSchensted.card_eq_card_pairs hg,
    card_eq_sum_card_fiberwise (f := fun T => T.2.shape.tail) (t := tails (n - g)) fun T hT => (mem_filter.1 hT).2.2]
  refine sum_congr rfl fun η hη => ?_
  rw [tailCount, tailCount, ← card_product]
  congr 1
  ext T
  simp only [mem_filter, mem_product, mem_univ, true_and]
  grind

end FregeModP
