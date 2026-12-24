import RelationGap.Background.Homology.Cells
import RelationGap.Background.FundamentalGroup.Spelling
import RelationGap.Background.Groups.ExponentSums

/-!
# Computing with cellular chains

Three textbook facts. A skeleton has no homology above its dimension. The boundary of a 2-cell is given by the exponent
sums of the word that it spells. Cells whose boundaries are cells of one dimension less cancel against them.
-/

noncomputable section

open Set Finsupp

namespace RelationGap

variable {X S J J' : Type} [TopologicalSpace X] {n : ℕ} {A B C : Set X}

theorem Attachment.reindex {Φ : J → C(Disc n, X)} (h : Attachment A B Φ) (e : J' ≃ J) :
    Attachment A B fun j => Φ (e j) where
  mem_iff := h.mem_iff.trans (or_congr_right e.surjective.exists)
  cell_mem_iff := h.cell_mem_iff
  injective hx he := (h.injective hx he).imp_left fun h => e.injective h
  openIn hA hΦ := h.openIn hA (e.surjective.forall.2 hΦ)

/-- A space made of cells of dimension at most `n` has no homology in degrees above `n`. -/
theorem homologyVanishes_of_attachments {B : ℕ → Set X} {J : ℕ → Type} {Φ : ∀ n, J n → C(Disc n, X)} (h₀ : B 0 = ∅)
    (h : ∀ n, Attachment (B n) (B (n + 1)) (Φ n)) {k : ℕ} (hk : n < k) : HomologyVanishes (B (n + 1)) ∅ k := by
  induction n with
  | zero => exact h₀ ▸ (h 0).homologyVanishes hk.ne'
  | succ n ih => exact ((h _).homologyVanishes hk.ne').trans (ih (by omega)) (empty_subset _) (h _).subset

/-! ## The boundary of a 2-cell -/

namespace Disc

/-- The 1-disc as a chain. -/
def interval : Chain (Disc 1) 1 := single (along (.id _)) 1

/-- The 2-disc as a chain: the cone from a corner on its four sides. -/
def square : Chain (Disc 2) 2 := ∑ i, single (triangle (.id _) (corner 0) (corner i) (corner (i + 1))) 1

theorem boundary_square : boundary square = ∑ i, single (side (.id _) i) 1 := by
  simp only [square, side, Fin.sum_univ_four, map_add, boundary_triangle, Fin.reduceAdd]
  abel

theorem square_isFundamental : IsFundamental square := isFundamental_square boundary_square

end Disc

namespace CWSpace.Spells

variable {Y : CWSpace} {r : J → FreeGroup S} (P : Y.Spells r)

theorem attachment_one : Attachment (Y.below 1) (Y.below 2) fun s => Y.map (P.oneCell s) :=
  (Y.attachment 1).reindex P.oneCell

theorem attachment_two : Attachment (Y.below 2) (Y.below 3) fun j => Y.map (P.twoCell j) :=
  (Y.attachment 2).reindex P.twoCell

/-- A combination of 1-cells, as a singular chain. -/
abbrev oneChain : (S →₀ ℤ) →ₗ[ℤ] Chain Y 1 := cellChain (fun s => Y.map (P.oneCell s)) Disc.interval

/-- In the homology of the 1-skeleton, the boundary of a 2-cell is the vector of exponent sums of its word. -/
theorem boundary_cell (j : J) :
    boundary (Chain.map (Y.map (P.twoCell j)) Disc.square) - P.oneChain (exponentSum (r j)) ∈
      relBoundaries (Y.below 2) ∅ 1 := by
  let q := (relBoundaries (Y.below 2) ∅ 1).mkQ
  -- The homology class of an edge is a cocycle, with values in an abelian group.
  have hc : IsCocycle (Y.below 2) fun σ => Multiplicative.ofAdd (q (single σ 1)) := fun σ hσ => by
    have h : q (boundary (single σ 1)) = 0 := (Submodule.Quotient.mk_eq_zero _).2
      (boundary_mem_relBoundaries (single_mem_chainsIn hσ))
    rw [← ofAdd_add]
    refine congrArg _ (sub_eq_zero.1 (Eq.trans ?_ h)).symm
    rw [boundary_single_two, map_add, map_sub]; abel
  obtain ⟨g, hg⟩ := isConj_iff.1 (P.spells hc j)
  rw [mul_inv_cancel_comm] at hg
  have h := congrArg Multiplicative.toAdd hg
  rw [toAdd_lift_eq_exponentSum] at h
  refine (Submodule.Quotient.eq _).1 (show q _ = q _ from ?_)
  rw [boundary_map, Disc.boundary_square, oneChain, cellChain, apply_linearCombination]
  simp only [Fin.sum_univ_four, map_add, Disc.interval, Chain.map_single, Function.comp_def]
  exact h

theorem boundary_cellChain (e : J' → J) (m : J' →₀ ℤ) :
    boundary (cellChain (fun j => Y.map (P.twoCell (e j))) Disc.square m) -
      P.oneChain (linearCombination ℤ (fun j => exponentSum (r (e j))) m) ∈ relBoundaries (Y.below 2) ∅ 1 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m m' h h' => simpa only [map_add, add_sub_add_comm] using add_mem h h'
  | single j k =>
    rw [cellChain, linearCombination_single, linearCombination_single, map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ k (P.boundary_cell (e j))

end CWSpace.Spells

/-! ## Cancelling cells -/

/-- Attach 2-cells to A, and then 3-cells whose boundaries are these 2-cells, one for one. The result has the same homology
as A. -/
theorem homologyVanishes_of_cancel {Φ : J → C(Disc 2, X)} {Ψ : J → C(Disc 3, X)} (hΦ : Attachment A B Φ)
    (hΨ : Attachment B C Ψ) {cube : Chain (Disc 3) 3} (hcube : IsFundamental cube)
    (h : ∀ j, boundary (Chain.map (Ψ j) cube) - Chain.map (Φ j) Disc.square ∈ relBoundaries B A 2) (k : ℕ) :
    HomologyVanishes C A k := by
  have cancel (m : J →₀ ℤ) : boundary (cellChain Ψ cube m) - cellChain Φ Disc.square m ∈ relBoundaries B A 2 := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' h h' => simpa only [map_add, add_sub_add_comm] using add_mem h h'
    | single j k =>
      simpa only [cellChain, linearCombination_single, map_smul, smul_sub] using Submodule.smul_mem _ k (h j)
  have mono (k) : relBoundaries B A k ≤ relBoundaries C A k := relBoundaries_mono hΨ.subset subset_rfl
  obtain rfl | h₂ := eq_or_ne k 2
  · -- A 2-cycle is homologous to a combination of 2-cells, and that is the boundary of a combination of 3-cells.
    intro z hz
    obtain ⟨hzC, hzA⟩ := mem_relCycles_succ.1 hz
    obtain ⟨y, hy, hzy⟩ := mem_relBoundaries.1 <|
      hΨ.homologyVanishes (by decide : 2 ≠ 3) (mem_relCycles_succ.2 ⟨hzC, chainsIn_mono hΦ.subset hzA⟩)
    obtain ⟨m, hm⟩ := hΦ.exists_cellChain Disc.square_isFundamental
      (mem_relCycles_succ.2 ⟨hzy, by simpa [boundary_boundary] using hzA⟩)
    have := add_mem (mono 2 (sub_mem hm (cancel m)))
      (boundary_mem_relBoundaries (add_mem hy (mem_relCycles_succ.1 (hΨ.cellChain_mem hcube m)).1))
    convert this using 1
    rw [map_add]; abel
  obtain rfl | h₃ := eq_or_ne k 3
  · -- A 3-cycle involves no 3-cells, because the 2-cells are independent.
    intro z hz
    obtain ⟨hzC, hzA⟩ := mem_relCycles_succ.1 hz
    obtain ⟨m, hm⟩ := hΨ.exists_cellChain hcube (mem_relCycles_succ.2 ⟨hzC, chainsIn_mono hΦ.subset hzA⟩)
    obtain ⟨y, hy, hb⟩ := mem_relBoundaries.1 hm
    obtain rfl : m = 0 := hΦ.eq_zero_of_cellChain Disc.square_isFundamental <| by
      convert sub_mem (sub_mem (chainsIn_le_relBoundaries hzA) (boundary_mem_relBoundaries hb)) (cancel m) using 1
      simp only [map_sub, boundary_boundary]; abel
    rw [map_zero, sub_zero] at hb
    have := hΦ.homologyVanishes h₂ (mem_relCycles_succ.2 ⟨hb, by simpa [boundary_boundary] using hzA⟩)
    simpa using add_mem (mono 3 this) (boundary_mem_relBoundaries hy)
  exact (hΨ.homologyVanishes h₃).trans (hΦ.homologyVanishes h₂) hΦ.subset hΨ.subset

end RelationGap
