import RelationGap.Background.CellularChains
import RelationGap.Background.Covers.Attachment
import RelationGap.Background.Homology.LocalCoefficients

/-!
# Complexes that look two-dimensional to homology

Let L be a subcomplex of Y that consists of the 1-skeleton and some 2-cells. If every cover of Y has the same homology as
its part over L, then Y satisfies the conditions of D(2), and its second homology can be computed in L.
-/

open Set

namespace RelationGap.CWSpace

/-- Every cover of Y has the same homology as its part over L, in the sense that the relative homology is zero. -/
def LooksLike (Y : CWSpace) (L : Set Y) : Prop :=
  ∀ ⦃E : Type⦄ [TopologicalSpace E] ⦃p : C(E, Y)⦄, IsCoveringMap p → ∀ k, HomologyVanishes univ (p ⁻¹' L) k

variable {Y : CWSpace} {L : Set Y} {S J J' : Type} {Φ : J → C(Disc 2, Y)}

theorem DimLE.looksLike (h : Y.DimLE 2) : Y.LooksLike (Y.below 3) := fun _ _ _ _ _ _ _ =>
  chainsIn_le_relBoundaries (by simp [h.below_eq_univ])

namespace LooksLike

/-- No cover has homology above degree two. -/
theorem homology_cover (h : Y.LooksLike L) (hL : Attachment (Y.below 2) L Φ) {E : Type} [TopologicalSpace E]
    {p : C(E, Y)} (hp : IsCoveringMap p) {k : ℕ} (hk : 2 < k) : Subsingleton (Homology E k) :=
  have graph : HomologyVanishes (p ⁻¹' Y.below 2) ∅ k :=
    homologyVanishes_of_attachments (B := fun n => p ⁻¹' Y.below n) (by simp) (fun n => (Y.attachment n).preimage hp)
      (by omega)
  subsingleton_homology_iff.2 <| (h hp k).trans
    (((hL.preimage hp).homologyVanishes hk.ne').trans graph (empty_subset _) (preimage_mono hL.subset))
    (empty_subset _) (subset_univ _)

/-- Wall's condition holds. Build Y in four steps: vertices, edges, L, and the rest. None of them contributes to H³. -/
theorem satisfiesD2 (h : Y.LooksLike L) (hL : Attachment (Y.below 2) L Φ) (hU : Nonempty (UniversalCover Y)) :
    SatisfiesD2 Y where
  cover := hU
  homology U _ := h.homology_cover hL U.isCoveringMap
  cohomology U M _ _ := by
    have vertices := Y.below_zero ▸ (Y.attachment 0).cohomologyVanishes (by decide) U M
    have edges := ((Y.attachment 1).cohomologyVanishes (by decide) U M).trans vertices (empty_subset _)
      (Y.attachment 1).subset
    have faces := (hL.cohomologyVanishes (by decide) U M).trans edges (empty_subset _) hL.subset
    exact ((U.cohomologyVanishes_of_acyclic M (B := univ) (h U.isCoveringMap)).trans faces (empty_subset _)
      (subset_univ _)).h3Vanishes

/-- The second homology is zero if the words of the 2-cells of L have independent exponent sums. -/
theorem homology_two (h : Y.LooksLike L) {r : J → FreeGroup S} (P : Y.Spells r) {e : J' → J}
    (hL : Attachment (Y.below 2) L fun j => Y.map (P.twoCell (e j))) (hr : IndependentModPrimes fun j => r (e j)) :
    Subsingleton (Homology Y 2) := by
  refine subsingleton_homology_iff.2 ((h isCoveringMap_id 2).trans (B := L) ?_ (empty_subset _) (subset_univ _))
  intro z hz
  have cycle : boundary z = 0 := by simpa using (mem_relCycles_succ.1 hz).2
  obtain ⟨m, hm⟩ := hL.exists_cellChain Disc.square_isFundamental (relCycles_mono subset_rfl (empty_subset _) hz)
  obtain ⟨y, hy, rest⟩ := mem_relBoundaries.1 hm
  obtain rfl : m = 0 := hr.eq_zero <| P.attachment_one.eq_zero_of_cellChain isFundamental_interval <|
    mem_of_rearrange (neg_mem (add_mem (boundary_mem_relBoundaries rest)
      (relBoundaries_mono subset_rfl (empty_subset _) (P.boundary_cellChain e m))))
      (by simp only [map_sub, cycle, boundary_boundary, Spells.oneChain, Disc.interval]; abel)
  rw [map_zero, sub_zero] at rest
  have := homologyVanishes_of_attachments Y.below_zero Y.attachment Nat.one_lt_two
    (mem_relCycles_succ.2 ⟨rest, by simp [cycle]⟩)
  exact mem_of_rearrange (add_mem (relBoundaries_mono hL.subset subset_rfl this) (boundary_mem_relBoundaries hy))

end LooksLike

end RelationGap.CWSpace
