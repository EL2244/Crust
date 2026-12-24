import LinearLength.Background.Hypergraph
import LinearLength.Statements.Sections

/-!
# Nine equations in a block (Section 4.1)

The triples of one block overlap so little that any `j ≥ 1` of them use at least `1 + 14 j / 9` places. Blocks that are
arranged almost as a tree lose about one unknown each, which leaves nearly `14 / 9 > 1.55` unknowns for each triple.
-/

noncomputable section

namespace LinearLength
open Finset Hypergraph

variable {ι : Type} [Fintype ι] {pattern : ι → Fin 3 → Fin 15} {H : Hypergraph 15} {D : ℕ} {R : ℝ}

/-- The places that the triples `J` of one block use. -/
def places (pattern : ι → Fin 3 → Fin 15) (J : Finset ι) : Finset (Fin 15) := {p | ∃ l ∈ J, ∃ i, pattern l i = p}

/-- Each place is in at most three triples, and `j ≥ 1` triples use at least `1 + 14 j / 9` places. -/
structure OverlapsLittle (pattern : ι → Fin 3 → Fin 15) : Prop where
  degree : ∀ p, #{l | ∃ i, pattern l i = p} ≤ 3
  spread : ∀ J : Finset ι, J.Nonempty → 9 + 14 * #J ≤ 9 * #(places pattern J)

theorem corners_overlap_little : OverlapsLittle cornerTriple := ⟨by decide +kernel, by decide +kernel⟩

theorem lines_overlap_little : OverlapsLittle lineTriple := ⟨by decide +kernel, by decide +kernel⟩

theorem OverlapsLittle.degreeAtMost (little : OverlapsLittle pattern) (distinct) (degree : H.DegreeAtMost D) :
    (H.triples pattern distinct).DegreeAtMost (3 * D) := fun v => by
  classical
  refine (card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := H.edgesAt v) (fun t ht => ?_) 3 fun e he => ?_).trans
    (Nat.mul_le_mul_left 3 (degree v))
  · obtain ⟨i, same⟩ := mem_edgesAt.1 ht
    exact mem_edgesAt.2 ⟨_, same⟩
  · obtain ⟨p, rfl⟩ := mem_edgesAt.1 he
    refine (card_le_card_of_injOn Prod.snd (fun t ht => ?_) fun t ht t' ht' same => ?_).trans (little.degree p)
    · obtain ⟨at_v, rfl⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, (mem_edgesAt.1 at_v).imp fun _ same => H.distinct _ same⟩
    · exact Prod.ext ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm) same

/-- The triples contain all the unknowns of their blocks, except for those in the few unused places. -/
theorem OverlapsLittle.expands (little : OverlapsLittle pattern) (distinct) (sparse : H.IsSparse R) :
    (H.triples pattern distinct).Expands 1.55 R := fun (S : Finset (H.Edge × ι)) small => by
  classical
  -- `B` is the set of blocks from which the triples come, and `J e` is the set of triples from the block `e`.
  let B := S.image Prod.fst
  let J (e : H.Edge) : Finset ι := {t ∈ S | t.1 = e}.image Prod.snd
  let unused (e : H.Edge) := (places pattern (J e))ᶜ
  have few : #B ≤ #S := card_image_le
  have total : #S = ∑ e ∈ B, #(J e) := (card_eq_sum_card_image Prod.fst S).trans <| sum_congr rfl fun e _ =>
    (card_image_of_injOn fun t ht t' ht' => Prod.ext ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm)).symm
  have few_unused : 9 * ∑ e ∈ B, #(unused e) + 14 * #S ≤ #B * 126 := by
    rw [total, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_card_nsmul B _ 126 fun e he => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    have spread := little.spread (J t.1) ⟨t.2, mem_image_of_mem _ (mem_filter.2 ⟨ht, rfl⟩)⟩
    have all : #(places pattern (J t.1)) + #(unused t.1) = 15 := card_add_card_compl _
    omega
  have covered :
      H.unknownsOf B ⊆
        (H.triples pattern distinct).unknownsOf S ∪ B.biUnion fun e => (unused e).image (H.unknown e) := by
    intro v hv
    obtain ⟨e, he, p, rfl⟩ := mem_unknownsOf.1 hv
    by_cases used : p ∈ places pattern (J e)
    · obtain ⟨l, hl, i, rfl⟩ := (mem_filter.1 used).2
      exact mem_union_left _ (mem_unknownsOf.2 ⟨(e, l), by simpa [J] using hl, i, rfl⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_image_of_mem _ (mem_compl.2 used)⟩)
  replace covered := (card_le_card covered).trans <| (card_union_le ..).trans <|
    Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _
  have whole_blocks := sparse B ((Nat.cast_le.2 few).trans small)
  rw [← Nat.cast_le (α := ℝ)] at few few_unused covered
  push_cast at few_unused covered
  linarith [(#S).cast_nonneg (α := ℝ)]

/-- **Lemma 4.1.** -/
theorem triples_expand : TriplesExpand := fun _ _ _ sparse degree =>
  ⟨⟨corners_overlap_little.degreeAtMost _ degree, corners_overlap_little.expands _ sparse⟩,
    lines_overlap_little.degreeAtMost _ degree, lines_overlap_little.expands _ sparse⟩

end LinearLength
