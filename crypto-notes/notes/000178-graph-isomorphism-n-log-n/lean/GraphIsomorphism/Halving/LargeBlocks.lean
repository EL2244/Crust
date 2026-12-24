import GraphIsomorphism.Halving.LargeThreshold
import GraphIsomorphism.Groups.Blocks

/-!
# The blocks on which a large group acts (Step 1 of Lemma 12.2)

A simple section of a transitive group shows at one step of a maximal chain of blocks. If it is a large alternating
group, then the primitive group at that step is a giant.
-/

noncomputable section

namespace GraphIsomorphism

open Finset MulAction PermGroups Pointwise

variable {A X T : Type} [Group A] [MulAction A X] [Group T] {G S : Subgroup A} {m t : ℕ}

/-- If a simple group is a section of the action of `G` on the cosets of `S`, then it is a section of a primitive action
of `M` on the cosets of `L`, for some `S ≤ L ≤ M ≤ G`. Take `L` and `M` as close together as possible. -/
theorem exists_maximal_step [Finite A] [IsSimpleGroup T] {ψ : PartialHom A T} (le : S ≤ G) (onto : ψ.Onto G)
    (kills : ∀ g ∈ G, (∀ h ∈ G, h * g * h⁻¹ ∈ S) → ∀ t, ψ.Maps g t → t = 1) :
    ∃ (L M : Subgroup A) (χ : PartialHom A T), S ≤ L ∧ L ≤ M ∧ M ≤ G ∧ χ.Onto M ∧ χ.Kills (core L M) ∧
      ∀ K, L ≤ K → K ≤ M → K ≤ L ∨ M ≤ K := by
  obtain ⟨⟨L, M⟩, ⟨χ, hS, hL, hM, onto, kills⟩, least⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x : Subgroup A × Subgroup A =>
      ∃ χ : PartialHom A T, S ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ G ∧ χ.Onto x.2 ∧ χ.Kills (core x.1 x.2))
    (fun x => Nat.card x.2 - Nat.card x.1) ⟨(S, G), ψ, le_rfl, le, le_rfl, onto, fun g hg => kills g hg.1 hg.2⟩
  dsimp only at hS hL hM onto kills least
  refine ⟨L, M, χ, hS, hL, hM, onto, kills, fun K above below => ?_⟩
  have := Subgroup.card_le_of_le above
  have := Subgroup.card_le_of_le below
  rcases onto.kills_or_onto (le_normalizer_core (S := K)) with outside | inside
  · have := least (j := (K, M)) ⟨χ, hS.trans above, below, hM, onto, outside⟩
    exact .inl (Subgroup.eq_of_le_of_card_ge above (by dsimp only at this; omega)).ge
  -- The section shows within one of the blocks, which conjugation moves to the block of `K`.
  obtain ⟨H, le, onto, minimal⟩ := exists_minimal_le_of_wellFoundedLT χ.Onto _ inside
  obtain ⟨g, hg, h, hh, moves⟩ : ∃ g ∈ H, ∃ h ∈ M, h * g * h⁻¹ ∉ L := by
    by_contra! all
    exact onto.not_kills (kills.mono fun g hg => ⟨core_le (le hg), all g hg⟩)
  let conj := (MulAut.conj h).toMonoidHom
  have kills' : χ.Kills (H ⊓ (core L K).comap conj) := by
    refine (onto.kills_or_onto (le_normalizer_inf Subgroup.le_normalizer fun x hx => ?_)).resolve_right fun onto' =>
      moves (core_le_left (minimal onto' inf_le_left hg).2)
    exact Subgroup.le_normalizer_comap conj (le_normalizer_core ((le hx).2 h hh))
  have := least (j := (L, K))
    ⟨χ.through (.total conj) H (kills'.mono (inf_le_inf_left H (Subgroup.ker_le_comap conj _))), hS,
      above, below.trans hM, fun t => let ⟨x, hx, maps⟩ := onto t; ⟨conj x, (le hx).2 h hh, x, hx, rfl, maps⟩,
      by rintro y hy t ⟨x, hx, rfl : conj x = y, maps⟩; exact kills' x ⟨hx, hy⟩ t maps⟩
  exact .inr (Subgroup.eq_of_le_of_card_ge below (by dsimp only at this; omega)).ge

variable [DecidableEq X]

/-- Disjoint blocks are grouped into parts of more than `t` blocks. The group permutes the parts, and induces a giant on
each of them. It may move several parts in unison. -/
structure GiantBlocks (G : Subgroup A) (t : ℕ) (parts : Finset (Finset (Finset X))) : Prop where
  cells : AreCells parts
  blocks : AreCells (ground parts)
  invariant : Invariant G parts
  large : ∀ Δ ∈ parts, t < #Δ
  alt : ∀ Δ ∈ parts, InducesAlt G Δ

theorem GiantBlocks.union {parts parts' : Finset (Finset (Finset X))} (h : GiantBlocks G t parts)
    (h' : GiantBlocks G t parts')
    (apart : Disjoint (ground (ground parts)) (ground (ground parts'))) : GiantBlocks G t (parts ∪ parts') where
  cells := h.cells.union h'.cells (h.blocks.disjoint_of_ground apart)
  blocks := ground_union parts parts' ▸ h.blocks.union h'.blocks apart
  invariant := h.invariant.union h'.invariant
  large Δ hΔ := (mem_union.1 hΔ).elim (h.large Δ) (h'.large Δ)
  alt Δ hΔ := (mem_union.1 hΔ).elim (h.alt Δ) (h'.alt Δ)

variable [Finite A] [Fintype X]

/-- An orbit on which the group is thick is covered by giant blocks. -/
theorem Threshold.exists_giantBlocks_orb (h : Threshold m t) {p : X} (small : #(orb G p) ≤ m)
    (thick : t < thickness (induced G (orb G p))) :
    ∃ parts, GiantBlocks G t parts ∧ ground (ground parts) = orb G p := by
  have eight := h.eight_le
  have s := isSection_thickness (G := induced G (orb G p)) (by omega)
  generalize thickness (induced G (orb G p)) = k at s thick
  have := alternatingGroup.isSimpleGroup (α := Fin k) (by rw [Nat.card_fin]; omega)
  obtain ⟨ψ, onto, kills⟩ := s.exists_onto_kills
  obtain ⟨L, M, χ, above, hL, hM, onto, kills, maximal⟩ := exists_maximal_step (S := G ⊓ stabilizer A p)
    inf_le_left onto fun g hg fixes => kills G g (mem_fixing.2 ⟨hg, fun q hq =>
      let ⟨x, hx, e⟩ := mem_orb.1 hq
      e ▸ (mem_core_stabilizer.1 ⟨hg, fun x hx => (fixes x hx).2⟩).2 x hx⟩)
  -- The blocks are the images of the orbit of `L`, and `M` is thick and primitive on those in its own orbit.
  have stab {g} (hg : g ∈ G) := smul_orb_eq_iff above (hL.trans hM) hg
  have blocks := areCells_orb_orb above (hL.trans hM)
  have thick' : t < thickness (induced M (orb M (orb L p))) := thick.trans_le (onto.isSection_induced
    (kills.mono fun g hg => ⟨fixing_le hg, fun x hx => (stab (hM ((M.le_normalizer hx g).1 (fixing_le hg)))).1
      ((mem_core_stabilizer.2 ⟨fixing_le hg, fun x hx => (mem_fixing.1 hg).2 _ (smul_mem_orb hx)⟩).2 x hx)⟩)
    invariant_orb).le_thickness
  have alt : InducesAlt M (orb M (orb L p)) := by
    refine h.giant _ _ (isPreprimitive_of_maximal fun K above' below => ?_) ?_ thick'
    · exact (maximal K (fun g hg => above' ⟨hL hg, invariant_orb.smul_eq hg⟩) below).imp_left fun le g hg =>
        invariant_orb.smul_eq (le hg)
    · rw [Nat.card_eq_finsetCard]
      exact (card_le_card (orb_mono hM)).trans (blocks.card_le.trans (by rwa [ground_orb_orb (hL.trans hM)]))
  refine ⟨orb G (orb M (orb L p)), ?_, by rw [ground_orb_orb hM, ground_orb_orb (hL.trans hM)]⟩
  refine ⟨areCells_orb_orb (fun g hg => hL ((stab hg.1).1 hg.2)) hM, by rwa [ground_orb_orb hM], invariant_orb,
    fun Δ hΔ => ?_, fun Δ hΔ => ?_⟩ <;> obtain ⟨g, hg, rfl⟩ := mem_orb.1 hΔ
  · rw [card_smul_finset]
    exact not_le.1 fun le => absurd (thickness_induced_le (by omega) le) (not_le.2 thick')
  · exact (alt.mono hM).smul hg

/-- The orbits on which the group is thick are covered by giant blocks. -/
theorem Threshold.exists_giantBlocks (h : Threshold m t) {D : Finset X} (inv : Invariant G D) (small : #D ≤ m) :
    ∃ parts, GiantBlocks G t parts ∧ ground (ground parts) ⊆ D ∧
      ∀ p ∈ D, t < thickness (induced G (orb G p)) → p ∈ ground (ground parts) := by
  induction size : #D using Nat.strong_induction_on generalizing D with | _ n ih => ?_
  subst size
  by_cases some : ∃ p ∈ D, t < thickness (induced G (orb G p))
  swap
  · exact ⟨∅, ⟨⟨by simp, by simp⟩, ⟨by simp [ground], by simp [ground]⟩, invariant_empty, by simp, by simp⟩,
      by simp [ground], fun p hp thick => absurd ⟨p, hp, thick⟩ some⟩
  obtain ⟨p, hp, thick⟩ := some
  have sub := inv.orb_subset hp
  have lt : #(D \ orb G p) < #D := card_lt_card (sdiff_ssubset sub ⟨p, mem_orb_self⟩)
  obtain ⟨parts, first, covers⟩ := h.exists_giantBlocks_orb ((card_le_card sub).trans small) thick
  obtain ⟨parts', rest, inside, all⟩ := ih _ lt (inv.sdiff invariant_orb) (lt.le.trans small) rfl
  refine ⟨_, first.union rest (covers ▸ disjoint_sdiff.mono_right inside), ?_⟩
  rw [ground_union, ground_union, covers]
  exact ⟨union_subset sub (inside.trans sdiff_subset), fun q hq thick =>
    mem_union.2 (or_iff_not_imp_left.2 fun no => all q (mem_sdiff.2 ⟨hq, no⟩) thick)⟩

end GraphIsomorphism
