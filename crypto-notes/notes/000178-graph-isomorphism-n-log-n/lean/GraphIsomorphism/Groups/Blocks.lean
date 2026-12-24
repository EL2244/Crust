import GraphIsomorphism.Groups.Sections

/-!
# Systems of blocks

The subgroups above the stabilizer of a point give systems of blocks, and maximal ones give primitive groups. These
textbook facts are stated here for finite sets of points, as the algorithm has them.
-/

noncomputable section

namespace GraphIsomorphism

open Finset MulAction PermGroups Pointwise

variable {A X : Type} [Group A] [MulAction A X] {G M : Subgroup A} {p q : X} {g : A}

/-- A family of nonempty sets that are pairwise disjoint. -/
structure AreCells (𝓒 : Finset (Finset X)) : Prop where
  nonempty : ∀ C ∈ 𝓒, C.Nonempty
  disjoint : ∀ C ∈ 𝓒, ∀ C' ∈ 𝓒, ∀ a ∈ C, a ∈ C' → C = C'

theorem AreCells.subset {𝓒 𝓓 : Finset (Finset X)} (h : AreCells 𝓒) (sub : 𝓓 ⊆ 𝓒) : AreCells 𝓓 :=
  ⟨fun C hC => h.nonempty C (sub hC), fun C hC C' hC' => h.disjoint C (sub hC) C' (sub hC')⟩

section
variable [DecidableEq X] {𝓒 : Finset (Finset X)}

theorem invariant_of_fixing {C : Finset X} (hC : C ∈ 𝓒) : Invariant (fixing G 𝓒) C := fun g hg _ hq =>
  ((mem_fixing.1 hg).2 C hC).subset ((smul_mem_smul_finset_iff g).2 hq)

theorem ground_union (𝓒 𝓓 : Finset (Finset X)) : ground (𝓒 ∪ 𝓓) = ground 𝓒 ∪ ground 𝓓 := union_biUnion

theorem AreCells.union {𝓒 𝓓 : Finset (Finset X)} (h : AreCells 𝓒) (h' : AreCells 𝓓)
    (apart : Disjoint (ground 𝓒) (ground 𝓓)) : AreCells (𝓒 ∪ 𝓓) := by
  have no {C D q} (hC : C ∈ 𝓒) (hD : D ∈ 𝓓) (hq : q ∈ C) (hq' : q ∈ D) : False :=
    disjoint_left.1 apart (mem_ground.2 ⟨C, hC, hq⟩) (mem_ground.2 ⟨D, hD, hq'⟩)
  refine ⟨fun C hC => (mem_union.1 hC).elim (h.nonempty C) (h'.nonempty C), fun C hC D hD q hq hq' => ?_⟩
  rcases mem_union.1 hC with hC | hC <;> rcases mem_union.1 hD with hD | hD
  exacts [h.disjoint C hC D hD q hq hq', (no hC hD hq hq').elim, (no hD hC hq' hq).elim, h'.disjoint C hC D hD q hq hq']

theorem AreCells.disjoint_of_ground {𝓒 𝓓 : Finset (Finset X)} (h : AreCells 𝓒)
    (apart : Disjoint (ground 𝓒) (ground 𝓓)) : Disjoint 𝓒 𝓓 := disjoint_left.2 fun C hC hD =>
  let ⟨_, hq⟩ := h.nonempty C hC
  disjoint_left.1 apart (mem_ground.2 ⟨C, hC, hq⟩) (mem_ground.2 ⟨C, hD, hq⟩)

theorem AreCells.mul_card_le (h : AreCells 𝓒) {t : ℕ} (large : ∀ C ∈ 𝓒, t ≤ #C) : t * #𝓒 ≤ #(ground 𝓒) := by
  rw [ground, card_biUnion fun C hC C' hC' ne => disjoint_left.2 fun a ha ha' => ne (h.disjoint C hC C' hC' a ha ha')]
  exact le_trans (by simp [Nat.mul_comm]) (sum_le_sum large)

theorem AreCells.card_le (h : AreCells 𝓒) : #𝓒 ≤ #(ground 𝓒) := by
  simpa using h.mul_card_le (t := 1) fun C hC => (h.nonempty C hC).card_pos

end

variable [Fintype X]

/-- If the stabilizer of a point is a maximal subgroup, then the group is primitive on the orbit. -/
theorem isPreprimitive_of_maximal (maximal : ∀ K, G ⊓ stabilizer A p ≤ K → K ≤ G → K ≤ stabilizer A p ∨ G ≤ K) :
    IsPreprimitive (induced G (orb G p)) {q // q ∈ orb G p} := by
  have : IsPreprimitive G (orbit G p) := by
    obtain _ | _ := subsingleton_or_nontrivial (orbit G p)
    · exact .of_subsingleton
    let x : orbit G p := ⟨p, mem_orbit_self p⟩
    have fixes (g : G) : g ∈ stabilizer G x ↔ g.1 ∈ stabilizer A p := Subtype.ext_iff
    refine (isCoatom_stabilizer_iff_preprimitive G x).1 ⟨fun all => ?_, fun K lt => ?_⟩
    · obtain ⟨y, ne⟩ := exists_ne x
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      exact ne (all.ge (Subgroup.mem_top g))
    obtain small | large := maximal (K.map G.subtype) (fun g hg => ⟨⟨g, hg.1⟩, lt.le ((fixes _).2 hg.2), rfl⟩)
      (Subgroup.map_subtype_le K)
    · exact (lt.not_ge fun g hg => (fixes g).2 (small ⟨g, hg, rfl⟩)).elim
    · exact (Subgroup.eq_top_iff' K).2 fun g => (Subgroup.mem_map_iff_mem G.subtype_injective).1 (large g.2)
  -- The induced group acts on the orbit as `G` does.
  have act (g : G) : ∃ σ : induced G (orb G p), ∀ x : {q // q ∈ orb G p}, (σ • x).1 = g • x.1 :=
    let ⟨σ, e⟩ := le_domain_actionOn (invariant_orb (p := p)) g.2
    ⟨⟨σ, g, g.2, e⟩, e⟩
  choose σ acts using act
  let same : orbit G p ≃ {q // q ∈ orb G p} := Set.equivOfEq (coe_orb G p).symm
  exact .of_surjective (φ := σ) (f := ⟨same, fun g x => Subtype.ext (acts g (same x)).symm⟩) same.surjective

/-- An orbit of a subgroup above the stabilizer is a block. -/
theorem mem_of_smul_mem_orb (above : G ⊓ stabilizer A p ≤ M) (le : M ≤ G) (hg : g ∈ G) (hq : q ∈ orb M p)
    (meets : g • q ∈ orb M p) : g ∈ M := by
  obtain ⟨k, hk, rfl⟩ := mem_orb.1 hq
  obtain ⟨l, hl, e⟩ := mem_orb.1 meets
  have : l⁻¹ * g * k ∈ M := above ⟨G.mul_mem (G.mul_mem (G.inv_mem (le hl)) hg) (le hk),
    mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, ← e, inv_smul_smul])⟩
  simpa [mul_assoc] using M.mul_mem (M.mul_mem hl this) (M.inv_mem hk)

variable [DecidableEq X]

theorem smul_orb_eq_iff (above : G ⊓ stabilizer A p ≤ M) (le : M ≤ G) (hg : g ∈ G) : g • orb M p = orb M p ↔ g ∈ M :=
  ⟨fun e => mem_of_smul_mem_orb above le hg mem_orb_self (e.subset ((smul_mem_smul_finset_iff g).2 mem_orb_self)),
    invariant_orb.smul_eq⟩

/-- The images of such a block partition the orbit. -/
theorem areCells_orb_orb (above : G ⊓ stabilizer A p ≤ M) (le : M ≤ G) : AreCells (orb G (orb M p)) := by
  refine ⟨fun C hC => ?_, fun C hC C' hC' a ha ha' => ?_⟩ <;> obtain ⟨g, hg, rfl⟩ := mem_orb.1 hC
  · exact ⟨g • p, (smul_mem_smul_finset_iff g).2 mem_orb_self⟩
  obtain ⟨k, hk, rfl⟩ := mem_orb.1 hC'
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact invariant_orb.smul_eq (mem_of_smul_mem_orb above le (G.mul_mem (G.inv_mem hk) hg) (inv_smul_mem_iff.2 ha)
    (by rwa [mul_smul, smul_inv_smul, inv_smul_mem_iff]))

theorem ground_orb_orb (le : M ≤ G) : ground (orb G (orb M p)) = orb G p := by
  refine Finset.ext fun q => mem_ground.trans ⟨fun ⟨C, hC, hq⟩ => ?_, fun hq => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_orb.1 hC
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.1 hq
    exact invariant_orb g hg x (orb_mono le hx)
  · obtain ⟨g, hg, rfl⟩ := mem_orb.1 hq
    exact ⟨_, smul_mem_orb hg, (smul_mem_smul_finset_iff g).2 mem_orb_self⟩

/-- An orbit with at least two points has a system of blocks on which the group is primitive and not trivial. -/
theorem exists_primitive_cells [Finite A] (moves : ¬G ≤ stabilizer A p) : ∃ 𝓑 : Finset (Finset X), AreCells 𝓑 ∧
    ground 𝓑 = orb G p ∧ Invariant G 𝓑 ∧ ¬G ≤ fixing G 𝓑 ∧ IsPreprimitive (induced G 𝓑) {β // β ∈ 𝓑} := by
  obtain ⟨M, ⟨above, le, proper⟩, largest⟩ := exists_maximal_of_wellFoundedGT
    (fun M => G ⊓ stabilizer A p ≤ M ∧ M ≤ G ∧ ¬G ≤ M) ⟨_, le_rfl, inf_le_left, fun h => moves (h.trans inf_le_right)⟩
  refine ⟨_, areCells_orb_orb above le, ground_orb_orb le, invariant_orb, fun h => proper fun g hg =>
    (smul_orb_eq_iff above le hg).1 ((mem_fixing.1 (h hg)).2 _ mem_orb_self),
    isPreprimitive_of_maximal fun K above' le' => or_iff_not_imp_right.2 fun proper' => ?_⟩
  have hK : M ≤ K := fun g hg => above' ⟨le hg, invariant_orb.smul_eq hg⟩
  exact fun g hg => invariant_orb.smul_eq (largest ⟨above.trans hK, le', proper'⟩ hK hg)

end GraphIsomorphism
