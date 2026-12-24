import GraphIsomorphism.Groups.GiantTest
import GraphIsomorphism.Halving.LargeMerge

/-!
# A formula for the large alternating groups of Lemma 12.2

The merged blocks do not depend on any choice, so there is no need to compute a structure forest. A point `q` is in the
block of `p` exactly when fixing `q` leaves `p` fewer than `t` places to go. Two blocks are in the same part exactly
when the group induces a 3-cycle through them.
-/

noncomputable section

namespace GraphIsomorphism

open Finset PermGroups Pointwise

variable {A X : Type} [Group A] [MulAction A X] [DecidableEq X]

variable [Fintype X] (G : Subgroup A) (D : Finset X) (t : ℕ) (p : X)

/-- The points of `D` whose stabilizer leaves `p` fewer than `t` places to go. -/
def largeBlock : Finset X := D.filter fun q => #(orb (fixing G {q}) p) < t

/-- The images of that set under the group. -/
def largeBlocks : Finset (Finset X) := (orb G p).image fun q => largeBlock G D t q

open Classical in
/-- Those of the images that lie on a 3-cycle with it. -/
def largePart : Finset (Finset X) := (largeBlocks G D t p).filter fun γ => γ = largeBlock G D t p ∨
  ∃ δ ∈ largeBlocks G D t p, Rotates G (largeBlocks G D t p) (largeBlock G D t p) γ δ

/-- These formulas lead from `p` to a large alternating group. -/
def InLargePart : Prop := t < #(largePart G D t p) ∧ ∀ a ∈ largePart G D t p, ∀ b ∈ largePart G D t p,
  ∀ c ∈ largePart G D t p, a ≠ b → a ≠ c → b ≠ c → Rotates G (largeBlocks G D t p) a b c

open Classical in
/-- The parts of all the large alternating groups that act on `D`. -/
def largeParts : Finset (Finset (Finset X)) := (D.filter fun p => InLargePart G D t p).image fun p => largePart G D t p

variable {G D t p} {parts : Finset (Finset (Finset X))} {Δ : Finset (Finset X)} {β : Finset X} {m : ℕ} {g : A}

theorem smul_largeBlock (inv : Invariant G D) (hg : g ∈ G) : g • largeBlock G D t p = largeBlock G D t (g • p) := by
  have into {g p q} (hg : g ∈ G) (hq : q ∈ largeBlock G D t p) : g • q ∈ largeBlock G D t (g • p) := by
    rw [largeBlock, mem_filter] at hq ⊢
    refine ⟨inv g hg q hq.1, ((card_le_card fun x hx => ?_).trans_eq (card_smul_finset g _)).trans_lt hq.2⟩
    obtain ⟨k, hk, rfl⟩ := mem_orb.1 hx
    refine inv_smul_mem_iff.1 (mem_orb.2 ⟨g⁻¹ * k * g,
      mem_fixing.2 ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) (fixing_le hk)) hg, ?_⟩, by rw [mul_smul, mul_smul]⟩)
    simpa [mul_smul, inv_smul_eq_iff] using (mem_fixing.1 hk).2
  refine Finset.ext fun q => inv_smul_mem_iff.symm.trans ⟨fun hq => ?_, fun hq => ?_⟩
  · simpa only [smul_inv_smul] using into hg hq
  · simpa only [inv_smul_smul] using into (G.inv_mem hg) hq

theorem invariant_largeBlocks (inv : Invariant G D) : Invariant G (largeBlocks G D t p) := fun g hg =>
  forall_mem_image.2 fun q hq => mem_image.2 ⟨g • q, invariant_orb g hg q hq, (smul_largeBlock inv hg).symm⟩

/-- The formulas find a large group only where there is one. -/
theorem InLargePart.thick (h : InLargePart G D t p) (inv : Invariant G D) : t < thickness (induced G (orb G p)) := by
  classical
  have sub : largePart G D t p ⊆ largeBlocks G D t p := filter_subset ..
  have alt : InducesAlt G (largePart G D t p) := inducesAlt_iff.2 fun a ha b hb c hc ab ac bc =>
    let ⟨g, hg, e⟩ := (rotates_iff ab ac bc).1 (h.2 a ha b hb c hc ab ac bc)
    ⟨g, hg, fun z hz => e z (sub hz)⟩
  refine h.1.trans_le (alt.card_le_thickness.trans
    (isSection_induced_induced le_rfl invariant_orb fun g hg β hβ => ?_).thickness_le)
  obtain ⟨q, hq, rfl⟩ := mem_image.1 (sub hβ)
  rw [smul_largeBlock inv (fixing_le hg), (mem_fixing.1 hg).2 q hq]

omit [Fintype X] in
/-- There are more than `t` blocks of the same size, so they are small. -/
theorem GiantBlocks.card_lt (h : GiantBlocks G t parts) (threshold : Threshold m t)
    (small : #(ground (ground parts)) ≤ m) (hβ : β ∈ ground parts) : #β < t := by
  obtain ⟨Δ, hΔ, mem⟩ := mem_ground.1 hβ
  have sub : Δ ⊆ ground parts := fun γ hγ => mem_ground.2 ⟨Δ, hΔ, hγ⟩
  have large := h.large Δ hΔ
  have eight := threshold.eight_le
  have total := (h.blocks.subset sub).mul_card_le (t := #β) fun γ hγ => by
    obtain ⟨g, -, rfl⟩ := (h.alt Δ hΔ).exists_smul_eq (by omega) mem hγ
    exact (card_smul_finset g β).ge
  refine not_le.1 fun le => absurd (total.trans ((card_le_card ?_).trans (small.trans threshold.le_sq)))
    (not_le.2 (Nat.mul_lt_mul_of_le_of_lt le large (by omega)))
  exact biUnion_subset_biUnion_of_subset_left _ sub

/-- The outcome of the two steps of Lemma 12.2. -/
structure CoversThick (G : Subgroup A) (D : Finset X) (t : ℕ) (parts : Finset (Finset (Finset X))) : Prop
    extends GiantBlocks G t parts where
  eight_le : 8 ≤ t
  giant : IsGiantOn G parts
  small : ∀ β ∈ ground parts, #β < t
  subset : ground (ground parts) ⊆ D
  covers : ∀ p ∈ D, t < thickness (induced G (orb G p)) → p ∈ ground (ground parts)

theorem Threshold.exists_coversThick [Finite A] (h : Threshold m t) (inv : Invariant G D) (small : #D ≤ m) :
    ∃ parts, CoversThick G D t parts := by
  obtain ⟨parts, blocks, sub, covers⟩ := h.exists_giantBlocks inv small
  have size := (card_le_card sub).trans small
  have few : #parts ≤ t := Nat.le_of_mul_le_mul_left
    ((blocks.cells.mul_card_le fun Δ hΔ => (blocks.large Δ hΔ).le).trans
      (blocks.blocks.card_le.trans (size.trans h.le_sq))) (lt_of_lt_of_le (by decide) h.eight_le)
  obtain ⟨merged, blocks, giant, same⟩ := blocks.exists_merged h.eight_le few
  rw [← same] at sub covers size
  exact ⟨merged, blocks, h.eight_le, giant, fun _ => blocks.card_lt h size, sub, covers⟩

namespace CoversThick

variable (h : CoversThick G D t parts)
include h

/-- Fixing a point outside a block takes at most one other block out of its alternating group. -/
theorem inducesAlt_fixing (hΔ : Δ ∈ parts) (hβ : β ∈ Δ) {q : X} (hq : q ∈ D) (outside : q ∉ β) :
    ∃ Δ' ⊆ Δ, β ∈ Δ' ∧ t ≤ #Δ' ∧ InducesAlt (fixing G {q}) Δ' := by
  have large := h.large Δ hΔ
  by_cases thick : t < thickness (induced G (orb G q))
  swap
  · exact ⟨Δ, fun _ h => h, hβ, large.le, ((h.alt Δ hΔ).fixing (invariant_orb (p := q)) (by omega)).mono
      (fixing_mono le_rfl (by simp))⟩
  obtain ⟨δ, hδ, mem⟩ := mem_ground.1 (h.covers q hq thick)
  have size : t ≤ #(Δ.erase δ) := le_trans (by omega) pred_card_le_card_erase
  have alt : InducesAlt (fixing G {δ}) (Δ.erase δ) := inducesAlt_iff.2 fun a ha b hb c hc ab ac bc => by
    rw [mem_erase] at ha hb hc
    obtain ⟨g, hg, e⟩ := h.giant.threeCycle Δ hΔ a ha.2 b hb.2 c hc.2 ab ac bc
    exact ⟨g, mem_fixing.2 ⟨hg,
      by simp [e δ hδ, Equiv.Perm.threeCycle_apply ab ac bc, ha.1.symm, hb.1.symm, hc.1.symm]⟩,
      fun z hz => e z (mem_ground.2 ⟨Δ, hΔ, mem_of_mem_erase hz⟩)⟩
  have := h.small δ hδ
  have := h.eight_le
  exact ⟨_, erase_subset δ Δ, mem_erase.2 ⟨fun e => outside (e ▸ mem), hβ⟩, size,
    (alt.fixing (invariant_of_fixing (mem_singleton_self δ)) ((thickness_induced_le (d := t - 1) (by omega)
      (by omega)).trans_lt (by omega))).mono (fixing_mono fixing_le (singleton_subset_iff.2 mem))⟩

/-- Fixing a point of its block keeps `p` in the block. Fixing any other point still lets it go to `t` blocks. -/
theorem largeBlock_eq (hβ : β ∈ ground parts) (hp : p ∈ β) : largeBlock G D t p = β := by
  refine Finset.ext fun q => mem_filter.trans ⟨fun ⟨hq, few⟩ => ?_,
    fun hq => ⟨h.subset (mem_ground.2 ⟨β, hβ, hq⟩), ?_⟩⟩
  · by_contra outside
    obtain ⟨Δ, hΔ, mem⟩ := mem_ground.1 hβ
    obtain ⟨Δ', sub, mem, size, alt⟩ := h.inducesAlt_fixing hΔ mem hq outside
    refine few.not_ge (size.trans (card_le_card_of_forall_subsingleton (fun γ x => x ∈ γ) (fun γ hγ => ?_)
      fun x _ γ hγ δ hδ => ?_))
    · obtain ⟨g, hg, rfl⟩ := alt.exists_smul_eq (by have := h.eight_le; omega) mem hγ
      exact ⟨g • p, smul_mem_orb hg, smul_mem_smul_finset hp⟩
    · exact h.blocks.disjoint γ (subset_ground hΔ (sub hγ.1)) δ (subset_ground hΔ (sub hδ.1)) x hγ.2 hδ.2
  · refine (card_le_card (Invariant.orb_subset (fun g hg x hx => ?_) hp)).trans_lt (h.small β hβ)
    refine (h.blocks.disjoint _ (invariant_ground h.invariant g (fixing_le hg) β hβ) β hβ (g • q)
      ((smul_mem_smul_finset_iff g).2 hq) ?_).subset ((smul_mem_smul_finset_iff g).2 hx)
    rwa [(mem_fixing.1 hg).2 q (mem_singleton_self q)]

theorem largeBlocks_eq (hβ : β ∈ ground parts) (hp : p ∈ β) : largeBlocks G D t p = orb G β := by
  have moved {g} (hg : g ∈ G) : largeBlock G D t (g • p) = g • β :=
    h.largeBlock_eq (invariant_ground h.invariant g hg β hβ) ((smul_mem_smul_finset_iff g).2 hp)
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun γ hq => ?_ <;> obtain ⟨g, hg, rfl⟩ := mem_orb.1 hq
  exacts [moved hg ▸ smul_mem_orb hg, mem_image.2 ⟨_, smul_mem_orb hg, moved hg⟩]

/-- A 3-cycle fixes some block of the part, so it keeps the part in place. -/
theorem largePart_eq (hΔ : Δ ∈ parts) (hβ : β ∈ Δ) (hp : p ∈ β) : InLargePart G D t p ∧ largePart G D t p = Δ := by
  have mem := mem_ground.2 ⟨Δ, hΔ, hβ⟩
  have eight := h.giant.eight_le Δ hΔ
  have sub : Δ ⊆ orb G β := fun γ hγ => mem_orb.2 ((h.alt Δ hΔ).exists_smul_eq (by omega) hβ hγ)
  have rotates : ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ c ∈ Δ, a ≠ b → a ≠ c → b ≠ c → Rotates G (orb G β) a b c :=
    fun a ha b hb c hc ab ac bc =>
      let ⟨g, hg, e⟩ := h.giant.threeCycle Δ hΔ a ha b hb c hc ab ac bc
      ⟨g, hg, fun z hz =>
        (e z ((invariant_ground h.invariant).orb_subset mem hz)).trans (Equiv.Perm.threeCycle_apply ab ac bc z)⟩
  have another (a b c : Finset X) : ∃ z ∈ Δ, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
    simpa using exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := Δ) (card_le_three.trans_lt (by omega))
  have part : largePart G D t p = Δ := by
    ext γ
    simp only [largePart, mem_filter, h.largeBlocks_eq mem hp, h.largeBlock_eq mem hp]
    constructor
    · rintro ⟨-, rfl | ⟨δ, -, g, hg, e⟩⟩
      · exact hβ
      obtain ⟨z, hz, za, zb, zc⟩ := another β γ δ
      have same := h.cells.disjoint _ (h.invariant g hg Δ hΔ) Δ hΔ (g • z) ((smul_mem_smul_finset_iff g).2 hz)
        (by rwa [e z (sub hz), ite_eq_right za, ite_eq_right zb, ite_eq_right zc])
      exact same.subset (mem_smul_finset.2 ⟨β, hβ, (e β mem_orb_self).trans (ite_eq_left rfl)⟩)
    · refine fun hγ => ⟨sub hγ, or_iff_not_imp_left.2 fun ne => ?_⟩
      obtain ⟨z, hz, za, zb, -⟩ := another β γ γ
      exact ⟨z, sub hz, rotates β hβ γ hγ z hz (Ne.symm ne) za.symm zb.symm⟩
  rw [InLargePart, part, h.largeBlocks_eq mem hp]
  exact ⟨⟨h.large Δ hΔ, rotates⟩, rfl⟩

/-- The formulas give exactly the merged parts. -/
theorem largeParts_eq (inv : Invariant G D) : largeParts G D t = parts := by
  ext Δ
  simp only [largeParts, mem_image, mem_filter, and_assoc]
  constructor
  · rintro ⟨p, hp, large, rfl⟩
    obtain ⟨β, hβ, mem⟩ := mem_ground.1 (h.covers p hp (large.thick inv))
    obtain ⟨Δ, hΔ, hβ⟩ := mem_ground.1 hβ
    rwa [(h.largePart_eq hΔ hβ mem).2]
  · intro hΔ
    obtain ⟨β, hβ⟩ := h.cells.nonempty Δ hΔ
    have mem := mem_ground.2 ⟨Δ, hΔ, hβ⟩
    obtain ⟨p, hp⟩ := h.blocks.nonempty β mem
    exact ⟨p, h.subset (mem_ground.2 ⟨β, mem, hp⟩), h.largePart_eq hΔ hβ hp⟩

/-- The kernel is thin, because each of its orbits lies in a block or in an orbit that was thin before. -/
theorem thickness_kernel_le [Finite A] : thickness (induced (fixing G (ground parts)) D) ≤ t := by
  have four : 4 ≤ t := le_trans (by decide) h.eight_le
  refine thickness_le_of_orbits four fun p hp => ?_
  by_cases thick : t < thickness (induced G (orb G p))
  · obtain ⟨β, hβ, mem⟩ := mem_ground.1 (h.covers p hp thick)
    exact thickness_induced_le four ((card_le_card ((invariant_of_fixing hβ).orb_subset mem)).trans (h.small β hβ).le)
  · exact (isSection_induced_of_subset fixing_le invariant_orb (orb_mono fixing_le)).thickness_le.trans (not_lt.1 thick)

end CoversThick

end GraphIsomorphism
