import GraphIsomorphism.Groups.Definitions
import GraphIsomorphism.Groups.PartialHom

/-!
# Sections of a group (Section 5.1)

The groups that a group induces on invariant sets are sections of it and of one another. A simple section of an
extension is a section of the kernel or of the quotient.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv PermGroups

variable {A B T X Y : Type} [Group A] [Group B] [Group T] [MulAction A X] [MulAction A Y] {G H : Subgroup A}
  {S : Finset X} {S' : Finset Y}

theorem isSection_iff : IsSection T A ↔ ∃ ψ : PartialHom A T, ψ.Onto ⊤ := by
  constructor
  · rintro ⟨H, f, onto⟩
    refine ⟨(PartialHom.total f).comp (.into H), fun t => ?_⟩
    obtain ⟨h, e⟩ := onto t
    exact ⟨h, trivial, h, rfl, e⟩
  · rintro ⟨ψ, onto⟩
    obtain ⟨f, hf⟩ := ψ.exists_hom le_rfl
    refine ⟨ψ.domain, f, fun t => ?_⟩
    obtain ⟨g, -, maps⟩ := onto t
    exact ⟨⟨g, t, maps⟩, ψ.unique (hf _) maps⟩

theorem isSection_subgroup_iff : IsSection T G ↔ ∃ ψ : PartialHom A T, ψ.Onto G := by
  rw [isSection_iff]
  constructor <;> rintro ⟨ψ, onto⟩
  · exact ⟨ψ.comp (.into G), fun t => let ⟨g, _, maps⟩ := onto t; ⟨g, g.2, g, rfl, maps⟩⟩
  · exact ⟨ψ.comp (.total G.subtype), fun t => let ⟨g, hg, maps⟩ := onto t; ⟨⟨g, hg⟩, trivial, g, rfl, maps⟩⟩

theorem IsSection.of_surjective (f : A →* T) (onto : Function.Surjective f) : IsSection T A :=
  isSection_iff.2 ⟨.total f, fun t => let ⟨g, e⟩ := onto t; ⟨g, trivial, e⟩⟩

theorem IsSection.refl : IsSection A A := .of_surjective (.id A) Function.surjective_id

theorem IsSection.of_injective (f : T →* A) (inj : Function.Injective f) : IsSection T A :=
  isSection_iff.2 ⟨(PartialHom.total (.id T)).through (.total f) ⊤ fun g hg t (e : g = t) =>
    e ▸ inj (Eq.trans hg.2 (map_one f).symm), fun t => ⟨f t, trivial, t, trivial, rfl, rfl⟩⟩

theorem isSection_subgroup (G : Subgroup A) : IsSection G A := .of_injective G.subtype Subtype.val_injective

theorem isSection_of_le (le : H ≤ G) : IsSection H G := .of_injective _ (Subgroup.inclusion_injective le)

theorem IsSection.trans (h : IsSection T B) (h' : IsSection B A) : IsSection T A := by
  obtain ⟨ψ, onto⟩ := isSection_iff.1 h
  obtain ⟨φ, onto'⟩ := isSection_iff.1 h'
  refine isSection_iff.2 ⟨ψ.comp φ, fun t => ?_⟩
  obtain ⟨b, -, maps⟩ := onto t
  obtain ⟨g, -, maps'⟩ := onto' b
  exact ⟨g, trivial, b, maps', maps⟩

theorem IsSection.card_dvd (h : IsSection T A) : Nat.card T ∣ Nat.card A :=
  let ⟨H, f, onto⟩ := h
  (Subgroup.card_dvd_of_surjective f onto).trans H.card_subgroup_dvd_card

theorem IsSection.card_le [Finite A] (h : IsSection T A) : Nat.card T ≤ Nat.card A :=
  Nat.le_of_dvd Nat.card_pos h.card_dvd

/-- The permutation that an element induces on `S`, if it maps `S` to itself. -/
def actionOn (A : Type) [Group A] [MulAction A X] (S : Finset X) : PartialHom A (Perm {p // p ∈ S}) where
  Maps g σ := ∀ p, (σ p).1 = g • p.1
  one := by simp
  mul e e' p := by rw [Perm.mul_apply, e, e', mul_smul]
  inv e p := eq_inv_smul_iff.2 (by rw [← e]; simp)
  eq_one e := Equiv.ext fun p => Subtype.ext (by simpa using e p)

theorem inf_ker_actionOn : G ⊓ (actionOn A S).ker = fixing G S := Subgroup.ext fun _ =>
  ⟨fun h => mem_fixing.2 ⟨h.1, fun p hp => (h.2 ⟨p, hp⟩).symm⟩,
    fun h => ⟨fixing_le h, fun p => ((mem_fixing.1 h).2 p.1 p.2).symm⟩⟩

theorem le_domain_actionOn (inv : Invariant G S) : G ≤ (actionOn A S).domain := fun g hg =>
  ⟨Perm.subtypePerm (MulAction.toPerm g) fun _ => inv.smul_mem_iff hg, fun _ => rfl⟩

/-- A quotient of a subgroup that only depends on the action on `S` is a section of the group induced on `S`. -/
theorem PartialHom.Onto.isSection_induced {ψ : PartialHom A T} (onto : ψ.Onto G) (kills : ψ.Kills (fixing G S))
    (inv : Invariant G S) : IsSection T (induced G S) := by
  refine isSection_subgroup_iff.2 ⟨ψ.through (actionOn A S) G (kills.mono inf_ker_actionOn.le), fun t => ?_⟩
  obtain ⟨g, hg, maps⟩ := onto t
  obtain ⟨σ, hσ⟩ := le_domain_actionOn inv hg
  exact ⟨σ, ⟨g, hg, hσ⟩, g, hg, hσ, maps⟩

/-- Conversely, every section of the induced group is such a quotient. -/
theorem IsSection.exists_onto_kills (h : IsSection T (induced G S)) :
    ∃ ψ : PartialHom A T, ψ.Onto G ∧ ∀ H, ψ.Kills (fixing H S) := by
  obtain ⟨ψ, onto⟩ := isSection_subgroup_iff.1 h
  refine ⟨ψ.comp (actionOn A S), fun t => ?_, fun H g hg t ⟨σ, hσ, maps⟩ => ?_⟩
  · obtain ⟨σ, ⟨g, hg, hσ⟩, maps⟩ := onto t
    exact ⟨g, hg, σ, hσ, maps⟩
  · obtain rfl : σ = 1 := (actionOn A S).unique hσ (inf_ker_actionOn.ge hg).2
    exact ψ.eq_one maps

theorem isSection_induced (G : Subgroup A) (S : Finset X) : IsSection (induced G S) G :=
  let ⟨ψ, onto, _⟩ := IsSection.refl.exists_onto_kills (G := G) (S := S)
  isSection_subgroup_iff.2 ⟨ψ, onto⟩

/-- If the action of a subgroup on `S'` is determined by its action on `S`, then it is a section of the action on
`S`. -/
theorem isSection_induced_induced (le : H ≤ G) (inv : Invariant G S)
    (determined : ∀ g ∈ fixing H S, ∀ q ∈ S', g • q = q) : IsSection (induced H S') (induced G S) := by
  obtain ⟨ψ, onto, kills⟩ := IsSection.refl.exists_onto_kills (G := H) (S := S')
  exact (onto.isSection_induced ((kills H).mono fun g hg => mem_fixing.2 ⟨fixing_le hg, determined g hg⟩)
    (inv.mono le)).trans (isSection_of_le fun _ ⟨g, hg, e⟩ => ⟨g, le hg, e⟩)

theorem isSection_induced_of_subset {S' : Finset X} (le : H ≤ G) (inv : Invariant G S) (sub : S' ⊆ S) :
    IsSection (induced H S') (induced G S) :=
  isSection_induced_induced le inv fun _ hg q hq => (mem_fixing.1 hg).2 q (sub hq)

/-- A group that acts faithfully on `S` is a section of the group that it induces there. -/
theorem isSection_of_faithful (inv : Invariant G S) (faithful : ∀ g ∈ fixing G S, g = 1) : IsSection G (induced G S) :=
  PartialHom.Onto.isSection_induced (ψ := .into G) (fun g => ⟨g, g.2, rfl⟩)
    (fun g hg _ e => Subtype.ext (Eq.trans e (faithful g hg))) inv

/-- The order of the induced group is the index of the kernel. -/
theorem card_induced_mul_card_fixing (inv : Invariant G S) :
    Nat.card (induced G S) * Nat.card (fixing G S) = Nat.card G := by
  rw [← inf_ker_actionOn]
  exact (actionOn A S).card_image_mul_card_ker (le_domain_actionOn inv)

theorem le_normalizer_fixing (inv : Invariant G S) : G ≤ Subgroup.normalizer (fixing G S) :=
  Subgroup.le_normalizer_iff.2 fun _ hg _ => inv.conj_mem_fixing hg

/-- Every simple section of `G` is a section of `K` or of `Q`, as when `G` has a normal subgroup `K` with quotient
`Q`. -/
def MadeOf (G K Q : Type) [Group G] [Group K] [Group Q] : Prop :=
  ∀ (T : Type) [Group T] [IsSimpleGroup T], IsSection T G → IsSection T K ∨ IsSection T Q

theorem madeOf_fixing (inv : Invariant G S) : MadeOf G (fixing G S) (induced G S) := fun _ _ _ h =>
  let ⟨ψ, onto⟩ := isSection_subgroup_iff.1 h
  (onto.kills_or_onto (le_normalizer_fixing inv)).symm.imp (fun h => isSection_subgroup_iff.2 ⟨ψ, h⟩)
    fun kills => onto.isSection_induced kills inv

/-- The action on `S` is made of the action on `S'` and of the action of its kernel on `S`. -/
theorem madeOf_induced (inv : Invariant G S) (inv' : Invariant G S') :
    MadeOf (induced G S) (induced (fixing G S') S) (induced G S') := fun _ _ _ h =>
  let ⟨_, onto, kills⟩ := h.exists_onto_kills
  (onto.kills_or_onto (le_normalizer_fixing inv')).symm.imp
    (fun h => h.isSection_induced (kills _) (inv.mono fixing_le)) fun kills => onto.isSection_induced kills inv'

/-- A simple section shows on a single orbit. -/
theorem IsSection.exists_orb [Finite A] [Fintype X] [IsSimpleGroup T] (h : IsSection T (induced G S)) :
    ∃ p ∈ S, IsSection T (induced G (orb G p)) := by
  obtain ⟨ψ, onto, kills⟩ := h.exists_onto_kills
  obtain ⟨H, le, onto, least⟩ := exists_minimal_le_of_wellFoundedLT ψ.Onto G onto
  obtain ⟨g, hg, p, hp, moves⟩ : ∃ g ∈ H, ∃ p ∈ S, g • p ≠ p := by
    by_contra! fixes
    exact onto.not_kills ((kills H).mono fun g hg => mem_fixing.2 ⟨hg, fixes g hg⟩)
  have inv : Invariant H (orb G p) := invariant_orb.mono le
  rcases onto.kills_or_onto (le_normalizer_fixing inv) with kills | onto'
  · exact ⟨p, hp, (onto.isSection_induced kills inv).trans (isSection_induced_of_subset le invariant_orb fun _ h => h)⟩
  · exact absurd ((mem_fixing.1 (least onto' fixing_le hg)).2 p mem_orb_self) moves

end GraphIsomorphism
