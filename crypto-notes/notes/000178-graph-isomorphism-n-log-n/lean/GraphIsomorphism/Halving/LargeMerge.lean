import GraphIsomorphism.Halving.LargeBlocks
import Shared.Algebra.Groups.AlternatingAut
import Shared.Algebra.Groups.SimpleProducts

/-!
# Identifying parts (Step 2 of Lemma 12.2)

A normal subgroup `N` induces exactly the alternating group on each part. Two parts are then independent, or move in
unison. We merge the blocks that have the same stabilizer in `N`, and only independent parts remain.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset PermGroups Pointwise
open scoped commutatorElement

variable {A X Y : Type} [Group A] [MulAction A X] [MulAction A Y] {G N : Subgroup A} {t : ℕ}

/-- The two have the same stabilizer in `N`. -/
def Twins (N : Subgroup A) (a b : X) : Prop := ∀ g ∈ N, g • a = a ↔ g • b = b

theorem Twins.symm {a b : X} (h : Twins N a b) : Twins N b a := fun g hg => (h g hg).symm

theorem Twins.trans {a b c : X} (h : Twins N a b) (h' : Twins N b c) : Twins N a c :=
  fun g hg => (h g hg).trans (h' g hg)

theorem Twins.smul {a b : X} {g : A} (h : Twins N a b) (normal : G ≤ Subgroup.normalizer N) (hg : g ∈ G) :
    Twins N (g • a) (g • b) :=
  fun k hk => by simpa only [inv_inv, mul_smul, inv_smul_eq_iff] using h _ ((normal (G.inv_mem hg) k).1 hk)

variable [DecidableEq X] {Δ Δ' : Finset X}

/-- The permutation that an element induces on `Δ`, if it is even. -/
def evenOn (A : Type) [Group A] [MulAction A X] (Δ : Finset X) : PartialHom A (alternatingGroup {p // p ∈ Δ}) where
  Maps g σ := (actionOn A Δ).Maps g σ.1
  one := (actionOn A Δ).one
  mul := (actionOn A Δ).mul
  inv := (actionOn A Δ).inv
  eq_one h := Subtype.ext ((actionOn A Δ).eq_one h)

theorem inducesAlt_iff_onto : InducesAlt G Δ ↔ (evenOn A Δ).Onto G := ⟨fun h σ => h σ.2, fun h σ even => h ⟨σ, even⟩⟩

/-- An alternating group survives in the kernel of a thinner action. -/
theorem InducesAlt.fixing (h : InducesAlt G Δ) {S : Finset Y} (inv : Invariant G S)
    (thin : thickness (induced G S) < #Δ) : InducesAlt (fixing G S) Δ := by
  have := alternatingGroup.isSimpleGroup (α := {p // p ∈ Δ})
    (by simpa using Nat.succ_le_of_lt (four_le_thickness.trans_lt thin))
  rw [inducesAlt_iff_onto] at h ⊢
  exact (h.kills_or_onto (le_normalizer_fixing inv)).resolve_left fun kills =>
    absurd (h.isSection_induced kills inv).card_le_thickness (by simpa using thin)

/-- `N` maps `Δ` to itself, and induces exactly its alternating group. -/
structure ActsAsAlt (N : Subgroup A) (Δ : Finset X) : Prop where
  eight_le : 8 ≤ #Δ
  even : N ≤ (evenOn A Δ).domain
  alt : InducesAlt N Δ

theorem ActsAsAlt.invariant (h : ActsAsAlt N Δ) : Invariant N Δ := fun _ hg p hp =>
  let ⟨σ, e⟩ := h.even hg
  e ⟨p, hp⟩ ▸ (σ.1 ⟨p, hp⟩).2

theorem ActsAsAlt.eq_of_twins (h : ActsAsAlt N Δ) {a b : X} (ha : a ∈ Δ) (hb : b ∈ Δ) (twins : Twins N a b) :
    a = b := by
  by_contra ne
  have := h.eight_le
  obtain ⟨c, hc, d, hd, cd⟩ := (one_lt_card (s := (Δ.erase a).erase b)).1
    (by rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm ne, hb⟩), card_erase_of_mem ha]; omega)
  simp only [mem_erase] at hc hd
  obtain ⟨g, hg, e⟩ := inducesAlt_iff.1 h.alt a ha c hc.2.2 d hd.2.2 hc.2.1.symm hd.2.1.symm cd
  simpa [e a ha, e b hb, Perm.threeCycle_apply hc.2.1.symm hd.2.1.symm cd, hc.2.1, Ne.symm ne, hc.1.symm, hd.1.symm]
    using twins g hg

/-- Two parts are independent or move in unison, by Goursat's lemma and since `Aut(A_k) = S_k`. -/
theorem ActsAsAlt.independent_or_twins (h : ActsAsAlt N Δ) (h' : ActsAsAlt N Δ') :
    InducesAlt (fixing N Δ') Δ ∨ ∀ b ∈ Δ', ∃ a ∈ Δ, Twins N a b := by
  have hom {Δ : Finset X} (h : ActsAsAlt N Δ) : IsSimpleGroup (alternatingGroup {p // p ∈ Δ}) ∧
      ∃ f : N →* alternatingGroup {p // p ∈ Δ}, Function.Surjective f ∧ ∀ g p, ((f g).1 p).1 = g.1 • p.1 :=
    let ⟨f, hf⟩ := (evenOn A Δ).exists_hom h.even
    ⟨alternatingGroup.isSimpleGroup (by have := h.eight_le; rw [Nat.card_eq_finsetCard]; omega), f,
      fun σ => let ⟨g, hg, e⟩ := h.alt σ.2; ⟨⟨g, hg⟩, (evenOn A Δ).unique (hf _) e⟩, hf⟩
  obtain ⟨_, f, onto, acts⟩ := hom h
  obtain ⟨_, f', onto', acts'⟩ := hom h'
  refine (MonoidHom.jointly_surjective_or_exists_mulEquiv onto onto').imp (fun both σ even => ?_)
    fun ⟨iso, same⟩ b hb => ?_
  · obtain ⟨g, e, e'⟩ := both ⟨σ, even⟩ 1
    exact ⟨g, mem_fixing.2 ⟨g.2, fun p hp => by rw [← acts' g ⟨p, hp⟩, e']; rfl⟩, fun p => by rw [← acts, e]⟩
  obtain ⟨e, commutes⟩ := alternatingGroup.exists_equiv_of_mulEquiv (by simpa using Nat.le_of_succ_le h.eight_le) iso
  obtain ⟨a, ha⟩ := e.surjective ⟨b, hb⟩
  refine ⟨a, a.2, fun g hg => ?_⟩
  have : (f ⟨g, hg⟩).1 a = a ↔ (f' ⟨g, hg⟩).1 (e a) = e a := by rw [← same, commutes, e.injective.eq_iff]
  rwa [Subtype.ext_iff, Subtype.ext_iff, acts, acts', ha] at this

variable {parts : Finset (Finset (Finset X))} {β γ : Finset X} {p : X}

/-- `N` is a normal subgroup of `G` that induces exactly the alternating group on each part. -/
structure EvenSubgroup (G N : Subgroup A) (t : ℕ) (parts : Finset (Finset (Finset X))) : Prop
    extends GiantBlocks G t parts where
  le : N ≤ G
  normal : G ≤ Subgroup.normalizer N
  acts : ∀ Δ ∈ parts, ActsAsAlt N Δ

/-- The commutator subgroup of the kernel on the parts is such a subgroup. -/
theorem GiantBlocks.exists_evenSubgroup (h : GiantBlocks G t parts) (eight : 8 ≤ t) (few : #parts ≤ t) :
    ∃ N, EvenSubgroup G N t parts := by
  refine ⟨⁅fixing G parts, fixing G parts⁆, h, (Subgroup.commutator_le_self _).trans fixing_le,
    fun g hg => ?_, fun Δ hΔ => ?_⟩
  · rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
      Subgroup.mem_normalizer_iff_map_conj_eq.1 (le_normalizer_fixing h.invariant hg)]
  have large := h.large Δ hΔ
  have onto := inducesAlt_iff_onto.1
    ((h.alt Δ hΔ).fixing h.invariant ((thickness_induced_le (by omega) few).trans_lt large))
  refine ⟨by omega, Subgroup.commutator_le.2 fun x hx y hy => ?_, inducesAlt_iff_onto.2 <|
    onto.commutator (commutator_alternatingGroup_eq_top (by rw [Nat.card_eq_finsetCard]; omega)) onto⟩
  obtain ⟨σ, m⟩ := le_domain_actionOn (invariant_of_fixing hΔ) hx
  obtain ⟨τ, m'⟩ := le_domain_actionOn (invariant_of_fixing hΔ) hy
  let ψ := actionOn A Δ
  exact ⟨⟨⁅σ, τ⁆, (map_commutatorElement Perm.sign σ τ).trans (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))⟩,
    ψ.mul (ψ.mul (ψ.mul m m') (ψ.inv m)) (ψ.inv m')⟩

open Classical in
/-- The union of the twins of a block. -/
def mergeTwins (N : Subgroup A) (parts : Finset (Finset (Finset X))) (β : Finset X) : Finset X :=
  ground ((ground parts).filter (Twins N β))

theorem mem_mergeTwins : p ∈ mergeTwins N parts β ↔ ∃ γ ∈ ground parts, Twins N β γ ∧ p ∈ γ := by
  rw [mergeTwins, mem_ground]
  simp only [mem_filter, and_assoc]

theorem Twins.mergeTwins_eq (h : Twins N β γ) : mergeTwins N parts β = mergeTwins N parts γ := Finset.ext fun p => by
  have (δ : Finset X) : Twins N β δ ↔ Twins N γ δ := ⟨h.symm.trans, h.trans⟩
  simp only [mem_mergeTwins, this]

theorem smul_mergeTwins (inv : Invariant G parts) (normal : G ≤ Subgroup.normalizer N) {g : A} (hg : g ∈ G) :
    g • mergeTwins N parts β = mergeTwins N parts (g • β) := by
  have into {g p β} (hg : g ∈ G) (hp : p ∈ mergeTwins N parts β) : g • p ∈ mergeTwins N parts (g • β) :=
    let ⟨γ, hγ, twins, mem⟩ := mem_mergeTwins.1 hp
    mem_mergeTwins.2 ⟨g • γ, invariant_ground inv g hg γ hγ, twins.smul normal hg, (smul_mem_smul_finset_iff g).2 mem⟩
  refine Finset.ext fun p => inv_smul_mem_iff.symm.trans ⟨fun hp => ?_, fun hp => ?_⟩
  · simpa only [smul_inv_smul] using into hg hp
  · simpa only [inv_smul_smul] using into (G.inv_mem hg) hp

theorem mem_mergeTwins_self (hβ : β ∈ ground parts) (hp : p ∈ β) : p ∈ mergeTwins N parts β :=
  mem_mergeTwins.2 ⟨β, hβ, fun _ _ => .rfl, hp⟩

theorem ground_image_image (μ : Finset X → Finset X) : ground (parts.image (image μ)) = (ground parts).image μ := by
  rw [ground, image_biUnion, ground, biUnion_image]

/-- The merged blocks cover the same points. -/
theorem ground_image_mergeTwins : ground ((ground parts).image (mergeTwins N parts)) = ground (ground parts) := by
  refine Finset.ext fun p => mem_ground.trans ⟨fun ⟨C, hC, hp⟩ => ?_, fun hp => ?_⟩
  · obtain ⟨β, -, rfl⟩ := mem_image.1 hC
    obtain ⟨γ, hγ, -, mem⟩ := mem_mergeTwins.1 hp
    exact mem_ground.2 ⟨γ, hγ, mem⟩
  · obtain ⟨β, hβ, mem⟩ := mem_ground.1 hp
    exact ⟨_, mem_image_of_mem _ hβ, mem_mergeTwins_self hβ mem⟩

namespace EvenSubgroup

variable (h : EvenSubgroup G N t parts) {Δ Δ' : Finset (Finset X)}

include h

local notation "μ" => mergeTwins N parts

theorem smul_merged {g : A} (hg : g ∈ G) (β : Finset X) : g • μ β = μ (g • β) := smul_mergeTwins h.invariant h.normal hg

theorem twins_of_mem (hβ : p ∈ μ β) (hγ : p ∈ μ γ) : Twins N β γ := by
  obtain ⟨δ, hδ, first, mem⟩ := mem_mergeTwins.1 hβ
  obtain ⟨δ', hδ', second, mem'⟩ := mem_mergeTwins.1 hγ
  exact first.trans (h.blocks.disjoint δ hδ δ' hδ' p mem mem' ▸ second.symm)

/-- The blocks of one part stay distinct. -/
theorem injective (hΔ : Δ ∈ parts) : ∀ β ∈ Δ, ∀ γ ∈ Δ, μ β = μ γ → β = γ := fun β hβ _ hγ e =>
  have mem := mem_ground.2 ⟨Δ, hΔ, hβ⟩
  let ⟨_, hp⟩ := h.blocks.nonempty β mem
  (h.acts Δ hΔ).eq_of_twins hβ hγ (h.twins_of_mem (mem_mergeTwins_self mem hp) (e ▸ mem_mergeTwins_self mem hp))

theorem card_merged (hΔ : Δ ∈ parts) : #(Δ.image μ) = #Δ :=
  card_image_of_injOn fun β hβ γ hγ => h.injective hΔ β hβ γ hγ

/-- If two parts have twins in common, then they are merged entirely, because `N` is transitive on each. -/
theorem image_subset (hΔ : Δ ∈ parts) (hΔ' : Δ' ∈ parts) (hβ : β ∈ Δ) (hγ : γ ∈ Δ') (e : μ γ = μ β) :
    Δ.image μ ⊆ Δ'.image μ := image_subset_iff.2 fun δ hδ => by
  obtain ⟨g, hg, rfl⟩ := (h.acts Δ hΔ).alt.exists_smul_eq (le_trans (by decide) (h.acts Δ hΔ).eight_le) hβ hδ
  rw [← h.smul_merged (h.le hg), ← e, h.smul_merged (h.le hg)]
  exact mem_image_of_mem μ ((h.acts Δ' hΔ').invariant g hg γ hγ)

/-- By Lemma 5.1, a 3-cycle of one part is induced by an element that fixes all the parts that are independent of it. -/
theorem exists_threeCycle [Finite A] (hΔ : Δ ∈ parts) {a b c : Finset X} (ha : a ∈ Δ) (hb : b ∈ Δ) (hc : c ∈ Δ)
    (ab : μ a ≠ μ b) (ac : μ a ≠ μ c) (bc : μ b ≠ μ c) :
    ∃ g ∈ G, ∀ ⦃z⦄, z ∈ ground parts → g • μ z = Perm.threeCycle (μ a) (μ b) (μ c) (μ z) := by
  have alt := h.acts Δ hΔ
  obtain ⟨R, hR, onto, least⟩ := (inducesAlt_iff_onto.1 alt.alt).exists_least
    (commutator_alternatingGroup_eq_top (by rw [Nat.card_eq_finsetCard]; exact le_trans (by decide) alt.eight_le))
  have ne {x y} (h : μ x ≠ μ y) : x ≠ y := mt (congrArg μ) h
  obtain ⟨g, hg, e⟩ := inducesAlt_iff.1 (inducesAlt_iff_onto.2 onto) a ha b hb c hc (ne ab) (ne ac) (ne bc)
  have moves := h.smul_merged (h.le (hR hg))
  refine ⟨g, h.le (hR hg), fun z hz => ?_⟩
  by_cases mem : ∃ y ∈ Δ, μ z = μ y
  · obtain ⟨y, hy, same⟩ := mem
    rw [same, moves, e y hy, map_threeCycle_of_injOn (h.injective hΔ) ha hb hc hy (ne ab) (ne ac) (ne bc)]
  obtain ⟨Δ', hΔ', hz⟩ := mem_ground.1 hz
  have independent := (alt.independent_or_twins (h.acts Δ' hΔ')).resolve_right fun all =>
    let ⟨y, hy, twins⟩ := all z hz
    mem ⟨y, hy, twins.symm.mergeTwins_eq⟩
  have fixes := least _ fixing_le (le_normalizer_fixing (h.acts Δ' hΔ').invariant)
    (inducesAlt_iff_onto.1 independent) hg
  rw [moves, (mem_fixing.1 fixes).2 z hz, Perm.threeCycle_apply ab ac bc, ite_eq_right fun e => mem ⟨a, ha, e⟩,
    ite_eq_right fun e => mem ⟨b, hb, e⟩, ite_eq_right fun e => mem ⟨c, hc, e⟩]

/-- The merged parts are those of a giant representation. -/
theorem isGiantOn [Finite A] : IsGiantOn G (parts.image (image μ)) where
  disjoint := forall_mem_image.2 fun Δ hΔ => forall_mem_image.2 fun Δ' hΔ' => forall_mem_image.2 fun β hβ mem =>
    let ⟨_, hγ, e⟩ := mem_image.1 mem
    Subset.antisymm (h.image_subset hΔ hΔ' hβ hγ e) (h.image_subset hΔ' hΔ hγ hβ e.symm)
  eight_le := forall_mem_image.2 fun Δ hΔ => h.card_merged hΔ ▸ (h.acts Δ hΔ).eight_le
  invariant g hg := forall_mem_image.2 fun Δ hΔ => mem_image.2 ⟨_, h.invariant g hg Δ hΔ, by
    rw [smul_finset_def (s := Δ), smul_finset_def (s := Δ.image μ), image_image, image_image]
    exact image_congr fun β _ => (h.smul_merged hg β).symm⟩
  threeCycle := by
    simp only [ground_image_image, forall_mem_image]
    exact fun _ hΔ _ ha _ hb _ hc => h.exists_threeCycle hΔ ha hb hc

end EvenSubgroup

/-- After merging, the parts are those of a giant representation, and cover the same points. -/
theorem GiantBlocks.exists_merged [Finite A] (h : GiantBlocks G t parts) (eight : 8 ≤ t) (few : #parts ≤ t) :
    ∃ merged, GiantBlocks G t merged ∧ IsGiantOn G merged ∧ ground (ground merged) = ground (ground parts) := by
  obtain ⟨N, even⟩ := h.exists_evenSubgroup eight few
  have giant := even.isGiantOn
  refine ⟨_, ?_, giant, by rw [ground_image_image, ground_image_mergeTwins]⟩
  refine ⟨⟨forall_mem_image.2 fun Δ hΔ => (h.cells.nonempty Δ hΔ).image _, giant.disjoint⟩, ?_, giant.invariant,
    forall_mem_image.2 fun Δ hΔ => even.card_merged hΔ ▸ h.large Δ hΔ, fun _ => giant.inducesAlt⟩
  rw [ground_image_image]
  exact ⟨forall_mem_image.2 fun β hβ => (h.blocks.nonempty β hβ).imp fun _ => mem_mergeTwins_self hβ,
    forall_mem_image.2 fun β _ => forall_mem_image.2 fun γ _ p hp hp' => (even.twins_of_mem hp hp').mergeTwins_eq⟩

end GraphIsomorphism
