import GraphIsomorphism.Groups.Sections

/-!
# The thickness of a group (Section 5.1)

A bound on the thickness passes to sections and extensions. The thickness is bounded above by the order and by the sizes
of the orbits, and below by the size of any set on which the group induces every even permutation.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv PermGroups Nat

section Abstract

variable {G K Q : Type} [Group G] [Group K] [Group Q] [Finite G] [Finite K] [Finite Q] {k d : ℕ}

theorem card_le_factorial {Y : Type} [Finite Y] (P : Subgroup (Perm Y)) : Nat.card P ≤ (Nat.card Y)! :=
  P.card_le_card_group.trans_eq Nat.card_perm

theorem IsSection.factorial_le (h : IsSection (alternatingGroup (Fin k)) G) (two : 2 ≤ k) : k ! ≤ 2 * Nat.card G := by
  have := Fin.nontrivial_iff_two_le.2 two
  have le := Nat.mul_le_mul_left 2 h.card_le
  rwa [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at le

theorem bddAbove_sections : BddAbove {k | k ≤ 4 ∨ IsSection (alternatingGroup (Fin k)) G} :=
  ⟨2 * Nat.card G + 4, fun k hk => by
    by_contra! big
    have := (hk.resolve_left (by omega)).factorial_le (by omega)
    have := self_le_factorial k
    omega⟩

theorem four_le_thickness : 4 ≤ thickness G := le_csSup bddAbove_sections (.inl le_rfl)

theorem IsSection.le_thickness (h : IsSection (alternatingGroup (Fin k)) G) : k ≤ thickness G :=
  le_csSup bddAbove_sections (.inr h)

theorem isSection_thickness (h : 4 < thickness G) : IsSection (alternatingGroup (Fin (thickness G))) G :=
  (Nat.sSup_mem ⟨4, .inl le_rfl⟩ (bddAbove_sections (G := G))).resolve_left (not_le.2 h)

/-- To bound the thickness, it is enough to look at the alternating groups that are simple. -/
theorem thickness_le (four : 4 ≤ d)
    (h : ∀ k, d < k → IsSimpleGroup (alternatingGroup (Fin k)) → IsSection (alternatingGroup (Fin k)) G → k ≤ d) :
    thickness G ≤ d := by
  by_contra! big
  exact absurd (h _ big (alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega))
    (isSection_thickness (by omega))) (not_le.2 big)

theorem IsSection.thickness_le (h : IsSection K G) : thickness K ≤ thickness G :=
  GraphIsomorphism.thickness_le four_le_thickness fun _ _ _ s => (s.trans h).le_thickness

/-- Equation (5.1). -/
theorem MadeOf.thickness_le (h : MadeOf G K Q) (hK : thickness K ≤ d) (hQ : thickness Q ≤ d) : thickness G ≤ d :=
  GraphIsomorphism.thickness_le (four_le_thickness.trans hK) fun _ _ _ s =>
    (h _ s).elim (·.le_thickness.trans hK) (·.le_thickness.trans hQ)

/-- A group with at most `d!` elements has no room for a larger alternating group. -/
theorem thickness_le_of_card_le (four : 4 ≤ d) (h : Nat.card G ≤ d !) : thickness G ≤ d :=
  thickness_le four fun k big _ s => by
    have := s.factorial_le (by omega)
    have : 5 * d ! ≤ k ! := (Nat.mul_le_mul_right _ (by omega : 5 ≤ d + 1)).trans (Nat.factorial_le big)
    have := factorial_pos d
    omega

theorem thickness_le_of_degree_le {Y : Type} [Finite Y] (P : Subgroup (Perm Y)) (four : 4 ≤ d) (h : Nat.card Y ≤ d) :
    thickness P ≤ d :=
  thickness_le_of_card_le four ((card_le_factorial P).trans (Nat.factorial_le h))

theorem IsSection.card_le_thickness {α : Type} [Fintype α] [DecidableEq α] (h : IsSection (alternatingGroup α) G) :
    Fintype.card α ≤ thickness G :=
  have e := (Fintype.equivFin α).altCongrHom
  ((IsSection.of_surjective e.toMonoidHom e.surjective).trans h).le_thickness

end Abstract

variable {A X Y : Type} [Group A] [MulAction A X] [MulAction A Y] {G H : Subgroup A} {S Δ : Finset X} {d : ℕ}

theorem thickness_induced_le (four : 4 ≤ d) (h : S.card ≤ d) : thickness (induced G S) ≤ d :=
  thickness_le_of_degree_le _ four (by rwa [Nat.card_eq_finsetCard])

/-- The thickness is attained on a single orbit. -/
theorem thickness_le_of_orbits [Finite A] [Fintype X] (four : 4 ≤ d)
    (h : ∀ p ∈ S, thickness (induced G (orb G p)) ≤ d) : thickness (induced G S) ≤ d :=
  thickness_le four fun _ _ _ s => let ⟨p, hp, s⟩ := s.exists_orb; s.le_thickness.trans (h p hp)

theorem thickness_induced_le_of_card_orb_le [Finite A] [Fintype X] (four : 4 ≤ d) (h : ∀ p ∈ S, (orb G p).card ≤ d) :
    thickness (induced G S) ≤ d :=
  thickness_le_of_orbits four fun p hp => thickness_induced_le four (h p hp)

/-- A permutation group is the group that it induces on all the points. -/
theorem isSection_induced_univ {V : Type} [Fintype V] (G : Subgroup (Perm V)) :
    IsSection G (induced G (Finset.univ : Finset V)) :=
  isSection_of_faithful invariant_univ fun _ hg => Equiv.ext fun v => (mem_fixing.1 hg).2 v (Finset.mem_univ v)

/-- In particular, a Young subgroup with classes of at most `d` points has thickness at most `d`. -/
theorem thickness_le_of_card_orb_le {V : Type} [Fintype V] {G : Subgroup (Perm V)} (four : 4 ≤ d)
    (h : ∀ v : V, (orb G v).card ≤ d) : thickness G ≤ d :=
  (isSection_induced_univ G).thickness_le.trans (thickness_induced_le_of_card_orb_le four fun v _ => h v)

variable [DecidableEq X]

/-- `G` induces every even permutation of `Δ`. -/
def InducesAlt (G : Subgroup A) (Δ : Finset X) : Prop := alternatingGroup {p // p ∈ Δ} ≤ induced G Δ

theorem val_threeCycle (a b c z : {p // p ∈ Δ}) : (Perm.threeCycle a b c z).1 = Perm.threeCycle a.1 b.1 c.1 z.1 := by
  simp only [Perm.threeCycle, Perm.mul_apply, Subtype.val_injective.map_swap]

/-- It is enough to induce the 3-cycles. -/
theorem inducesAlt_iff : InducesAlt G Δ ↔ ∀ a ∈ Δ, ∀ b ∈ Δ, ∀ c ∈ Δ, a ≠ b → a ≠ c → b ≠ c →
    ∃ g ∈ G, ∀ z ∈ Δ, g • z = Perm.threeCycle a b c z := by
  constructor
  · intro h a ha b hb c hc ab ac bc
    obtain ⟨g, hg, e⟩ := h (Perm.isThreeCycle_threeCycle (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩)
      (by simpa using ab) (by simpa using ac) (by simpa using bc)).mem_alternatingGroup
    exact ⟨g, hg, fun z hz => (e ⟨z, hz⟩).symm.trans (val_threeCycle ..)⟩
  · refine fun h => Perm.alternatingGroup_le_of_threeCycle_mem fun a b c ab ac bc => ?_
    obtain ⟨g, hg, e⟩ := h a a.2 b b.2 c c.2 (mt Subtype.ext ab) (mt Subtype.ext ac) (mt Subtype.ext bc)
    exact ⟨g, hg, fun z => (val_threeCycle ..).trans (e z z.2).symm⟩

theorem InducesAlt.mono (h : InducesAlt H Δ) (le : H ≤ G) : InducesAlt G Δ := fun _ even =>
  let ⟨g, hg, e⟩ := h even
  ⟨g, le hg, e⟩

/-- A map that is injective on `Δ` carries the 3-cycles of `Δ` along. -/
theorem map_threeCycle_of_injOn [DecidableEq Y] {f : X → Y} (inj : ∀ a ∈ Δ, ∀ b ∈ Δ, f a = f b → a = b) {a b c z : X}
    (ha : a ∈ Δ) (hb : b ∈ Δ) (hc : c ∈ Δ) (hz : z ∈ Δ) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    f (Perm.threeCycle a b c z) = Perm.threeCycle (f a) (f b) (f c) (f z) := by
  have same {x} (hx : x ∈ Δ) : f z = f x ↔ z = x := ⟨inj z hz x hx, congrArg f⟩
  rw [Perm.threeCycle_apply ab ac bc,
    Perm.threeCycle_apply (mt (inj a ha b hb) ab) (mt (inj a ha c hc) ac) (mt (inj b hb c hc) bc)]
  simp only [same ha, same hb, same hc, apply_ite f]

open Pointwise in
theorem InducesAlt.smul (h : InducesAlt G Δ) {g : A} (hg : g ∈ G) : InducesAlt G (g • Δ) := by
  simp only [inducesAlt_iff, Finset.smul_finset_def, Finset.forall_mem_image, ne_eq, smul_left_cancel_iff] at h ⊢
  intro a ha b hb c hc ab ac bc
  obtain ⟨k, hk, e⟩ := h a ha b hb c hc ab ac bc
  refine ⟨g * k * g⁻¹, (G.le_normalizer hg k).1 hk, fun z hz => ?_⟩
  rw [mul_smul, mul_smul, inv_smul_smul, e z hz]
  exact map_threeCycle_of_injOn (f := (g • ·)) (fun _ _ _ _ e => MulAction.injective g e) ha hb hc hz ab ac bc

theorem InducesAlt.exists_smul_eq (h : InducesAlt G Δ) (three : 3 ≤ Δ.card) {a b : X} (ha : a ∈ Δ) (hb : b ∈ Δ) :
    ∃ g ∈ G, g • a = b := by
  obtain ⟨σ, even, e⟩ := alternatingGroup.exists_eqOn (swap (⟨a, ha⟩ : {p // p ∈ Δ}) ⟨b, hb⟩) (s := {⟨a, ha⟩})
    (by simpa using three)
  obtain ⟨g, hg, acts⟩ := h even
  exact ⟨g, hg, by rw [← acts ⟨a, ha⟩, e _ (Finset.mem_singleton_self _), swap_apply_left]⟩

theorem InducesAlt.card_le_thickness (h : InducesAlt G Δ) : Δ.card ≤ thickness (induced G Δ) := by
  simpa using (isSection_of_le h).card_le_thickness

theorem IsGiantOn.inducesAlt {parts : Finset (Finset X)} (h : IsGiantOn G parts) (hΔ : Δ ∈ parts) : InducesAlt G Δ :=
  inducesAlt_iff.2 fun a ha b hb c hc ab ac bc =>
    let ⟨g, hg, e⟩ := h.threeCycle Δ hΔ a ha b hb c hc ab ac bc
    ⟨g, hg, fun z hz => e z (Finset.mem_biUnion.2 ⟨Δ, hΔ, hz⟩)⟩

/-- A giant representation that factors through the action on `D` has parts of at most `θ(G^D)` points. -/
theorem IsGiantOn.card_le_thickness {parts : Finset (Finset X)} {D : Finset Y} (h : IsGiantOn G parts) (hΔ : Δ ∈ parts)
    (inv : Invariant G D) (determined : ∀ g ∈ fixing G D, ∀ z ∈ Δ, g • z = z) : Δ.card ≤ thickness (induced G D) :=
  (h.inducesAlt hΔ).card_le_thickness.trans (isSection_induced_induced le_rfl inv determined).thickness_le

end GraphIsomorphism
