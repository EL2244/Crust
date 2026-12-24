import GraphIsomorphism.Groups.Thickness

/-!
# The class `Γ_d` (Section 13)

A finite group belongs to `Γ_d` exactly when all its simple sections are sections of `S_d`. So the class is closed under
sections and extensions, and contains the groups whose orbits have at most `d` points.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv PermGroups Nat

section Abstract

variable {G K Q T : Type} [Group G] [Group K] [Group Q] [Group T] {d d' : ℕ}

theorem exists_injective_perm {Y : Type} [Finite Y] (h : Nat.card Y ≤ d) :
    ∃ f : Perm Y →* Perm (Fin d), Function.Injective f :=
  ⟨_, Perm.viaEmbeddingHom_injective ((Finite.equivFin Y).toEmbedding.trans (Fin.castLEEmb h))⟩

theorem isSection_perm {Y : Type} [Finite Y] (h : Nat.card Y ≤ d) : IsSection (Perm Y) (Perm (Fin d)) :=
  let ⟨f, inj⟩ := exists_injective_perm h
  .of_injective f inj

/-- A simple section of `S_d` is isomorphic to a subgroup. Take a least subgroup that maps onto it. The stabilizer of a
moved point maps to a proper subgroup of index at most `d`. -/
theorem IsSection.exists_injective [IsSimpleGroup T] [Finite T] (h : IsSection T (Perm (Fin d))) :
    ∃ f : T →* Perm (Fin d), Function.Injective f := by
  obtain ⟨ψ, onto⟩ := isSection_iff.1 h
  obtain ⟨H, onto, least⟩ := exists_minimal_of_wellFoundedLT ψ.Onto ⟨⊤, onto⟩
  obtain ⟨g, hg, p, moves⟩ : ∃ g ∈ H, ∃ p, g p ≠ p := by
    by_contra! fixes
    exact onto.not_kills fun g hg t maps => ψ.eq_one ((Equiv.ext (fixes g hg) : g = 1) ▸ maps)
  let U := ψ.image (H ⊓ MulAction.stabilizer _ p)
  have proper : ¬∀ t, t ∈ U := fun all => moves (least (y := H ⊓ MulAction.stabilizer _ p) all inf_le_left hg).2
  choose lift mem maps using onto
  have index : Nat.card (T ⧸ U) ≤ d := by
    refine (Nat.card_le_card_of_injective (fun c : T ⧸ U => lift c.out p) fun c c' e => ?_).trans_eq (Nat.card_fin d)
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    exact ⟨_, ⟨H.mul_mem (H.inv_mem (mem c.out)) (mem c'.out), Perm.inv_eq_iff_eq.2 e.symm⟩,
      ψ.mul (ψ.inv (maps _)) (maps _)⟩
  obtain ⟨f, inj⟩ := exists_injective_perm index
  refine ⟨f.comp (MulAction.toPermHom T (T ⧸ U)), inj.comp ((MonoidHom.ker_eq_bot_iff _).1 ?_)⟩
  rw [← Subgroup.normalCore_eq_ker]
  exact U.normalCore_normal.eq_bot_or_eq_top.resolve_right fun e => proper fun t => U.normalCore_le (e.ge trivial)

/-- A simple section is lost at some step of the chain, and is then a section of `S_d`. -/
theorem InGamma.isSection (h : InGamma d G) [IsSimpleGroup T] (s : IsSection T G) : IsSection T (Perm (Fin d)) := by
  obtain ⟨l, H, first, last, step⟩ := h
  obtain ⟨ψ, onto⟩ := isSection_iff.1 s
  by_contra no
  have all (i) (hi : i ≤ l) : ψ.Onto (H i) := by
    induction i with
    | zero => rwa [first]
    | succ i ih =>
      obtain ⟨f, e⟩ := step i hi
      have onto := ih (by omega)
      have normal : H i ≤ Subgroup.normalizer (H (i + 1)) := by
        rw [e, Subgroup.le_normalizer_iff]
        rintro g hg _ ⟨k, hk, rfl⟩
        exact ⟨_, f.normal_ker.conj_mem k hk ⟨g, hg⟩, rfl⟩
      refine (onto.kills_or_onto normal).resolve_left fun kills => no (isSection_iff.2
        ⟨ψ.through ((PartialHom.total f).comp (.into (H i))) (H i) (kills.mono ?_), fun t => ?_⟩)
      · rintro g ⟨-, k, hk, one⟩
        exact e.ge ⟨k, one, hk⟩
      · obtain ⟨g, hg, maps⟩ := onto t
        exact ⟨f ⟨g, hg⟩, trivial, g, hg, ⟨⟨g, hg⟩, rfl, rfl⟩, maps⟩
  exact (all l le_rfl).not_kills fun g hg t maps => ψ.eq_one (Subgroup.mem_bot.1 (last.le hg) ▸ maps)

/-- The quotient by a maximal proper normal subgroup is simple. -/
theorem exists_simple_quotient (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) := by
  obtain ⟨N, ⟨normal, proper⟩, maximal⟩ :=
    exists_maximal_of_wellFoundedGT (fun N : Subgroup G => N.Normal ∧ N ≠ ⊤) ⟨⊥, inferInstance, bot_ne_top⟩
  have := QuotientGroup.nontrivial_iff.2 proper
  have inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  refine ⟨N, normal, ⟨fun M hM => or_iff_not_imp_right.2 fun proper => inj ?_⟩⟩
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have le := QuotientGroup.le_comap_mk' N M
  exact le_antisymm (maximal ⟨hM.comap _, inj.ne proper⟩ le) le

/-- `N` is a normal subgroup of `H`, and the quotient is simple. -/
def IsCompositionStep (H N : Subgroup G) : Prop :=
  N ≤ H ∧ ∃ _ : (N.subgroupOf H).Normal, IsSimpleGroup (H ⧸ N.subgroupOf H)

/-- Every subgroup of a finite group has a composition series. -/
theorem exists_compositionSeries [Finite G] : ∀ K : Subgroup G,
    ∃ (l : ℕ) (H : ℕ → Subgroup G), H 0 = K ∧ H l = ⊥ ∧ ∀ i < l, IsCompositionStep (H i) (H (i + 1)) := by
  by_contra no
  obtain ⟨K, bad, least⟩ := exists_minimal_of_wellFoundedLT _ (not_forall.1 no)
  rcases K.bot_or_nontrivial with rfl | _
  · exact bad ⟨0, fun _ => ⊥, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨N, normal, simple⟩ := exists_simple_quotient K
  obtain ⟨M, le, rfl⟩ : ∃ M ≤ K, M.subgroupOf K = N :=
    ⟨_, Subgroup.map_subtype_le N, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective N⟩
  have smaller : ¬K ≤ M := fun ge =>
    let ⟨k, hk⟩ := QuotientGroup.exists_mk.1 (exists_ne (1 : K ⧸ M.subgroupOf K))
    hk ((QuotientGroup.eq_one_iff k).2 (Subgroup.mem_subgroupOf.2 (ge k.2)))
  obtain ⟨l, H, rfl, last, step⟩ := not_not.1 (mt (least · le) smaller)
  refine bad ⟨l + 1, fun | 0 => K | i + 1 => H i, rfl, last, ?_⟩
  rintro (_ | i) hi
  exacts [⟨le, normal, simple⟩, step i (by omega)]

theorem IsCompositionStep.exists_ker {H N : Subgroup G} (h : IsCompositionStep H N)
    (embeds : ∀ [(N.subgroupOf H).Normal], ∃ ι : H ⧸ N.subgroupOf H →* Perm (Fin d), Function.Injective ι) :
    ∃ f : H →* Perm (Fin d), N = f.ker.map H.subtype := by
  obtain ⟨le, _, -⟩ := h
  obtain ⟨ι, inj⟩ := @embeds ‹_›
  refine ⟨ι.comp (QuotientGroup.mk' _), ?_⟩
  rw [← MonoidHom.comap_ker, ι.ker_eq_bot_iff.2 inj, MonoidHom.comap_bot, QuotientGroup.ker_mk',
    Subgroup.subgroupOf_map_subtype, inf_eq_left.2 le]

theorem isSection_quotient (H : Subgroup G) (N : Subgroup H) [N.Normal] : IsSection (H ⧸ N) G :=
  ⟨H, _, QuotientGroup.mk'_surjective N⟩

/-- Conversely, if all the simple sections are sections of `S_d`, then a composition series is such a chain. -/
theorem inGamma_of_sections [Finite G]
    (h : ∀ (T : Type) [Group T] [IsSimpleGroup T], IsSection T G → IsSection T (Perm (Fin d))) : InGamma d G := by
  obtain ⟨l, H, first, last, step⟩ := exists_compositionSeries (⊤ : Subgroup G)
  refine ⟨l, H, first, last, fun i hi => ?_⟩
  obtain ⟨-, _, _⟩ := step i hi
  exact (step i hi).exists_ker (h _ (isSection_quotient (H i) ((H (i + 1)).subgroupOf (H i)))).exists_injective

theorem IsSection.inGamma [Finite K] (s : IsSection K G) (h : InGamma d G) : InGamma d K :=
  inGamma_of_sections fun _ _ _ s' => h.isSection (s'.trans s)

theorem MadeOf.inGamma [Finite G] (h : MadeOf G K Q) (hK : InGamma d K) (hQ : InGamma d Q) : InGamma d G :=
  inGamma_of_sections fun T _ _ s => (h T s).elim hK.isSection hQ.isSection

theorem InGamma.mono [Finite G] (h : InGamma d G) (le : d ≤ d') : InGamma d' G :=
  inGamma_of_sections fun _ _ _ s => (h.isSection s).trans (isSection_perm (by rwa [Nat.card_fin]))

theorem inGamma_of_degree_le {Y : Type} [Finite Y] (P : Subgroup (Perm Y)) (h : Nat.card Y ≤ d) : InGamma d P :=
  inGamma_of_sections fun _ _ _ s => (s.trans (isSection_subgroup P)).trans (isSection_perm h)

/-- So a run on a group in `Γ_d` makes no query on more than `d` points. -/
theorem InGamma.thickness_le [Finite G] (h : InGamma d G) : thickness G ≤ max d 4 :=
  GraphIsomorphism.thickness_le (le_max_right ..) fun _ _ _ s => (h.isSection s).le_thickness.trans <|
    thickness_le_of_card_le (le_max_right ..) <| by
      rw [Nat.card_perm, Nat.card_fin]
      exact Nat.factorial_le (le_max_left ..)

end Abstract

/-- A group with small orbits, such as a Young subgroup with small classes, is in `Γ_d`. -/
theorem inGamma_induced_of_card_orb_le {A X : Type} [Group A] [Finite A] [MulAction A X] [Fintype X] {G : Subgroup A}
    {S : Finset X} {d : ℕ} (h : ∀ p ∈ S, (orb G p).card ≤ d) : InGamma d (induced G S) :=
  inGamma_of_sections fun _ _ _ s =>
    let ⟨p, hp, s⟩ := s.exists_orb
    (s.trans (isSection_subgroup _)).trans (isSection_perm (by rw [Nat.card_eq_finsetCard]; exact h p hp))

/-- Cameron's theorem is the case `d = m` of the theorem of Grohe, Neuen and Schweitzer. -/
theorem GroheNeuenSchweitzer.cameron (h : GroheNeuenSchweitzer) : Cameron := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun Ω _ _ P primitive => h _ Finite.one_lt_card Ω P primitive (inGamma_of_degree_le P le_rfl)⟩

end GraphIsomorphism
