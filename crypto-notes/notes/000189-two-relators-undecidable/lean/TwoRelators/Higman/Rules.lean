import TwoRelators.Groups.HNN

/-!
# Finitely many relations can enforce a rule of inference

Two homomorphisms `α, β : Δ → G` describe a *rule*: if `α δ = 1`, then `β δ = 1`. This is infinitely many implications,
but two stable letters enforce them all. In `G × Δ`, the first letter conjugates `(α δ, 1)` to `(1, δ)`, and the second
conjugates that to `(β δ, δ)`. It is enough to say so for the generators of `Δ`. And a quotient of `G` that obeys the rule
already is not harmed, because the base of an HNN extension embeds.

So a group whose relations are derived by finitely many rules embeds in a finitely presented group.
-/

namespace TwoRelators.Higman

open Function Subgroup
open Group (IsFinitelyPresented)

variable {ι Δ G : Type} [Group Δ] [Group G]

/-- `N` is the kernel of a homomorphism to a finitely presented group. That is, finitely many relations in a larger alphabet
impose exactly the relations `N`. -/
def Imposable (N : Subgroup G) : Prop := ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (ζ : G →* Z), ζ.ker = N

theorem Imposable.normal {N : Subgroup G} (h : Imposable N) : N.Normal := by
  obtain ⟨Z, _, _, ζ, rfl⟩ := h
  infer_instance

theorem Imposable.comap {N : Subgroup G} (h : Imposable N) (φ : Δ →* G) : Imposable (N.comap φ) := by
  obtain ⟨Z, _, hZ, ζ, rfl⟩ := h
  exact ⟨Z, _, hZ, ζ.comp φ, rfl⟩

theorem Imposable.embeds {N : Subgroup G} [N.Normal] (h : Imposable N) :
    ∃ (Z : Type) (_ : Group Z), IsFinitelyPresented Z ∧ Embeds (G ⧸ N) Z := by
  obtain ⟨Z, _, hZ, ζ, rfl⟩ := h
  exact ⟨Z, _, hZ, _, QuotientGroup.kerLift_injective ζ⟩

theorem imposable_of_finite [IsFinitelyPresented G] {T : Set G} (hT : T.Finite) : Imposable (normalClosure T) :=
  ⟨_, _, .quotient (normalClosure T) ⟨T, hT, rfl⟩, QuotientGroup.mk' _, QuotientGroup.ker_mk' _⟩

variable [IsFinitelyPresented Δ] [IsFinitelyPresented G]

/-- If `G / M` obeys a rule, then it embeds in a quotient of a finitely presented group all of whose quotients obey it. -/
theorem enforce_rule {M : Subgroup G} (hM : M.Normal) (α β : Δ →* G) (rule : ∀ δ, α δ ∈ M → β δ ∈ M) :
    ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (ζ : G →* Z),
      (∃ M' : Subgroup Z, M'.Normal ∧ ∀ g, ζ g ∈ M' ↔ g ∈ M) ∧
      ∀ N : Subgroup Z, N.Normal → ∀ δ, ζ (α δ) ∈ N → ζ (β δ) ∈ N := by
  obtain ⟨Z₁, _, _, ζ₁, s₁, M₁, _, faithful₁, first⟩ :=
    exists_conjugator_modulo (α.prod 1) (.inr G Δ) (M.prod (M.comap α)) (by simp [mem_prod])
  obtain ⟨Z₂, _, hZ, ζ₂, s₂, M₂, normal, faithful₂, second⟩ :=
    exists_conjugator_modulo (ζ₁.comp (.inr G Δ)) (ζ₁.comp (β.prod (.id Δ))) M₁ (by simpa [faithful₁, mem_prod] using rule)
  refine ⟨Z₂, _, hZ, (ζ₂.comp ζ₁).comp (.inl G Δ), ⟨M₂, normal, by simp [faithful₁, faithful₂, mem_prod]⟩,
    fun N hN δ h => ?_⟩
  have h₁ : ζ₁ (MonoidHom.inr G Δ δ) ∈ N.comap ζ₂ := first δ ▸ (hN.comap ζ₂).conj_mem' _ h s₁
  have h₂ : ζ₂ (ζ₁.comp (β.prod (.id Δ)) δ) ∈ N := second δ ▸ hN.conj_mem' _ h₁ s₂
  have : (β δ, δ) / (1, δ) ∈ N.comap (ζ₂.comp ζ₁) := div_mem h₂ h₁
  simpa using this

/-- The same for finitely many rules, which are enforced one after the other. -/
theorem enforce_rules {M : Subgroup G} (hM : M.Normal) (α β : ι → Δ →* G) (rules : ∀ i δ, α i δ ∈ M → β i δ ∈ M)
    (s : Finset ι) : ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (ζ : G →* Z),
      (∃ M' : Subgroup Z, M'.Normal ∧ ∀ g, ζ g ∈ M' ↔ g ∈ M) ∧
      ∀ N : Subgroup Z, N.Normal → ∀ i ∈ s, ∀ δ, ζ (α i δ) ∈ N → ζ (β i δ) ∈ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G, _, ‹_›, .id G, ⟨M, hM, fun _ => .rfl⟩, by simp⟩
  | insert i s _ ih =>
    obtain ⟨Z, _, _, ζ, ⟨M', hM', faithful⟩, old⟩ := ih
    obtain ⟨Z', _, hZ', ζ', ⟨M'', hM'', faithful'⟩, new⟩ :=
      enforce_rule hM' (ζ.comp (α i)) (ζ.comp (β i)) (by simpa [faithful] using rules i)
    exact ⟨Z', _, hZ', ζ'.comp ζ, ⟨M'', hM'', fun g => (faithful' _).trans (faithful g)⟩,
      fun N hN => (Finset.forall_mem_insert ..).2 ⟨new N hN, old _ (hN.comap ζ')⟩⟩

/-- **Relations that are derived by finitely many rules, from the images of imposable relations, are imposable.** -/
theorem Imposable.derive [Fintype ι] {N₀ : Subgroup Δ} {N : Subgroup G} (h : Imposable N₀) (ψ : Δ →* G)
    (α β : ι → Δ →* G)
    (least : IsLeast {N : Subgroup G | N.Normal ∧ (∀ δ ∈ N₀, ψ δ ∈ N) ∧ ∀ i δ, α i δ ∈ N → β i δ ∈ N} N) :
    Imposable N := by
  obtain ⟨K, _, _, κ, rfl⟩ := h
  obtain ⟨⟨hN, start, rules⟩, least⟩ := least
  -- In `K × G`, one more rule passes the relations of `K` on to `G`.
  obtain ⟨Z, _, hZ, ζ, ⟨M, -, faithful⟩, enforced⟩ := enforce_rules (M := (⊥ : Subgroup K).prod N) inferInstance
    (fun i : Option ι => i.elim (κ.prod 1) fun i => .prod 1 (α i)) (fun i => .prod 1 (i.elim ψ β))
    (fun | none => fun δ h => ⟨one_mem _, start δ (mem_bot.1 h.1)⟩ | some i => fun δ h => ⟨one_mem _, rules i δ h.2⟩)
    .univ
  have enforced i := enforced ⊥ inferInstance i (Finset.mem_univ i)
  exact ⟨Z, _, hZ, ζ.comp (.inr K G), le_antisymm
    (fun g (hg : ζ (1, g) = 1) => ((faithful (1, g)).1 (hg ▸ one_mem M)).2)
    (least ⟨inferInstance, fun δ (hδ : κ δ = 1) => enforced none δ (by simp [hδ, ← Prod.one_eq_mk]),
      fun i => enforced (some i)⟩)⟩

/-- The images of imposable relations are imposable. -/
theorem Imposable.map {N : Subgroup Δ} (h : Imposable N) (ψ : Δ →* G) : Imposable (normalClosure (ψ '' N)) :=
  h.derive (ι := Empty) ψ nofun nofun
    ⟨⟨inferInstance, fun δ hδ => subset_normalClosure ⟨δ, hδ, rfl⟩, nofun⟩,
      fun _ ⟨_, h, _⟩ => normalClosure_le_normal (Set.image_subset_iff.2 h)⟩

end TwoRelators.Higman
