import TwoRelators.Groups.FinitelyPresented

/-!
# HNN extensions along two embeddings

Mathlib has HNN extensions, with Britton's lemma and the fact that the base group embeds. The two subgroups that the stable
letter conjugates will always be given to us as the images of two embeddings `α` and `β` of one group.
-/

namespace TwoRelators

open Function Monoid Monoid.Coprod
open HNNExtension (of t)
open Group (IsFinitelyPresented)

variable {C G H : Type} [Group C] [Group G] [Group H] {α β : C →* G}

/-- The HNN extension `⟨G, t ∣ (α c)^t = β c⟩`. -/
abbrev HNN (hα : Injective α) (hβ : Injective β) : Type :=
  HNNExtension G β.range α.range ((MonoidHom.ofInjective hβ).symm.trans (MonoidHom.ofInjective hα))

theorem HNN.of_conj_t (hα : Injective α) (hβ : Injective β) (c : C) : of (α c) ^ᶜ (t : HNN hα hβ) = of (β c) := by
  rw [conj_eq_iff, ← MonoidHom.ofInjective_apply hβ, HNNExtension.t_mul_of]
  simp [MonoidHom.ofInjective_apply]

theorem HNN.exists_lift (hα : Injective α) (hβ : Injective β) (φ : G →* H) (s : H) (h : ∀ c, φ (α c) ^ᶜ s = φ (β c)) :
    ∃ ψ : HNN hα hβ →* H, (∀ g, ψ (of g) = φ g) ∧ ψ t = s :=
  ⟨HNNExtension.lift φ s <| (MonoidHom.ofInjective hβ).surjective.forall.2 fun c => by
    simpa [MonoidHom.ofInjective_apply] using (conj_eq_iff.1 (h c)).symm, by simp⟩

variable [IsFinitelyPresented G] [Group.FG C]

variable (α β) in
/-- Adding a letter that conjugates `α` to `β` gives a finitely presented group. If the two have the same kernel modulo `M`,
then `G / M` embeds in a quotient of that group, because it embeds in its own HNN extension. -/
theorem exists_conjugator_modulo (M : Subgroup G) [M.Normal] (h : ∀ c, α c ∈ M ↔ β c ∈ M) :
    ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (ζ : G →* Z) (s : Z) (M' : Subgroup Z) (_ : M'.Normal),
      (∀ g, ζ g ∈ M' ↔ g ∈ M) ∧ ∀ c, ζ (α c) ^ᶜ s = ζ (β c) := by
  have injective (γ : C →* G) (h : ∀ c, α c ∈ M ↔ γ c ∈ M) : Injective (QuotientGroup.map (M.comap α) M γ fun c => (h c).1) :=
    (injective_iff_map_eq_one _).2 <| QuotientGroup.forall_mk.2 fun c hc =>
      (QuotientGroup.eq_one_iff c).2 ((h c).2 ((QuotientGroup.eq_one_iff (γ c)).1 hc))
  have hα := injective α fun _ => .rfl
  have hβ := injective β h
  have holds (c : C) : of (α c : G ⧸ M) ^ᶜ (t : HNN hα hβ) = of (β c : G ⧸ M) := HNN.of_conj_t hα hβ c
  let s : G ∗ Multiplicative ℤ := inr (.ofAdd 1)
  obtain ⟨Z, _, hZ, π, ψ, -, relation, factors⟩ := exists_finitelyPresented_factor ((conjHom s).comp (inl.comp α))
    (inl.comp β) (Coprod.lift (of.comp (QuotientGroup.mk' M)) (zpowersHom (HNN hα hβ) t))
    (by simpa [s] using holds)
  exact ⟨Z, _, hZ, π.comp inl, π s, ψ.ker, inferInstance,
    fun g => by simp [factors, map_eq_one_iff _ (HNNExtension.of_injective _)], by simpa using relation⟩

/-- Two embeddings of a finitely generated group in a finitely presented group become conjugate in a larger one. -/
theorem exists_conjugator (hα : Injective α) (hβ : Injective β) :
    ∃ (Z : Type) (_ : Group Z) (_ : IsFinitelyPresented Z) (ζ : G →* Z) (s : Z),
      Injective ζ ∧ ∀ c, ζ (α c) ^ᶜ s = ζ (β c) := by
  obtain ⟨Z, _, hZ, ζ, s, M, -, faithful, relation⟩ := exists_conjugator_modulo α β ⊥ (by simp [map_eq_one_iff, hα, hβ])
  exact ⟨Z, _, hZ, ζ, s, (injective_iff_map_eq_one ζ).2 fun g hg => (faithful g).1 (hg ▸ one_mem M), relation⟩

end TwoRelators
