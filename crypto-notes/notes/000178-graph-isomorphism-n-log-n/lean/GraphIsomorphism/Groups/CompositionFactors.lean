import GraphIsomorphism.Groups.Gamma

/-! The class `Γ_d` of the statements is the class of the textbooks. -/

noncomputable section

namespace GraphIsomorphism

open Equiv

/-- A finite group is in `Γ_d` if and only if it has a composition series whose factors are isomorphic to subgroups of
`S_d`. -/
theorem inGamma_iff_compositionFactors (d : ℕ) (G : Type) [Group G] [Finite G] :
    InGamma d G ↔ ∃ (l : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H l = ⊥ ∧ ∀ i < l, H (i + 1) ≤ H i ∧
      ∃ _ : ((H (i + 1)).subgroupOf (H i)).Normal, IsSimpleGroup (H i ⧸ (H (i + 1)).subgroupOf (H i)) ∧
        ∃ ι : H i ⧸ (H (i + 1)).subgroupOf (H i) →* Perm (Fin d), Function.Injective ι := by
  constructor
  · intro h
    obtain ⟨l, H, first, last, step⟩ := exists_compositionSeries (⊤ : Subgroup G)
    refine ⟨l, H, first, last, fun i hi => ?_⟩
    obtain ⟨le, normal, simple⟩ := step i hi
    exact ⟨le, normal, simple, (h.isSection (isSection_quotient (H i) ((H (i + 1)).subgroupOf (H i)))).exists_injective⟩
  · rintro ⟨l, H, first, last, step⟩
    refine ⟨l, H, first, last, fun i hi => ?_⟩
    obtain ⟨le, normal, simple, embeds⟩ := step i hi
    exact IsCompositionStep.exists_ker ⟨le, normal, simple⟩ embeds

end GraphIsomorphism
