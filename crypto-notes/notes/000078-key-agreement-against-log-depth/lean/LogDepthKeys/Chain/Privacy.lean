import LogDepthKeys.Chain.Links
import Shared.Probability.Basic

/-! # Privacy by counting (Lemma 7.4) -/

noncomputable section

namespace LogDepthKeys

open Complexity

/-- **Lemma 7.4.** If the encoder uses one coin for each label that it adds, and the new labels determine the coins,
then they are a uniform preimage of the old labels. -/
theorem IsLink.of_encoding {Z ι κ Coins : Type} [Finite ι] [Finite κ] [Nonempty Z] [Finite Coins] [Nonempty Coins]
    {ψ : ι → Z → F2} {φ : κ → Z → F2} {d : (κ → F2) → ι → F2} (E : (ι → F2 × F2) → Coins → κ → F2 × F2)
    (count : Nat.card ((ι → F2) × Coins) = Nat.card (κ → F2))
    (correct : ∀ z pairs ξ, d (labels φ (E pairs ξ) z) = labels ψ pairs z)
    (injective : ∀ z pairs, Function.Injective fun ξ => labels φ (E pairs ξ) z) : IsLink ψ φ d := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  -- The encodings of the constant labels `a` lie in the fibre of `a`. By counting, they fill it.
  obtain ⟨fibre, decoded, distinct⟩ : ∃ fibre : (ι → F2) → Coins → κ → F2,
      (∀ a ξ, d (fibre a ξ) = a) ∧ ∀ a, Function.Injective (fibre a) :=
    ⟨fun a ξ => labels φ (E (fun i => (0, a i)) ξ) z₀,
      fun a ξ => (correct ..).trans (funext fun i => by simp [labels]), fun _ => injective _ _⟩
  have all : Function.Bijective fun p : (ι → F2) × Coins => fibre p.1 p.2 := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, count⟩
    rintro ⟨a, ξ⟩ ⟨a', ξ'⟩ h
    obtain rfl : a = a' := by simpa only [decoded] using congrArg d h
    exact Prod.ext rfl (distinct a h)
  refine ⟨fun a => law (fibre a), ?_, fun pairs => ⟨law (E pairs), fun z => ?_⟩⟩
  · rw [← law_comp (law_bijective all), law_prod]
    simp only [decoded, law_map]
  · have within (ξ) : ∃ ξ', fibre (labels ψ pairs z) ξ' = labels φ (E pairs ξ) z := by
      obtain ⟨⟨a, ξ'⟩, h⟩ := all.2 (labels φ (E pairs ξ) z)
      obtain rfl : a = labels ψ pairs z := by simpa only [decoded, correct] using congrArg d h
      exact ⟨ξ', h⟩
    choose σ hσ using within
    have permutes : Function.Bijective σ :=
      Finite.injective_iff_bijective.1 fun ξ ξ' h => injective z pairs (by simp only [← hσ, h])
    simpa only [hσ, law_map] using law_comp (law_bijective permutes) (fibre (labels ψ pairs z))

end LogDepthKeys
