import EssentialCovers.Statements
import EssentialCovers.UpperBound
import EssentialCovers.CrowdedSet
import EssentialCovers.LowerBound
import EssentialCovers.WhyTwo.Clauses
import EssentialCovers.WhyTwo.Terms
import EssentialCovers.WhyTwo.Nonnegative
import EssentialCovers.WhyTwo.Twice
import EssentialCovers.WhyTwo.Layers
import EssentialCovers.Arrangements
import EssentialCovers.Examples

/-! # A proof `foo_bar` of each statement `FooBar` -/

open Finset

namespace EssentialCovers

/-! ## Theorem 1.1 -/

/-- The construction meets the lower bound. -/
theorem characteristic_zero : CharacteristicZero := fun K _ _ n hn =>
  ⟨⟨pairing K n, isEssentialCover_pairing hn, card_pairing⟩, fun _ ⟨_, essential, size⟩ => size ▸ essential.le_card⟩

/-- **Theorem 1.1.** -/
theorem smallest_cover : SmallestCover := characteristic_zero ℝ

theorem smallest_arrangement : SmallestArrangement := fun n hn => by
  simpa only [exists_arrangement_iff] using smallest_cover n hn

theorem smallest_system : SmallestSystem := fun n hn => by
  simpa only [exists_system_iff hn] using smallest_cover n hn

theorem pairing_is_essential : PairingIsEssential := fun _ _ _ hn => ⟨isEssentialCover_pairing hn, card_pairing⟩

/-! ## Section 2 -/

theorem cover_has_crowded_set : CoverHasCrowdedSet := fun _ _ _ _ _ cover =>
  have ⟨J, subset, crowded⟩ := cover.exists_crowded
  ⟨J, subset, crowded.nonempty, crowded⟩

theorem irredundant_cover_is_crowded : IrredundantCoverIsCrowded := fun _ _ _ _ _ => IsCover.crowded

theorem nondegenerate_cover : NondegenerateCover := fun _ _ _ _ hn _ => le_card_of_nondegenerate hn

/-! ## Section 3 -/

theorem tarsi : Tarsi := fun _ _ _ => card_vars_lt_length

theorem cover_iff_product_vanishes : CoverIffProductVanishes := fun _ _ _ _ => by simp only [IsCover, eval_product_eq_zero]

theorem surviving_term_suffices : SurvivingTermSuffices := fun _ _ _ _ _ survives => not_isCover_iff.1 survives.not_isCover

theorem no_cancellation : NoCancellation := fun _ _ => survives_of_nonneg

theorem saxton : Saxton := fun n hn =>
  ⟨⟨layers ℝ n, isEssentialCover_layers hn, layers_nonneg, card_layers⟩,
    fun _ ⟨_, essential, nonneg, size⟩ => size ▸ essential.le_card_of_nonneg nonneg⟩

theorem term_survives_unless_crowded : TermSurvivesUnlessCrowded := fun _ _ _ _ _ uncrowded =>
  have ⟨_, survives⟩ := exists_survives uncrowded
  survives.exists_matching

theorem modulo_primes : ModuloPrimes := by
  intro p prime n hn
  refine ⟨layers_zmod hn ▸ isEssentialCover_layers (by have := prime.out.two_le; omega), ?_⟩
  rw [card_image_of_injective _ sumEquation_injective, card_univ, ZMod.card]

end EssentialCovers
