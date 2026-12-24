import Superlinear.Statements
import Superlinear.Diagonalization
import Superlinear.Halving.ManyStages

/-! # Signed sums cannot move data cheaply (Part II)

A repetitive sum cannot be written as a few sums of half its size, because one sum can run many smaller ones and add
1/2. Yet most of a halving can be done outright: bundle the bits into thick wires, rewrite the crossings until most bits
are gone, and spread the rest evenly.

Only two things are then wrong with the result. Its nodes have too many wires, which cheap translations would repair.
And its nodes are large tables, which cheap look-ups would turn back into gates. So one of the two is not cheap.

| Section | Step | Theorem | File |
|:-|:-|:-|:-|
| 8 | halving is impossible | `no_halving` | `Diagonalization` |
| 9 | many approximate calls at once | `productWithin_of_overhead` | `Compaction` |
| 10 | from gates to bundles | `IsArrayCount.bundle_of_short_columns` | `Bundles/FromGates` |
| 10 | from bundles to a network | `bundles_are_networks` | `Bundles/ToNetwork` |
| 11 | saving bits on crossing wires | `crossings_save_bits` | `Saving` |
| 12 | evening out the loads | `loads_can_be_balanced` | `Balancing` |
| 13 | translations restore the degree | `TestsTranslations.degree_can_be_restored` | `Degree` |
| 14 | look-ups lead back to gates | `HasOverheadInBulk.back_to_gates` | `Bundles/BackToGates` |
| 15.1 | Sections 10 to 13 make a stage | `stage_of_translations` | `Halving/Stage` |
| 15.2 | many stages and Section 14 halve a sum | `Stage.halving_of_lookups` | `Halving/ManyStages` |

`Halving/Steps.lean` states the results of Sections 10 to 13 side by side, and is the best file to read next. Its
notions come from `Sums/Easy.lean` and `Networks/Basic.lean`. -/

namespace Superlinear
open Filter

/-- Translations are expensive at all large address lengths, or else look-ups are. We do not know which case holds, and
the exponent for look-ups depends on a stage that we only suppose to exist. This is why the exponent is not determined
(Section 15.3). -/
theorem translations_or_lookups_expensive : ∃ q > 0,
    (∀ᶠ p : ℕ in atTop, ∀ κ, TranslationsHaveOverhead p κ → p < κ ^ q) ∨
    (∀ᶠ p : ℕ in atTop, ∀ κ, LookupsHaveOverhead p κ → p < κ ^ q) := by
  by_cases stage : ∃ a b c, Stage a b c
  · -- If there is a stage, cheap look-ups would give halving, which is impossible.
    obtain ⟨_, _, _, stage⟩ := stage
    obtain ⟨q, q0, halving⟩ := stage.halving_of_lookups
    refine ⟨q, q0, .inr (halving.mono fun p halving κ cheap => Nat.lt_of_not_le fun small => ?_)⟩
    obtain ⟨a, c, halving⟩ := halving κ cheap small
    exact no_halving a c halving
  · -- If there is none, translations are not cheap, since they would give one.
    obtain ⟨q, q0, givesStage⟩ := stage_of_translations
    refine ⟨q, q0, .inl (givesStage.mono fun p givesStage κ cheap => Nat.lt_of_not_le fun small => ?_)⟩
    exact stage (givesStage κ cheap small)

/-- **Theorem 7.8.** The proof does not use that the address length is a multiple of 129. -/
theorem no_cheap_data_movement : NoCheapDataMovement := by
  obtain ⟨q, q0, expensive⟩ := translations_or_lookups_expensive
  have both : ∀ᶠ p : ℕ in atTop, ∀ κ, LookupsHaveOverhead p κ → TranslationsHaveOverhead p κ → p < κ ^ q :=
    expensive.elim (·.mono fun _ translations κ _ => translations κ) (·.mono fun _ lookups κ cheap _ => lookups κ cheap)
  refine ⟨(q : ℝ)⁻¹, by positivity, both.mono fun p both _ κ lookups translations => ?_⟩
  rw [Real.rpow_inv_lt_iff_of_pos p.cast_nonneg κ.cast_nonneg (Nat.cast_pos.2 q0)]
  exact_mod_cast both κ lookups translations

end Superlinear
