import AffineExtractors.Election
import AffineExtractors.Lengthening
import AffineExtractors.Parameters
import Shared.Probability.Extractors.Time

/-!
# Most of the entropy, with negligible error

The first few bits of the extractor of Theorem 9.1 are the seed of Trevisan's extractor on the same source. This is
allowed (`IsAffineExtractor.lengthen`) because the first extractor needs only a tenth of the dimension.
-/

namespace AffineExtractors

open Complexity Filter Real

/-- **Corollary 9.9.** -/
theorem long_output : LongOutput := by
  obtain ⟨AExt, explicit, extracts⟩ := polylogarithmic_dimension
  refine ⟨fun n k x =>
    let ν := roughRoot 90 k + 1
    trevisan ν (612 * ν) _ x (resize (23000 * ν ^ 2) (AExt n (roughRoot 40 k) x)),
    by unfold Explicit at *; polytime, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 1000), eventually_suitable] with n hn suitable k large le
  have h := suitable k large
  have dimension := h.dimension
  have entropy := h.entropy
  have seed := (extracts n (roughRoot 40 k) hn ⟨_, rfl⟩ h.chi_le (by omega)).cut_output h.seed
  have seeded := isStrongExtractor_trevisan_long (m := 9 * k / 10) (k := k) h.nu_pos h.input le_rfl (by omega)
  exact ((seed.mono (by omega) le_rfl).lengthen seeded (trevisan_add _ _ _)).mono le_rfl h.total_error

/-- **Negligible error at polylogarithmic dimension.** -/
theorem negligible_error : NegligibleError := by
  obtain ⟨AExt, explicit, extracts⟩ := long_output
  refine ⟨AExt, explicit, fun c => ?_⟩
  filter_upwards [extracts, eventually_negligible c] with n extracts negligible k large le
  exact (extracts k large le).mono le_rfl (negligible k large)

end AffineExtractors
