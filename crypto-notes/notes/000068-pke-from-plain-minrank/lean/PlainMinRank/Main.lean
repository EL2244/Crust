import PlainMinRank.Equivalences
import PlainMinRank.Generator
import PlainMinRank.Rectangular
import PlainMinRank.Scheme
import PlainMinRank.Search
import PlainMinRank.SingleMatrices.Equivalence
import PlainMinRank.SmallPads

/-!
# Encryption from plain MinRank

`Equivalences` closes the circle of reductions, and so proves Theorems 1.2, 1.3, 7.1 and 14.1. This file adds encryption and the
rectangular problems. The remaining statements are proved in the other files that it imports.
-/

namespace PlainMinRank

theorem region_gives_hard_keys : RegionGivesHardKeys := fun _ _ region y pos lt =>
  have thin : ∀ᶠ n : ℕ in Filter.atTop, 64 * power n y ^ 2 + 16 ≤ n ^ 2 := by
    unfold power
    growth
  Scheme.supportLearning_is_hard region.primitives.all_shapes pos lt (thin.mono fun n h => by omega)

/-- **Theorem 2.2, security.** -/
theorem region_gives_secure_scheme : RegionGivesSecureScheme := fun _ _ region _ pos lt =>
  secure_of_all_shapes region.primitives.all_shapes pos lt

theorem region_gives_encryption : RegionGivesEncryption := fun _ region => encryption_of_all_shapes region.primitives.all_shapes

/-- **The title.** -/
theorem encryption_at_any_rank : EncryptionAtAnyRank := fun 𝒞 level x y few hard =>
  region_gives_secure_scheme 𝒞 level (one_point_gives_region 𝒞 level x y few hard)

theorem encryption_from_plain_minRank : EncryptionFromPlainMinRank := fun level x y few search =>
  region_gives_encryption level (one_point_gives_region _ level x y few (search_suffices level x y search))

/-- **Theorem 14.2(i).** -/
theorem region_extends_to_rectangles : RegionExtendsToRectangles := fun _ _ =>
  ⟨fun primitives => rectangles_of_all_shapes primitives.all_shapes,
    fun rectangles => primitives_of_three_problems (three_problems_of_rectangles rectangles)⟩

/-- **Theorem 14.2(ii).** -/
theorem three_rectangular_problems : ThreeRectangularProblems := fun _ _ =>
  ⟨fun primitives => three_problems_of_rectangles (rectangles_of_all_shapes primitives.all_shapes), primitives_of_three_problems⟩

end PlainMinRank
