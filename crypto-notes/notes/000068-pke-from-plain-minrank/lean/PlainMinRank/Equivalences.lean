import PlainMinRank.Primitives
import PlainMinRank.Region
import PlainMinRank.Shapes
import PlainMinRank.Statements
import PlainMinRank.Uniform

/-!
# The circle of reductions

```
one point with few matrices
            ↓ Primitives
  (d) the three primitives    — Uniform →    (c) uniform instances of all shapes
            ↑ Region                                      ↓ Shapes
  (e) MinRank throughout Ω    ←———————————   (b) support learning throughout Ω
```
The arrows are labelled with the files that prove them. `Primitives` and `Region` design distributions with hidden structure, and
`Uniform` washes the structure out.
-/

namespace PlainMinRank

variable {𝒞 : Circuits} {level : Growth}

/-- (d) implies (c), since no level of hardness notices the polynomial loss of Theorem 7.3. -/
theorem PrimitivesExist.all_shapes (primitives : PrimitivesExist 𝒞 level) (C : ℕ) (e : ℝ) (he : 0 < e) :
    level.holds (𝒞.AllShapesAreHard C e) := by
  obtain ⟨κ, primitives⟩ := primitives
  obtain ⟨B, C₀, hB, reduction⟩ := designed_to_uniform 𝒞 κ C e he
  refine Growth.holds_of_eventually (Lossy.absorb C₀ ?_)
  filter_upwards [(Lossy.tendsto level.budgets).eventually reduction, Lossy.pos (f := level.budgets), level.small hB,
    Lossy.enlarge C₀ (Growth.eventually_of_holds (primitives B hB) fun _ _ _ _ _ h => h.mono)]
    with x reduction pos small primitives
  rw [Nat.cast_pow]
  exact reduction x.S x.ε pos.1 small primitives

/-- (b) implies (e). The point is hard already with one noisy codeword. -/
theorem region_of_supportLearning
    (hard : ∀ x y z, InRegion x y → 0 ≤ z → z < x + y - 1 → Hard 𝒞 level (supportLearningAt x y z)) : RegionIsHard 𝒞 level :=
  fun x y point => (hard x y 0 point le_rfl (by linarith [point.2.2.1, point.2.2.2])).one_codeword

/-- (d) implies (e). -/
theorem PrimitivesExist.region (primitives : PrimitivesExist 𝒞 level) : RegionIsHard 𝒞 level :=
  region_of_supportLearning (supportLearning_of_all_shapes primitives.all_shapes)

/-- One point of high rank, just above the line, implies (d). -/
theorem primitives_of_high_point {y ε : ℝ} (high : 4 / 5 ≤ y) (lt : y < 1) (pos : 0 < ε) (near : ε ≤ 1 / 2 ^ 1330)
    (hard : HardAtPowersOfTwo 𝒞 level (minRankAt ((2 + ε) * (1 - y)) y)) : PrimitivesExist 𝒞 level := by
  obtain ⟨ρ, lam, g₀, -, -, pads⟩ := pads_of_high_point high lt pos.le near
  have small : ε ≤ 1 := near.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (pow_nonneg zero_le_two _))
  clear near
  exact hard.primitivesExist_of_pads (by nlinarith) (by linarith) lt fun l _ => pads l

theorem inRegion_high_point {y ε : ℝ} (high : 4 / 5 ≤ y) (lt : y < 1) (pos : 0 < ε) : InRegion ((2 + ε) * (1 - y)) y :=
  have above := mul_pos pos (sub_pos.2 lt)
  ⟨by linarith, by linarith, lt, by linarith⟩

/-- (e) implies (d), since Ω contains such a point. -/
theorem RegionIsHard.primitives (region : RegionIsHard 𝒞 level) : PrimitivesExist 𝒞 level := by
  obtain ⟨ε, pos, near⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ^ 1330 := ⟨_, one_div_pos.2 (pow_pos two_pos _), le_rfl⟩
  have lt : (4 / 5 : ℝ) < 1 := by norm_num
  exact primitives_of_high_point le_rfl lt pos near (region _ _ (inRegion_high_point le_rfl lt pos)).atPowersOfTwo

/-- **Theorem 1.2.** -/
theorem one_point_gives_region : OnePointGivesRegion := fun _ _ _ _ few hard =>
  (primitives_of_fewMatrices few hard.atPowersOfTwo).region

/-- **Theorem 1.3.** -/
theorem region_gives_support_learning : RegionGivesSupportLearning := fun _ _ region =>
  supportLearning_of_all_shapes region.primitives.all_shapes

/-- **Theorem 14.1.** -/
theorem region_is_one_assumption : RegionIsOneAssumption := fun _ _ _ _ high lt pos near =>
  ⟨fun hard => (primitives_of_high_point high lt pos near hard.atPowersOfTwo).region,
    fun region => region _ _ (inRegion_high_point high lt pos)⟩

/-- **Theorem 7.1.** For statement (a), take the point `(0.8, 0.9)` of Ω with `z = 0.5`. -/
theorem equivalences : Equivalences := fun 𝒞 level => by
  have support (primitives : PrimitivesExist 𝒞 level) := supportLearning_of_all_shapes primitives.all_shapes
  refine ⟨⟨fun primitives => ?_, fun ⟨_, _, _, hx, few, hy, lt, many, hard⟩ => ?_⟩,
    ⟨support, fun hard => (region_of_supportLearning hard).primitives⟩,
    ⟨PrimitivesExist.all_shapes, fun hard => (region_of_supportLearning (supportLearning_of_all_shapes hard)).primitives⟩,
    PrimitivesExist.region, RegionIsHard.primitives⟩
  · refine ⟨0.8, 0.9, 0.5, ?_, ?_, ?_, ?_, ?_, support primitives _ _ _ ?_ ?_ ?_⟩ <;> norm_num [InRegion]
  · exact primitives_of_supportLearning hx few hy lt many hard.atPowersOfTwo

theorem powers_of_two_suffice : PowersOfTwoSuffice := fun _ _ =>
  ⟨fun _ _ _ => primitives_of_supportLearning, fun _ _ => primitives_of_fewMatrices, fun _ _ => primitives_of_high_point⟩

end PlainMinRank
