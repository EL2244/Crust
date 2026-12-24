import PlainMinRank.Definitions.Primitives

/-! # The exact statements of Parts II to IV -/

noncomputable section
namespace PlainMinRank
open Filter

/-- **Theorem 7.3,** with the polynomial loss of Corollary 18.1(a). Designed distributions make uniform instances hard. -/
def DesignedToUniform : Prop :=
  ∀ (𝒞 : Circuits) κ C e, 0 < e → ∃ B C₀ : ℕ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ S ε,
    0 < S → 1 / 2 ^ 2 ^ (Nat.log 2 t / B) ≤ ε →
    𝒞.HasPrimitives κ B (Nat.log 2 t) (t ^ C₀ * S) ε → 𝒞.AllShapesAreHard C e t S (t ^ C₀ * ε)

/-- **Theorem 7.3,** with its bound on the size of the pads: their matrices need at most `t ^ (15C)` rows. The conclusion has `3C`
because the paper allows `t ^ (3C)` public matrices. -/
def SmallPadsSuffice : Prop :=
  ∀ (𝒞 : Circuits) (κ : Constants) C e, 0 < C → 0 < e → ∃ B C₀ : ℕ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ S ε,
    let N := Nat.log 2 t
    0 < S → 1 / 2 ^ 2 ^ (N / B) ≤ ε →
    𝒞.HasCommonSupportPads κ.ρ κ.lam N (N / B) (15 * C * N) (t ^ C₀ * S) ε →
    (∀ l, N / B ≤ l → l ≤ N → 𝒞.HasPlantedSystem κ.μ κ.γ l (t ^ C₀ * S) ε) →
    (∃ M ≤ 2 ^ (N / B), 𝒞.HasHintingCircuits κ.c M N (t ^ C₀ * S) ε) →
    𝒞.AllShapesAreHard (3 * C) e t S (t ^ C₀ * ε)

/-- **Theorem 7.1,** with its converse from Theorem 14.1. Its statements (a), (b), (c) and (e) are each equivalent to (d),
the existence of the primitives. -/
def Equivalences : Prop :=
  ∀ 𝒞 level,
    (PrimitivesExist 𝒞 level ↔
      ∃ x y z, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ x / 2 < z ∧ Hard 𝒞 level (supportLearningAt x y z)) ∧
    (PrimitivesExist 𝒞 level ↔
      ∀ x y z, InRegion x y → 0 ≤ z → z < x + y - 1 → Hard 𝒞 level (supportLearningAt x y z)) ∧
    (PrimitivesExist 𝒞 level ↔ ∀ C e, 0 < e → level.holds (𝒞.AllShapesAreHard C e)) ∧
    (PrimitivesExist 𝒞 level ↔ RegionIsHard 𝒞 level)

/-- The hypotheses of **Theorems 7.1(a), 7.2 and 14.1** are needed only for the sizes that are powers of two. -/
def PowersOfTwoSuffice : Prop :=
  ∀ 𝒞 level,
    (∀ x y z, 0 < x → x < 1 → 0 < y → y < 1 → x / 2 < z →
      HardAtPowersOfTwo 𝒞 level (supportLearningAt x y z) → PrimitivesExist 𝒞 level) ∧
    (∀ x y, FewMatrices x y → HardAtPowersOfTwo 𝒞 level (minRankAt x y) → PrimitivesExist 𝒞 level) ∧
    (∀ y ε : ℝ, 4 / 5 ≤ y → y < 1 → 0 < ε → ε ≤ 1 / 2 ^ 1330 →
      HardAtPowersOfTwo 𝒞 level (minRankAt ((2 + ε) * (1 - y)) y) → PrimitivesExist 𝒞 level)

/-- **Theorem 14.2(i).** The region extends to rectangular matrices. -/
def RegionExtendsToRectangles : Prop :=
  ∀ 𝒞 level, PrimitivesExist 𝒞 level ↔ RectangularRegionIsHard 𝒞 level

/-- **Theorem 14.2(ii).** Three problems on rectangular matrices are also equivalent to the primitives. -/
def ThreeRectangularProblems : Prop :=
  ∀ 𝒞 level, PrimitivesExist 𝒞 level ↔
    (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 100) (n ^ 300) (n ^ 350) (n ^ 26)) ∧
    (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 329 / 4) (3 * n ^ 294 / 32) (n ^ 36) (n ^ 294 / 32)) ∧
    (HardAtPowersOfTwo 𝒞 level fun n => minRank (n ^ 300) (n ^ 365) (n ^ 75) (n ^ 297))

/-- **Theorem 21.2.** Pads on single matrices can replace pads on families. -/
def SingleMatricesSuffice : Prop :=
  ∀ 𝒞 level, PrimitivesExist 𝒞 level ↔ SingleMatrixPrimitivesExist 𝒞 level

/-- **Theorem 24.1,** with a polynomial loss. A generator that a small branching program computes can replace the planted
systems. The number `ξ` may grow with `t`. -/
def GeneratorReplacesPlantedSystems : Prop :=
  ∀ (𝒞 : Circuits) c C e, 2 ≤ c → 0 < e → ∃ B C₀ : ℕ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ S ε ξ dmin M L d,
    0 < S → 1 / 2 ^ 2 ^ (Nat.log 2 t / B) ≤ ε → 2 ≤ ξ → 3 ≤ L → B * (ξ ^ 48 * L ^ 4 * d) ≤ Nat.log 2 t →
    𝒞.HasPadsAndHints ξ c (Nat.log 2 t) dmin M (t ^ C₀ * S) ε → 𝒞.HasProgramGenerator dmin L d (t ^ C₀ * S) ε →
    𝒞.AllShapesAreHard C e t S (t ^ C₀ * ε)

end PlainMinRank
