import MinRankToLPN.Definitions

/-!
# The theorems

`𝒞` ranges over classical circuits and quantum circuits, and `level` over polynomial, quasi-polynomial and subexponential
hardness. A problem is `Hard` if such circuits cannot tell its instances from uniform strings.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Shared

/-- The hypothesis of Theorem 1.1. MinRank is hard (a) at one point with `x < 1` and `x + 2y < 2`, or (b) at every point with
`x + 2y > 2`. -/
def MinRankIsHard (𝒞 : Circuits) (level : Growth) : Prop :=
  (∃ x y, FewMatrices x y ∧ Hard 𝒞 level (minRankAt x y)) ∨ RegionIsHard 𝒞 level

/-- **Theorem 1.1.** If MinRank is hard, then so is LPN at every constant noise rate, with any polynomial number of equations. -/
def MinRankImpliesLPN : Prop :=
  ∀ 𝒞 level, MinRankIsHard 𝒞 level →
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ D, PolyBounded D → Hard 𝒞 level fun k => (lpn k (D k) η).sample

/-- **Corollary 8.2.** The same holds over fields of characteristic two whose elements have polynomially many bits. -/
def MinRankImpliesFieldLPN : Prop :=
  ∀ 𝒞 level, MinRankIsHard 𝒞 level →
    ∀ K : ℕ → BinaryField, (PolyBounded fun k => (K k).degree) →
    ∀ π : ℝ, 0 < π → π < 1 → ∀ D, PolyBounded D → Hard 𝒞 level fun k => (K k).lpn k (D k) π

/-!
## Consequences for classical circuits of polynomial size

These use the library's form of the LPN assumption, which allows any polynomial number of equations.
-/

/-- **The example of the front page.** An efficient attack on LPN at any one constant noise rate gives one on MinRank with
`n ^ (3 / 4)` unknowns and rank `√n`. For quantum circuits this is a case of Theorem 1.1. -/
def AnAttackOnLPNBreaksMinRank : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 →
    ¬DecisionLPN Polynomially (fun _ => η) → ¬Hard .classical .polynomial (minRankAt (3 / 4) (1 / 2))

/-- Such an attack also gives circuits that find the secret of MinRank with non-negligible probability, at every point of
hypothesis (a). -/
def AnAttackOnLPNFindsTheSecret : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 →
    ¬DecisionLPN Polynomially (fun _ => η) → ∀ x y, FewMatrices x y → ¬SecretIsHardToFind .polynomial x y

/-- **The chain of Section 1.** MinRank with `x + 2y > 2` lies between LPN at the rate `k ^ (-δ)` and LPN at constant rates. -/
def MinRankLiesBetween : Prop :=
  (∀ δ : ℝ, 0 < δ → DecisionLPN Polynomially (fun k => (k : ℝ) ^ (-δ)) → RegionIsHard .classical .polynomial) ∧
  (RegionIsHard .classical .polynomial → ∀ η : ℝ, 0 < η → η < 1 / 2 → DecisionLPN Polynomially fun _ => η)

end MinRankToLPN
