import MinRankToLPN.Statements

/-! # Several right-hand sides -/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Shared Filter Matrix

/-- **Learning subspace with noise.** There are `D` binary coefficient vectors of length `k`, each with `f` right-hand sides. With
probability `π` all right-hand sides of an equation are replaced by uniform bits. -/
def subspaceWithNoise (k f D : ℕ) (π : ℝ) : Law ((Fin D → Str k) × (Fin D → Str f)) := do
  let A ← unif (Fin D → Str k)
  let secret ← unif (Mat k f)
  let replaced ← (coin π).iid (Fin D)
  let u ← unif (Fin D → Str f)
  return (A, fun i => if replaced i then u i else A i ᵥ* secret)

/-- **Corollary 8.3.** If MinRank is hard, then so is learning subspace with noise, with up to `k ^ (1 - δ)` right-hand sides. -/
def MinRankImpliesSubspaceWithNoise : Prop :=
  ∀ 𝒞 level, MinRankIsHard 𝒞 level →
    ∀ δ : ℝ, 0 < δ → ∀ f : ℕ → ℕ, (∀ᶠ k : ℕ in atTop, 1 ≤ f k ∧ f k ≤ (k : ℝ) ^ (1 - δ)) →
    ∀ π : ℝ, 0 < π → π < 1 → ∀ D, PolyBounded D → Hard 𝒞 level fun k => subspaceWithNoise k (f k) (D k) π

end MinRankToLPN
