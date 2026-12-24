import PlainMinRank.Stages
import PlainMinRank.Rules.Mimics

/-! # Pseudorandom lists with a secret relation -/

noncomputable section
namespace PlainMinRank.Tests
open Complexity

variable {V : Type} [AddCommGroup V] [Finite V]

/-- There is a pseudorandom list of at most `K` elements that always has a nontrivial combination in the set `noise`. Unlike a
noisy relation, it does not say which coefficient is 1. -/
def HomogeneousRelation [Module F2 V] (𝒟 : Tests) (ε : ℝ) (K : ℕ) (noise : Set V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ K ∧ 𝒟.PseudorandomIn ε {T : ι → V | ∃ ψ, ψ ≠ 0 ∧ codeword T ψ ∈ noise}

/-- There is a planted low-rank system (Definition 6.5(b)). Any nonzero solution will do, as in Lemma 13.5. -/
def PlantedSystem (𝒟 : Tests) (ε μ γ : ℝ) (l : ℕ) : Prop :=
  𝒟.PseudorandomIn ε {H : Fin (power (2 ^ l) μ) → Mat (2 ^ (l - 1)) (2 ^ (l - 1)) |
    ∃ W, (∀ i, innerProduct (H i) W = 0) ∧ W ≠ 0 ∧ W.rank ≤ (2 : ℝ) ^ ((μ - 1 - 2 * γ) * l)}

/-- There is a planted relation with the parameters `(H, d, I)` (Definition 22.1). -/
def PlantedRelation (𝒟 : Tests) (ε : ℝ) (H d I : ℕ) : Prop :=
  𝒟.PseudorandomIn ε {U : Option (Fin I) → Fin (2 ^ d) → Mat (2 ^ H) (2 ^ H) |
    ∃ (i : Fin I → Fin I) (A B : Fin I → Mat (2 ^ H) (2 ^ H)),
      (fun j => U none j + ∑ k, A k * U (some (i k)) j * B k) ∈ compression (2 ^ H / 8) (2 ^ H / 8)}

end PlainMinRank.Tests
