import WhiteBox.Definitions.Cipher

/-! # Universal round permutations (Section 4.3) -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

variable {p : Params}

/-- A distribution of round permutations is universal if, given the earlier ones, the address of the output of each is a
universal hash function. Nothing is asked of the last permutation, which no lookup follows. -/
structure IsUniversal (μ : Law (Rounds p)) : Prop where
  bijective : ∀ P ∈ μ.support, ∀ ℓ, Function.Bijective (P ℓ)
  hash : ∀ (ℓ : Fin p.L), ∀ Q ∈ μ.support,
    ((μ.cond fun P => ∀ i < ℓ.castSucc, P i = Q i).map fun P => addr ∘ P ℓ.castSucc).IsUniversalHash

/-- The map that adds to the address a linear function `B` of the other bits. -/
def shear (B : Matrix (Fin p.a) (Fin (p.n - p.a)) F2) (x : Block p) : Block p :=
  fun i => if h : i < p.a then x i + ∑ j, B ⟨i, h⟩ j * x ⟨p.a + j, by omega⟩ else x i

end WhiteBox
