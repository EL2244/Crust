import PlainMinRank.Rules.Mimics
import PlainMinRank.Definitions.Primitives

/-! # What Section 23 takes from Section 21 -/

noncomputable section
namespace PlainMinRank.Tests
open Complexity
open scoped Kronecker

/-- The conclusion of Lemma 21.8(b), for `I` samples with a common public part. Each sample is a family of `J` matrices. Up to a
compression family, it is made from `K` matrices `U` of side `H` and public matrices `Γ` of side `l`. -/
def ShortForm (𝒟 : Tests) (ε : ℝ) (I J K H l θ : ℕ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (Γ : Ω → Fin K → Fin J → Mat l l) (U : Ω → Fin I → Fin K → Mat H H)
    (E : Ω → Fin I → Fin J → Matrix (Fin H × Fin l) (Fin H × Fin l) F2),
    (∀ ω i, E ω i ∈ compression θ θ) ∧ 𝒟.Pseudorandom ε μ Γ fun ω i j => ∑ f, U ω i f ⊗ₖ Γ ω f j + E ω i j

/-- The statement TwoSided of Definition 21.3(b). A pseudorandom family of `J` matrices is made, up to a compression family, from
`Z` pairs of matrices, which are multiplied on the right and on the left by fixed matrices that act on `h` coordinates only. -/
def TwoSidedForm (𝒟 : Tests) (ε : ℝ) (J Z h l θ : ℕ) : Prop :=
  ∃ a a' : Fin J → Fin Z → Mat h h, 𝒟.PseudorandomIn ε {T : Fin J → Matrix (Fin h × Fin l) (Fin h × Fin l) F2 |
    ∃ X X' : Fin Z → Matrix (Fin h × Fin l) (Fin h × Fin l) F2, ∃ E ∈ compression θ θ,
      ∀ j, T j = ∑ ζ, (X ζ * (a j ζ ⊗ₖ (1 : Mat l l)) + (a' j ζ ⊗ₖ (1 : Mat l l)) * X' ζ) + E j}

end PlainMinRank.Tests
