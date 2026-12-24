import BeyondAlekhnovich.Definitions
import BeyondAlekhnovich.Conventions.Families

/-!
# The forms of a double family before and after Lemma 12.3

A *double family* is a list `(Tᵢ)` of families.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {I J X R C κ ζ : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype R] [Fintype C] [Fintype κ] [Fintype ζ]

/-- The double family `T` is `Z(ψ) + (A(Hᵢ))ᵢ + L ⋆ W + F`. The families of the list `A` have width `ρ`, the array `L`
does not depend on `i` and shortens by the factor `ε`, and `F` is thin. -/
def Shortened (ρ ε : ℝ) (Z : ζ → I → Fam J (X × R) C) (A : κ → Fam J (X × R) C) (T : I → Fam J (X × R) C) : Prop :=
  (∀ c, Thin ρ (A c)) ∧ ∃ (ψ : ζ → F2) (H : I → κ → F2) (M : J × X → I × R × C → F2) (F : I → Fam J (X × R) C),
    Narrow ε M ∧ Thin ε (Function.uncurry F) ∧
    ∀ i j r c, T i j r c = combine Z ψ i j r c + combine A (H i) j r c + M (j, r.1) (i, r.2, c) + F i j r c

/-- A uniform element of `F + S` is `(A(Hᵢ) + L ⋆ Wᵢ + Fᵢ)ᵢ` with fresh uniform `H` and `W`. Here `A` is a list of thin
families, the members of `Wᵢ` are numbered by `K`, and `F` is thin. -/
def UniformlyShortened (K : Type) [Fintype K] (ρ total ε : ℝ) (S : Submodule F2 (I → Fam J (X × R) C))
    (F : I → Fam J (X × R) C) : Prop :=
  Thin ε (Function.uncurry F) ∧ ∃ (𝒜 : Submodule F2 (Fam J (X × R) C)) (L : J × X → K → F2),
    ThinlySpanned ρ total 𝒜 ∧ ∀ T, T ∈ S ↔ ∀ i, T i ∈ 𝒜 ⊔ LinearMap.range (strips L)

end BeyondAlekhnovich
