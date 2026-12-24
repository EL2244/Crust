import Mathlib

/-! Probability defined by counting. -/

noncomputable section

namespace Crypto

/-- A uniform distribution, given by its finite set of points. -/
structure Dist (Ω : Type) : Type where
  support : Finset Ω

/-- The uniform distribution on all elements of a finite type. -/
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Dist Ω := ⟨Finset.univ⟩

/-- The proportion of points that satisfy `E`. -/
def Pr {Ω : Type} (D : Dist Ω) (E : Ω → Prop) [DecidablePred E] : ℚ :=
  ((D.support.filter E).card : ℚ) / (D.support.card : ℚ)

theorem Pr_uniform_eq_card {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    Pr (uniform Ω) E = ((Finset.univ.filter E).card : ℚ) / (Fintype.card Ω : ℚ) := rfl

end Crypto
