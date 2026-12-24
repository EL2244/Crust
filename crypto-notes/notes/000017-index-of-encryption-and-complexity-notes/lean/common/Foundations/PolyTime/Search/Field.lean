import Foundations.Math.Adjoin
import Foundations.Math.FiniteField
import Foundations.PolyTime.Calculus.Strings
import Foundations.PolyTime.Search.Solve

/-! Defines an encoding of the ring obtained by adjoining a root of a monic polynomial to an encoded nontrivial
commutative ring, using coordinates in the basis `rootBasis`. -/

noncomputable section

namespace Pke.Unif

noncomputable instance {A : Type} [CommRing A] [Nontrivial A] [Coded A] {n : ℕ} (c : Fin n → A) :
    Coded (AdjoinRoot (monicOf c)) := .comap (rootBasis c).equivFun (rootBasis c).equivFun.injective

end Pke.Unif
