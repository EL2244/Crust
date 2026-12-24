import EKEX.Definitions.Parameters

/-! # The definitions mean what they seem to mean

Several of them make a choice, or fall back on a default value. These statements show that nothing is hidden there. -/

noncomputable section
namespace EKEX
open Complexity

/-- Every code has exactly one echelon basis, and `echelon` is that one. -/
def EchelonIsCanonical : Prop :=
  ∀ (I : Type) [Coordinates I] (C : Code 37 I) E, IsEchelon E ∧ .ofGenerator E = C ↔ E = echelon C

/-- At each size of the assumption, the random code really is self-orthogonal and of the stated dimension. -/
def InstancesExist : Prop := ∀ N k P, (N, k, P) ∈ triples → ∀ X ∈ (randomCode 37 (Fin N) k).support, SelfOrthogonal k X

/-- The openings after an affine move are the images of those before. After a deletion they are those that had the given entries. -/
def MovesActOnOpenings : Prop :=
  ∀ (I J : Type) [Coordinates I] [Coordinates J] (z : I → F) (t : J → F),
    (∀ (C : Code 37 I) (L : (I → F) →ₗ[F] J → F), ((commit C z).map (L · + t)).coset = (L · + t) '' (commit C z).coset) ∧
    ∀ C : Code 37 (J ⊕ I), ((commit C (Sum.elim t z)).delete t).coset = {y | Sum.elim t y ∈ (commit C (Sum.elim t z)).coset}

/-- It is admissible to send every bit of the messages as it is. So the theorems cover an Eve who need not decode anything. -/
def PlainEncodingAdmissible : Prop :=
  ∀ swap, ∃ (I : Implementation (eKEX.protocol swap)) (order : Fin I.length ≃ Idx (eKEX.protocol swap).Messages),
    I.Admissible ∧ ∀ messages, I.encode messages = wiresOf messages ∘ order

end EKEX
