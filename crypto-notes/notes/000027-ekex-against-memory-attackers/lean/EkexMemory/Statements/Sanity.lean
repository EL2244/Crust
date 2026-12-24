import EkexMemory.Definitions.Parameters

/-! # The definitions mean what they should -/

noncomputable section
namespace EkexMemory
open Complexity EKEX

/-- It is admissible to send every bit of the messages as it is. So the theorems cover an Eve who need not decode anything. -/
def PlainEncodingAdmissible : Prop :=
  ∃ (I : Implementation eKEX402.protocol) (order : Fin I.length ≃ Idx eKEX402.protocol.Messages),
    I.Admissible ∧ ∀ messages, I.encode messages = wiresOf messages ∘ order

/-- At each size of the assumption, the random code really is self-orthogonal and of the stated dimension. -/
def InstancesExist : Prop := ∀ N k P, (N, k, P) ∈ triples → ∀ X ∈ (randomCode 53 (Fin N) k).support, SelfOrthogonal k X

/-- Every code has exactly one echelon basis, and `echelon` is that one. -/
def EchelonIsCanonical : Prop := ∀ (I : Type) [Coordinates I] (C : Code 53 I) E, IsEchelon E ∧ .ofGenerator E = C ↔ E = echelon C

end EkexMemory
