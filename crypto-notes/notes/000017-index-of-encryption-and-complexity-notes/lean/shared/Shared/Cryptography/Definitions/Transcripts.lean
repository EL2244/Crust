import Shared.Cryptography.Definitions.Queries

/-! # What an algorithm has learned about its oracle -/

noncomputable section
namespace Cryptography

variable {Q R α : Type}

/-- The queries that are asked when the oracle is `O`, each with its answer. -/
def QueryAlg.trace (O : Q → R) (A : QueryAlg Q R α) : List (Q × R) := (A.asked O).map fun q => (q, O q)

/-- The oracle `O` gives all the answers listed in `τ`. -/
def Agrees (O : Q → R) (τ : List (Q × R)) : Prop := ∀ p ∈ τ, O p.1 = p.2

end Cryptography
