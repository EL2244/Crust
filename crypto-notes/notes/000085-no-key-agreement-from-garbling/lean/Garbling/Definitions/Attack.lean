import Garbling.Definitions.Oracle

/-!
# Eavesdroppers (Section 5.2)

Computation is free, and only the length of the queries is counted.
-/

noncomputable section
namespace Garbling
open Cryptography

variable {A B M K : Type}

/-- Eve is a randomized algorithm that reads the transcript, asks all four kinds of query and outputs a key. -/
abbrev Eavesdropper (M K : Type) : Type := List M → Law (QueryAlg EveQuery Answer K)

/-- The total length of Eve's queries is at most `n`, whatever the transcript, her coins and the answers are. -/
def EveCost (E : Eavesdropper M K) (n : ℕ) : Prop := ∀ tr, ∀ alg ∈ (E tr).support, alg.CostsAtMost EveQuery.length n

/-- The transcript, Eve's key and Bob's key, when the table is `H`. -/
def eavesdropping (F : Format) (P : OracleProtocol Query Answer A B M K) (E : Eavesdropper M K) (H : Table) :
    Law (List M × K × K) :=
  (execution P (oracle F H)).bind fun (tr, _, kB) => (E tr).map fun alg => (tr, alg.run (eveOracle F H), kB)

/-- Eve breaks the protocol with loss `δ`: for a random table, putting her key in the place of Alice's changes the law
of the transcript and the two keys by at most `δ` in statistical distance. An experiment of bounded cost reads only a
finite part of the table, so both integrals exist (see `Sanity.integrals_exist`). -/
def BreaksWithLoss (mode : Mode) (F : Format) (P : OracleProtocol Query Answer A B M K) (E : Eavesdropper M K) (δ : ℝ) :
    Prop :=
  ∀ event, |(∫ H, (execution P (oracle F H)).pr event ∂randomTable mode) -
    ∫ H, (eavesdropping F P E H).pr event ∂randomTable mode| ≤ δ

/-- Every protocol of cost at most `n` with at most `n` messages is broken with loss `1 / n` at cost `bound n`. -/
def AllProtocolsBroken (mode : Mode) (F : Format) (bound : ℕ → ℕ) : Prop :=
  ∀ (A B M K : Type) (P : OracleProtocol Query Answer A B M K) (n : ℕ), 0 < n →
    ProtocolCost P Query.length n → P.messages ≤ n →
      ∃ E : Eavesdropper M K, EveCost E (bound n) ∧ BreaksWithLoss mode F P E (1 / n)

end Garbling
