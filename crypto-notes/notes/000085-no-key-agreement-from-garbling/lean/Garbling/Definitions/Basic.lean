import Shared.Cryptography.Definitions.OracleProtocols

/-!
# Shapes of circuits, and protocols

A protocol is the shared library's `OracleProtocol`: Alice and Bob draw independent secrets, send messages in turn and
output keys, and each of their steps is a `QueryAlg`, that is, a decision tree whose nodes are queries to an oracle.
-/

noncomputable section
namespace Garbling
open Cryptography Classical

/-- Strings of `n` bits. -/
abbrev Word (n : ℕ) : Type := Fin n → Bool

/-- The paper's *type* of a circuit: the security parameter, the length of the description, and the numbers of inputs
and outputs. -/
structure Shape where
  (κ size inputs outputs : ℕ)
  proper : 0 < κ ∧ 0 < inputs ∧ 0 < outputs ∧ inputs < size ∧ outputs < size

variable {Q R A B M K : Type}

/-- If the query `q` costs `cost q`, then the two parties together spend at most `n`, whatever the oracle is. A party
does not pay again for a query that it repeats, since it could have remembered the answer. -/
def ProtocolCost (P : OracleProtocol Q R A B M K) (cost : Q → ℕ) (n : ℕ) : Prop :=
  ∀ O, ∀ a ∈ P.secretA.support, ∀ b ∈ P.secretB.support,
    ∑ q ∈ (P.askedA O a b).toFinset, cost q + ∑ q ∈ (P.askedB O a b).toFinset, cost q ≤ n

/-- The transcript, Alice's key and Bob's key, when the oracle is `O`. -/
def execution (P : OracleProtocol Q R A B M K) (O : Q → R) : Law (List M × K × K) :=
  P.secretA.bind fun a => P.secretB.map fun b =>
    let tr := (P.withOracle O).transcript a b
    (tr, (P.keyA a tr).run O, (P.keyB b tr).run O)

end Garbling
