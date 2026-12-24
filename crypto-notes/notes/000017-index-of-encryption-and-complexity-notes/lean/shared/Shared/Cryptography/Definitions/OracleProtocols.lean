import Shared.Cryptography.Definitions.Protocols
import Shared.Cryptography.Definitions.Queries

/-!
# Key agreement in an ideal model

This is the setting of Merkle, and of Impagliazzo and Rudich. The parties and the eavesdropper share an oracle, and only
their queries are counted.
-/

noncomputable section
namespace Cryptography

/-- A `Protocol` whose steps may query an oracle from `Q` to `R`. -/
structure OracleProtocol (Q R A B M K : Type) where
  secretA : Law A
  secretB : Law B
  messages : ℕ
  sayA : A → List M → QueryAlg Q R M
  sayB : B → List M → QueryAlg Q R M
  keyA : A → List M → QueryAlg Q R K
  keyB : B → List M → QueryAlg Q R K

namespace OracleProtocol
variable {Q R A B M K : Type} (P : OracleProtocol Q R A B M K)

/-- The protocol that results when the oracle is `O`. -/
def withOracle (O : Q → R) : Protocol A B M K where
  secretA := P.secretA
  secretB := P.secretB
  messages := P.messages
  sayA a t := (P.sayA a t).run O
  sayB b t := (P.sayB b t).run O
  keyA a t := (P.keyA a t).run O
  keyB b t := (P.keyB b t).run O

/-- The queries that Alice asks in one execution. -/
def askedA (O : Q → R) (a : A) (b : B) : List Q :=
  ((List.range P.messages).flatMap fun i =>
    if i % 2 = 0 then (P.sayA a ((P.withOracle O).history a b i)).asked O else []) ++
  (P.keyA a ((P.withOracle O).transcript a b)).asked O

/-- The queries that Bob asks in one execution. -/
def askedB (O : Q → R) (a : A) (b : B) : List Q :=
  ((List.range P.messages).flatMap fun i =>
    if i % 2 = 0 then [] else (P.sayB b ((P.withOracle O).history a b i)).asked O) ++
  (P.keyB b ((P.withOracle O).transcript a b)).asked O

variable (world : Law (Q → R))

open Classical in
/-- In every execution that can occur, Alice asks at most `qA` distinct queries and Bob at most `qB`. A repeated query is
free, because a party could remember its answer. -/
def Budget (qA qB : ℕ) : Prop :=
  ∀ O ∈ world.support, ∀ a ∈ P.secretA.support, ∀ b ∈ P.secretB.support,
    (P.askedA O a b).toFinset.card ≤ qA ∧ (P.askedB O a b).toFinset.card ≤ qB

/-- The probability that the two keys differ, when the oracle is drawn from `world`. -/
def error : ℝ := world.ex fun O => (P.withOracle O).error

/-- The probability that the eavesdropper `E`, who sees all the messages and has no advice about the oracle, outputs Alice's
key. -/
def success (E : List M → QueryAlg Q R K) : ℝ :=
  world.ex fun O => P.secretA.ex fun a => P.secretB.pr fun b =>
    let t := (P.withOracle O).transcript a b
    (E t).run O = (P.keyA a t).run O

end OracleProtocol
end Cryptography
