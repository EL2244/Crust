import ShannonKEM.Definitions.KEM
/-!
# The games with many keys

There are `U` key pairs and `S` ciphertexts, whose recipients are fixed in advance. In the first game
the attacker receives all encapsulated keys, or uniform strings in their place. In the second she may
also corrupt users and learn encapsulated keys, and she chooses the ciphertexts on which she is tested,
among targets that are fixed in advance.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Params Function

/-- The queries that the steps of a program make, from a given state on. -/
def queriesOf {I : Interface} {W : Type} (O : I.Oracles) :
    List (Step I W) → State W → List (Σ k, Bits (I.Query k))
  | [], _ => []
  | step :: rest, s =>
    (if let .ask k query _ := step then [⟨k, s.wires ∘ query⟩] else []) ++
      queriesOf O rest (step.run O s)

/-! ## Keys and ciphertexts -/

/-- What a game draws. The attacker's input and the answers to her queries are taken from it. -/
structure World (P : Params) (U S : ℕ) where
  H : P.Hash
  masterSeed : Fin U → MasterSeed
  /-- The public key of each user, followed by the secret ζ for implicit rejection. -/
  user : Fin U → Bits (P.KeyPosition ⊕ Fin 320)
  ciphertext : Fin S → P.Ciphertext
  /-- The encapsulated keys. -/
  key : Fin S → Bits (Fin P.keyLength)
  /-- Either the encapsulated keys or uniform strings. -/
  challenge : Fin S → Bits (Fin P.keyLength)
  /-- The answers of each user to decapsulation queries: the validity bit and a shared key. -/
  decaps : Fin U → P.Ciphertext → Bits (Unit ⊕ Fin P.keyLength)

variable {P : Params} {U S h d : ℕ}

/-- Draw the hash function and `U` master seeds, generate the keys, and take the mean of `rest`. An error
of KeyGen counts as 0. -/
def withKeys (rest : P.Hash → (Fin U → MasterSeed) → (Fin U → P.SecretKey) → ℝ) : ℝ :=
  (unif P.Hash).ex fun H => (unif (Fin U → MasterSeed)).ex fun s₀ =>
    if ok : ∀ u, (keyGen H (s₀ u)).isSome then rest H s₀ fun u => (keyGen H (s₀ u)).get (ok u) else 0

namespace Params.Implementation
variable (X : P.Implementation) (recipient : Fin S → Fin U) (real : Bool)

/-- The world in which ciphertext `s` has the salt and message `x s`. If she submits it to its own
recipient, it is answered as invalid. -/
def world (H : P.Hash) (s₀ : Fin U → MasterSeed) (sk : Fin U → P.SecretKey) (x : Fin S → P.Point)
    (random : Fin S → Bits (Fin P.keyLength)) : World P U S :=
  let sent s := X.encaps H (publicKey H (sk (recipient s))) (x s)
  { H
    masterSeed := s₀
    user u := publicKey H (sk u) ⧺ (sk u).ζ
    ciphertext s := (sent s).1
    key s := (sent s).2
    challenge s := if real then (sent s).2 else random s
    decaps u ct :=
      let core := X.relabel (publicKey H (sk u)) ct
      if ∃ s, recipient s = u ∧ (sent s).1 = ct then 0 ⧺ X.derive H (publicKey H (sk u)) (sk u).ζ core
      else (if (X.recover H (sk u) core).isSome then 1 else 0) ⧺ X.decaps H (sk u) ct }

/-- The probability that she accepts, when the challenges are real or uniform. Each of the two games says
in which worlds a given program `accepts`. -/
def experiment (accepts : World P U S → Prop) : ℝ :=
  withKeys fun H s₀ sk =>
    (unif (Fin S → P.Point)).ex fun x => (unif (Fin S → Bits (Fin P.keyLength))).pr fun random =>
      accepts (X.world recipient real H s₀ sk x random)

/-- Her advantage. -/
def manyKeyAdvantage (accepts : World P U S → Prop) : ℝ :=
  |X.experiment recipient true accepts - X.experiment recipient false accepts|

end Params.Implementation

/-! ## The game without corruptions -/

/-- A hash query costs `h`. A decapsulation query costs `d`, and its user is fixed in the program. -/
abbrev Params.manyKeyQueries (P : Params) (U h d : ℕ) : Interface where
  Kind := Option (Fin U)
  Query | none => P.HashInput | some _ => P.CiphertextPosition
  Answer | none => Fin 1088 | some _ => Unit ⊕ Fin P.keyLength
  cost | none => h | some _ => d

/-- She receives all public keys with their strings ζ, and all ciphertexts with their challenges. -/
abbrev Params.ManyKeyAttacker (P : Params) (U S h d : ℕ) : Type 1 :=
  ClassicalProgram (P.manyKeyQueries U h d)
    (Fin U × (P.KeyPosition ⊕ Fin 320) ⊕ Fin S × (P.CiphertextPosition ⊕ Fin P.keyLength)) Unit

def World.oracles (w : World P U S) : (P.manyKeyQueries U h d).Oracles
  | none => w.H
  | some u => w.decaps u

/-- Her output bit is 1. -/
def World.Accepts (E : P.ManyKeyAttacker U S h d) (w : World P U S) : Prop :=
  E.run w.oracles (uncurry w.user ⧺ uncurry fun s => w.ciphertext s ⧺ w.challenge s) () = 1

/-! ## The game with corruptions -/

/-- What is fixed before this game starts. -/
structure Network (U S : ℕ) where
  recipient : Fin S → Fin U
  /-- The attacker names users by indices that she computes, ... -/
  userIndex : Fin U ↪ Bits (Fin 128)
  /-- ... and likewise ciphertexts. -/
  index : Fin S ↪ Bits (Fin 128)
  /-- The ciphertexts on which she may be tested. -/
  targets : Finset (Fin S)

/-- Her five kinds of query. -/
inductive NetworkRequest | hash | decaps | corrupt | reveal | test

/-- A hash query costs `h`. A decapsulation query costs `d`, and consists of a user's index and a
ciphertext. The other queries consist of an index, and have the paper's prices. -/
abbrev Params.networkQueries (P : Params) (h d : ℕ) : Interface where
  Kind := NetworkRequest
  Query
    | .hash => P.HashInput
    | .decaps => Fin 128 ⊕ P.CiphertextPosition
    | .corrupt | .reveal | .test => Fin 128
  Answer
    | .hash => Fin 1088
    | .decaps => Unit ⊕ Fin P.keyLength
    | .corrupt => Fin 384
    | .reveal | .test => Fin P.keyLength
  cost | .hash => h | .decaps => d | .corrupt => 2 ^ 13 | .reveal | .test => 2 ^ 10

/-- She receives all public keys with their strings ζ, and all ciphertexts. -/
abbrev Params.NetworkAttacker (P : Params) (U S h d : ℕ) : Type 1 :=
  ClassicalProgram (P.networkQueries h d)
    (Fin U × (P.KeyPosition ⊕ Fin 320) ⊕ Fin S × P.CiphertextPosition) Unit

/-- A corruption returns the master seed. An index that is not in use is answered with zeros. -/
def Network.oracles (net : Network U S) (w : World P U S) : (P.networkQueries h d).Oracles
  | .hash, q => w.H q
  | .decaps, q => extend net.userIndex (w.decaps · (q ∘ .inr)) 0 (q ∘ .inl)
  | .corrupt, q => extend net.userIndex w.masterSeed 0 q
  | .reveal, q => extend net.index w.key 0 q
  | .test, q => extend net.index w.challenge 0 q

/-- Her output bit is 1, and the run is legitimate: every tested ciphertext is a target, its key is
never revealed, and its recipient is never corrupted. -/
def Network.Accepts (net : Network U S) (E : P.NetworkAttacker U S h d) (w : World P U S) : Prop :=
  let input := uncurry w.user ⧺ uncurry w.ciphertext
  let asked := queriesOf (net.oracles w) E.steps (.start input)
  E.run (net.oracles w) input () = 1 ∧
    ∀ s, ⟨.test, net.index s⟩ ∈ asked → s ∈ net.targets ∧
      ⟨.reveal, net.index s⟩ ∉ asked ∧ ⟨.corrupt, net.userIndex (net.recipient s)⟩ ∉ asked

end ShannonKEM.KEM
