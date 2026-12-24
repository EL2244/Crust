import EKEM.ChosenCiphertexts.Worlds
import EKEM.Hashing.Reprogramming

/-! # The game without secret keys (Steps 3 and 4)

The challenges are prepared in advance, and the hash function knows nothing about them. Decapsulation reads the message
off the tag and encrypts it again. A run is interrupted when a query contains the message of a challenge. -/

noncomputable section
namespace EKEM

/-- The pair `(i, j)` names challenge number `j`, in case it is requested under key number `i`. -/
abbrev Index (U : ℕ) : Type := Fin U × Fin maxChallenges

/-- The challenge `c` has been requested. -/
def Record.Used {U : ℕ} (s : Record) (c : Index U) : Prop := s[c.2.val]? = some c.1.val

/-- The challenge that a question asks for. -/
def Record.asked (s : Record) (U : ℕ) (question : List Bool) : Option (Index U) :=
  if h : keyIndex question < U ∧ s.length < maxChallenges then some (⟨_, h.1⟩, ⟨_, h.2⟩) else none

/-- Everything that is fixed before the runs. -/
structure Simulation (U : ℕ) where
  hash : Hash
  /-- The function with which messages are extracted from tags. -/
  f : Hash
  pk : Fin U → PublicKey
  message : Index U → Message
  /-- A ciphertext followed by a shared key, unless the encryption aborts. -/
  challenge : Index U → Option (List Bool)

namespace Simulation
variable {U : ℕ} (S : Simulation U)

/-- Decapsulation without the secret key, which is `Sim` in the paper. -/
def decaps (i : Fin U) (ct : List Bool) : Option (List Bool) :=
  (solution fun K => encodeMessage K = extract S.f (keyId S.hash (S.pk i)) ct).bind fun K =>
    if encrypt S.hash (S.pk i) K = some ct then some (sharedKey S.hash (S.pk i) K ct) else none

def world : World where
  hash _ := S.hash
  answer s
    | .challenge, x => (s.asked U x).bind S.challenge
    | .decapsulate, x => if h : keyIndex x < U then some (flagged (S.decaps ⟨_, h⟩ (x.drop 32))) else none

/-- The pair `(id, K)` that a query contains, or that decapsulation extracts from it. -/
def pairOf : Option Query → List Bool → Option (List Bool)
  | none, x => some (pairIn x)
  | some .challenge, _ => none
  | some .decapsulate, x =>
    if h : keyIndex x < U then
      let id := keyId S.hash (S.pk ⟨_, h⟩)
      some (id ++ extract S.f id (x.drop 32))
    else none

/-- The queries that contain the pair of a challenge that has been requested under key `i`. -/
def marksFor (i : Fin U) : Marks := fun s kind x =>
  ∃ j, s.Used (i, j) ∧ S.pairOf kind x = some (keyId S.hash (S.pk i) ++ encodeMessage (S.message (i, j)))

def marks : Marks := fun s kind x => ∃ i, S.marksFor i s kind x

/-- The attacker's input. -/
def input : List Bool := (List.ofFn S.pk).flatMap PublicKey.encode

/-- The probability that a run of `t` instructions is interrupted at a challenge of key `i`. -/
def caught (A : Program Query) (t : ℕ) (i : Fin U) : ℝ := A.caught t S.world S.marks (S.marksFor i) S.input

end Simulation

end EKEM
