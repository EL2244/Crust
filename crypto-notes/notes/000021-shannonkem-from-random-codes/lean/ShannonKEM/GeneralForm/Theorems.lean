import ShannonKEM.GeneralForm.ParameterSets
/-!
# The general theorem: many keys, and corruptions

The paper's Theorems 14.1 and 18.1, in the general form in which they are proved. The statements for one
key are derived from these in the folder `Bridge`, and those for many in the folder `ManyKeys`.

Each theorem is stated for a parameter set `X`, for every length of the shared key from 256 to 384
bits, and for every admissible message decoder, that is, one that has each decodable message among
its candidates.
-/
namespace ShannonKEM
open Scheme Transform

namespace ParameterSet
variable (X : ParameterSet)

/-- **Decryption failures**, for the message code alone: the message is almost always decodable, for
every key that passes the overlap test. -/
def MessagesAreDecodable : Prop :=
  X.code.FailureBounds X.k X.ta X.tb X.m X.overlap
    X.meanFailure X.everyKeyFailure X.usualFailure X.unusualKeys

/-- **Decryption failures**, for the decoder, for decryption and for decapsulation. -/
def FailuresAreRare : Prop :=
  ∀ [KeyLength] [C : Coding], X.Admits C →
    X.scheme.MissBounds X.meanFailure X.everyKeyFailure X.usualFailure X.unusualKeys ∧
    X.scheme.FailureBounds X.constants

/-- A special case, which the statements do not use. If decoding is hard at the assumed cost, then a
chosen-ciphertext attack on one key and one ciphertext does no better than key search. -/
def MatchesKeySearch : Prop :=
  ∀ [KeyLength] [C : Coding], X.Admits C →
    X.scheme.Assumption X.n X.r X.assumedCost X.assumedCost →
    X.scheme.Secure fun U S T h e =>
      if U ≤ 1 ∧ S ≤ 1 then X.constants.totalCost U S T h e / 2 ^ X.keySearch else 1

/-- **The general bound**, for many keys and ciphertexts and any assumed costs. It is written out in
`Bounds.lean`. -/
def IsSecure : Prop :=
  ∀ [KeyLength] [C : Coding], X.Admits C →
    X.scheme.ClassicalSecurity X.constants X.n X.r X.costPerKey X.costPerCiphertext X.keySearch

/-- The same assumed costs suffice if the attacker may corrupt other keys and learn other
encapsulated keys. -/
def IsSecureWithCorruptions : Prop :=
  ∀ [KeyLength] [C : Coding], X.Admits C →
    X.scheme.ClassicalSecurityWithCorruptions X.constants X.n X.r
      X.costPerKey X.costPerCiphertext X.keySearch

/-- A circuit of the stated cost encrypts, where a hash query costs `h`. Every digest also has a
circuit, whose size is not bounded here. -/
def HasEncryptionCircuit : Prop :=
  ∀ [KeyLength] [C : Coding], X.Admits C →
    (∀ p h, (pad X.scheme.encryption p).withLongTag.EncryptionCost h
      (X.encryptionGates + 2 ^ 20 + X.encryptionQueries * h + 1)) ∧
    ∀ p dig, ∃ e, (pad X.scheme.encryption p).withLongTag.DigestCost dig e

/-- The paper's decoders are covered: every function that returns each decodable message is
admissible, and with it the keys agree except with probability `meanFailure`. One such function is a
circuit of `decoderGates` gates. -/
def HasDecoder : Prop :=
  ∀ [KeyLength], SingleMessageDecoders X.code X.k X.ta X.tb X.m X.κ X.overlap
    X.constants.f X.stripGates X.decoderGates

/-- All theorems about one parameter set. -/
structure Theorems : Prop where
  messages_are_decodable : X.MessagesAreDecodable
  failures_are_rare : X.FailuresAreRare
  matches_key_search : X.MatchesKeySearch
  secure : X.IsSecure
  secure_with_corruptions : X.IsSecureWithCorruptions
  encryption_circuit : X.HasEncryptionCircuit
  decoder : X.HasDecoder

end ParameterSet

namespace Statements

/-- The theorems hold for ShannonKEM-1. -/
def Level1 : Prop := level1.Theorems

/-- The theorems hold for ShannonKEM-3. -/
def Level3 : Prop := level3.Theorems

/-- The theorems hold for ShannonKEM-5. -/
def Level5 : Prop := level5.Theorems

/-- The games cover the hash trees that the specification uses for the public key and the
ciphertext, if each of the nine hashes in a tree is one query to a second random function. -/
def SpecifiedDigest : Prop := DigestIsCovered

end Statements
end ShannonKEM
