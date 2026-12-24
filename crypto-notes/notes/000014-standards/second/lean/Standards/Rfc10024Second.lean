import Standards.Fips203.Fast
import Standards.Rfc9846Second

/-!
# RFC 10024, Post-Quantum Traditional (PQ/T) Hybrid Key Agreement Mechanisms for TLS 1.3 (August 2026), second text

A hybrid group is a parameter set of ML-KEM, a group of RFC 9846 and the order of the two parts, which is the same in
both shares and in the shared secret.
-/
namespace Standards.Rfc10024Second
open Fips203 Rfc9846Second

/-! ## 4 Negotiated groups -/

/-- 4. -/
structure Hybrid where
  kem : ParameterSet
  ecdhe : Group
  kemFirst : Bool

abbrev X25519MLKEM768 : Hybrid := ⟨ML_KEM_768, montgomery Rfc7748.X25519 9, true⟩
abbrev SecP256r1MLKEM768 : Hybrid := ⟨ML_KEM_768, NistCurve.secp256r1.group, false⟩
abbrev SecP384r1MLKEM1024 : Hybrid := ⟨ML_KEM_1024, NistCurve.secp384r1.group, false⟩

namespace Hybrid
variable (G : Hybrid)

/-- 4.1, 4.2: the sizes of the encapsulation key and of the ciphertext. -/
abbrev keyLength : Nat := 384 * G.kem.k + 32
abbrev ciphertextLength : Nat := 32 * (G.kem.du * G.kem.k + G.kem.dv)

/-- 4: the concatenation of an ML-KEM part and an ECDHE part. -/
def join {a b : Nat} (kem : Vector Byte a) (ecdhe : Vector Byte b) : Vector Byte (a + b) :=
  .ofFn fun i =>
    if G.kemFirst then if h : i < a then kem[i.val] else ecdhe[i - a]
    else if h : i < b then ecdhe[i.val] else kem[i - b]

/-- 4: the two parts of a string that has the sum of their lengths. -/
def parts (a b : Nat) (X : Bytes) : Option (Vector Byte a × Vector Byte b) :=
  if h : X.length = a + b then
    let X := first (a + b) X
    some (.ofFn fun i => if G.kemFirst then X[i.val] else X[b + i], .ofFn fun j => if G.kemFirst then X[a + j] else X[j.val])
  else none

/-- 4.1: the client's share, and the decapsulation key that it keeps. -/
def offer (d z : RBG 32) (x : G.ecdhe.Secret) :
    IfEnds (Option (Vector Byte (G.keyLength + G.ecdhe.shareLength) × Vector Byte (768 * G.kem.k + 96))) :=
  (ML_KEM.KeyGen (P := G.kem) d z).map fun keys => do
    let (ek, dk) ← keys
    return (G.join ek (← G.ecdhe.share x), dk)

/-- 4.2, 4.3: the server's share and the shared secret. -/
def answer (key_exchange : Bytes) (m : RBG 32) (y : G.ecdhe.Secret) : IfEnds (Received
    (Vector Byte (G.ciphertextLength + G.ecdhe.shareLength) × Vector Byte (32 + G.ecdhe.secretLength))) :=
  let checked := do
    let (ek, X) ← G.parts G.keyLength _ key_exchange
    let Z ← G.ecdhe.agree y X
    if h : EncapsulationKeyCheck (P := G.kem) ek = some ek then some (Z, ML_KEM.Encaps (P := G.kem) ek m h) else none
  match checked with
  | none => some (throw [.illegal_parameter])
  | some (Z, encapsulation) => encapsulation.map fun encapsulated =>
    orAbort (do let (K, c) ← encapsulated; return (G.join c (← G.ecdhe.share y), G.join K Z)) [.internal_error]

/-- 4.2, 4.3: the client's shared secret. -/
def finish (dk : Vector Byte (768 * G.kem.k + 96)) (x : G.ecdhe.Secret) (key_exchange : Bytes) :
    IfEnds (Received (Vector Byte (32 + G.ecdhe.secretLength))) :=
  match G.parts G.ciphertextLength _ key_exchange with
  | none => some (throw [.illegal_parameter])
  | some (c, Y) =>
    let decapsulation :=
      if h : DecapsulationKeyCheck (P := G.kem) dk = some dk then some (ML_KEM.Decaps (P := G.kem) dk c h) else none
    match decapsulation, G.ecdhe.agree x Y with
    | some secret, some Z => secret.map fun K => pure (G.join K Z)
    | some _, none => some (throw [.illegal_parameter])
    | none, some _ => some (throw [.internal_error])
    | none, none => some (throw [.illegal_parameter, .internal_error])

end Hybrid

/-! ## 7 IANA considerations -/

/-- 7. -/
def named : NamedGroup.Val → Option Hybrid
  | 4588 => X25519MLKEM768
  | 4587 => SecP256r1MLKEM768
  | 4589 => SecP384r1MLKEM1024
  | _ => none

/-- 7.4. -/
def obsoleted : NamedGroupList.Val := [25497, 25498]

end Standards.Rfc10024Second
