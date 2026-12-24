import Run.Value
import Standards.Pkix

/-! Structures and object identifiers are given in DER. A rule on key usage is given as a table of 512 bits, in which
bit `i` of the position is bit `i` of the extension. An absent component is 0. -/
namespace Run.Pkix
open Standards Standards.X690 Standards.Pkix KeyFormat

def der {α : Type} [Syntax α] (a : α) : Value := (encode a).elim .fail .bytes
def oid (id : OID) : Value := der (X690.Value.oid id)
def truth (b : Bool) : Value := .int b.toNat
def orFail (x : Option (List Value)) : List Value := x.getD [.fail]
def table (f : KeyUsage → Bool) : List Value := [.bits ((List.range 512).map fun n => f ⟨bitsLsb (.ofNat 9 n)⟩)]
/-- The rule on one encoded value of the extension. -/
def allowed (f : KeyUsage → Bool) (x : Bytes) : List Value := [truth ((decode x).any f)]
def showKey (pk : PUBLIC_KEY) : List Value := oid pk.id :: pk.keyUsage.map fun b => .int b.val
def showSignature (sa : SIGNATURE_ALGORITHM) : List Value := oid sa.id :: sa.PublicKeySet.map (oid ·.id)
def showAgreement (kaa : KEY_AGREE) : List Value := showSignature ⟨kaa.id, kaa.PublicKeySet⟩

/-- The lengths of the encodings of a public key and of a private key in both forms. -/
def lengths {m s n : Nat} (_types : Vector Byte m → SeedOrExpanded s n → Unit) : List Value :=
  [encode (Vector.replicate m (0 : Byte)), encode (SeedOrExpanded.both (.replicate s 0) (.replicate n 0))].map
    (·.elim .fail (.int ·.length))

/-- With a further argument, what is signed is replaced by a value without an encoding. -/
def signed? (x : Bytes) (more : List Value) : Option SIGNED := do
  let S : SIGNED ← decode x
  return if more.isEmpty then S else {S with toBeSigned := .oid []}

variable (A : Type) [KeyFormat A]

def readPublic (x : Bytes) : Option (PublicKey A) := decode x >>= SubjectPublicKeyInfo.publicKey A
def readPrivate (x : Bytes) : Option (KeyPackage A) := decode x >>= OneAsymmetricKey.keyPackage A

/-- A key is read and written again, and the last result says whether this gives the input. -/
def formatOps : List Op := [
  ("objects", fun _ => some ((set (A := A)).flatMap fun a => showKey (pk a))),
  ("public", fun
    | [.bytes x] => some (orFail do
      let P ← readPublic A x
      some <| [oid (pk P.algorithm).id, .bytes P.key, truth (encode P.subjectPublicKeyInfo = x)])
    | _ => none),
  ("private", fun
    | [.bytes x] => some (orFail do
      let K ← readPrivate A x
      some <| [oid (pk K.algorithm).id, .int (← write K.privateKey).length, K.attributes.elim (.int 0) der,
        K.publicKey.elim (.int 0) (.bytes ·), truth (K.oneAsymmetricKey >>= encode = x)])
    | _ => none)]

/-- Two algorithms with the identifiers 1.1 and 1.2, public keys of one and two octets, and seeds of one octet. -/
instance : KeyFormat Bool where
  set := [false, true]
  pk a := ⟨[1, 1 + a.toNat], []⟩
  size a := 1 + a.toNat
  PrivateKey a := SeedOrExpanded 1 (2 + a.toNat)
  write := encode
  read _ := decode

def ops : List Op := formatOps Bool ++ [
  ("octets", fun | [.int (.ofNat n), .bits x] => some [(octets n x).elim .fail (.bytes ·)] | _ => none),
  ("spki", fun
    | [.bytes x] => some (orFail do let I : SubjectPublicKeyInfo ← decode x; some [der I.algorithm, .bits I.subjectPublicKey])
    | _ => none),
  ("signed", fun
    | [.bytes x] => some (orFail do
      let S : SIGNED ← decode x
      some <| [der S.toBeSigned, der S.algorithmIdentifier, .bits S.signature])
    | _ => none),
  ("one-asymmetric-key", fun
    | [.bytes x] => some (orFail do
      let K : OneAsymmetricKey ← decode x
      some <| [der K.privateKeyAlgorithm, .bytes K.privateKey, K.attributes.elim (.int 0) der, K.publicKey.elim (.int 0) .bits])
    | _ => none),
  ("choice", fun
    | [.int (.ofNat s), .int (.ofNat n), .bytes x] => some (orFail do
      match (← decode x : SeedOrExpanded s n) with
      | .seed x => some [.bytes x, .int 0]
      | .expandedKey y => some [.int 0, .bytes y]
      | .both x y => some [.bytes x, .bytes y])
    | _ => none),
  ("recommended", fun
    | [.int (.ofNat s), .int (.ofNat n), .bytes x] => do
      let K : SeedOrExpanded s n ← decode x
      some [truth K.RecommendedFormat, truth K.RecommendedExport]
    | _ => none),
  ("names", fun _ => some ([digitalSignature, nonRepudiation, keyEncipherment, dataEncipherment, keyAgreement,
    keyCertSign, cRLSign, encipherOnly, decipherOnly].map fun b => .int b.val)),
  -- The extension and a list of bits.
  ("has", fun
    | .bytes x :: l => do
      let l ← l.mapM fun | .int (.ofNat b) => some (Fin.ofNat 9 b) | _ => none
      let (u, l) : KeyUsage × _ := (← decode x, (PUBLIC_KEY.mk [] l).keyUsage)
      some <| [truth (u.hasSome l), truth (u.hasNone l), truth (u.hasOnly l)]
    | _ => none),
  ("conforms", fun | [.int cA] => some (table (·.conforms (cA = 1))) | _ => none),
  -- The algorithm 1.1 takes keys of 1.1 and 1.2, and 1.3 takes keys of 1.3.
  ("takes", fun
    | [.bytes s, .bytes k] => do
      some <| [truth (takes [⟨[1, 1], [⟨[1, 1], []⟩, ⟨[1, 2], []⟩]⟩, ⟨[1, 3], [⟨[1, 3], []⟩]⟩] (← decode s) (← decode k))]
    | _ => none)]

end Run.Pkix
