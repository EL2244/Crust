import Standards.Rfc5480Second
import Standards.Rfc8032

/-!
# RFC 8410, Algorithm Identifiers for Ed25519, Ed448, X25519 and X448 (August 2018), second text

The structures that the document repeats from RFC 5280 and RFC 5958 take the types of their open fields as
arguments. Section 5 is given as published and as RFC 9295 replaces it.
-/
namespace Standards.Rfc8410Second
open X690Second Rfc5480Second

/-! ## 3, 4 Identifiers and public keys -/

/-- 3. -/
inductive Algorithm
  | X25519 | X448 | Ed25519 | Ed448
  deriving DecidableEq

/-- 9. -/
def edwardsCurveAlgs : Oid := {X := 1, Y := 3, rest := [101]}

def Algorithm.all : List Algorithm := [X25519, X448, Ed25519, Ed448]

/-- 3: the identifiers are numbered from 110, in the order of the list. -/
def Algorithm.id (a : Algorithm) : Oid := edwardsCurveAlgs.child (110 + all.idxOf a)

def Algorithm.type : Ty Algorithm := bare (named all id)

/-- 4: the length of public and private keys in RFC 7748 and RFC 8032. -/
abbrev Algorithm.size : Algorithm → Nat
  | X25519 | Ed25519 => 32
  | X448 => 56
  | Ed448 => 57

abbrev Key (a : Algorithm) := Vector Byte a.size

def PublicKey : Ty ((a : Algorithm) × Key a) := SubjectPublicKeyInfo Algorithm.type fun a => octetsInBits.sized a.size

/-- 4: the public key for a private key. -/
def derive : (a : Algorithm) → Key a → Key a
  | .X25519 => Rfc7748.publicKey25519
  | .X448 => Rfc7748.publicKey448
  | .Ed25519 => Rfc8032.Ed25519.publicKey
  | .Ed448 => Rfc8032.Ed448.publicKey

/-! ## 5 Key usage bits -/

/-- 5: the algorithms that sign. -/
abbrev Algorithm.Signs (a : Algorithm) : Prop := a = Ed25519 ∨ a = Ed448

/-- 5, as published. -/
def Published (a : Algorithm) (ca : Bool) (u : Nat) : Prop :=
  if a.Signs then Meets u (nonRepudiation ||| digitalSignature ||| if ca then keyCertSign ||| cRLSign else 0)
  else Meets u keyAgreement ∧ OneWay u

/-- 5: what the subject of a certificate is. -/
structure Subject where
  (ca crlIssuer : Bool)

/-- 5, as in RFC 9295. -/
def Permitted (a : Algorithm) (s : Subject) (u : Nat) : Prop :=
  if a.Signs then
    ¬Meets u (keyEncipherment ||| dataEncipherment ||| keyAgreement ||| encipherOnly ||| decipherOnly) ∧
      (Meets u keyCertSign ↔ s.ca) ∧ (s.crlIssuer → Meets u cRLSign) ∧
      Meets u (nonRepudiation ||| digitalSignature ||| cRLSign ||| keyCertSign)
  else
    Meets u keyAgreement ∧ OneWay u ∧
      ¬Meets u (digitalSignature ||| nonRepudiation ||| keyEncipherment ||| dataEncipherment ||| keyCertSign |||
        cRLSign)

instance (a ca u) : Decidable (Published a ca u) := by unfold Published; infer_instance
instance (a s u) : Decidable (Permitted a s u) := by unfold Permitted; infer_instance

/-- 9: `CERT-KEY-USAGE`. -/
def certKeyUsage (a : Algorithm) : Nat :=
  if a.Signs then digitalSignature ||| nonRepudiation ||| keyCertSign ||| cRLSign else keyAgreement

/-! ## 6 EdDSA signatures -/

/-- 6: a certificate, whose first component is not read here. -/
structure Signed (ι : Type) (σ : ι → Type) where
  tbs : Encoding
  algorithm : ι
  signature : σ algorithm

def Certificate {ι : Type} {σ : ι → Type} (algorithm : Ty ι) (signature : (i : ι) → Ty (σ i)) : Ty (Signed ι σ) :=
  (Ty.sequence (.required .any fun _ => .required algorithm fun i => .required (signature i) fun _ => .nil)).as
    (fun c => ⟨c.tbs, c.algorithm, c.signature, ()⟩) fun v => ⟨v.1, v.2.1, v.2.2.1⟩

/-- 6: the octets that are signed and the signature, if the certificate names the algorithm `a`. -/
def Signed.parts {ι : Type} {σ : ι → Type} [DecidableEq ι] (a : ι) (c : Signed ι σ) : Option (Bytes × σ a) :=
  if h : c.algorithm = a then c.tbs.octets.map (·, h ▸ c.signature) else none

/-- 6: `ENC(R) || ENC(S)` is twice as long as a key. -/
abbrev Signature (a : {a : Algorithm // a.Signs}) := Vector Byte (2 * a.val.size)

def EdCertificate : Ty (Signed _ Signature) := Certificate (Algorithm.type.such _) fun _ => octetsInBits.sized _

/-- 6: PureEdDSA without a context. SHA-512 limits the length of the message. -/
def sign : (a : {a : Algorithm // a.Signs}) → Key a → Bytes → Option (Signature a)
  | ⟨.Ed25519, _⟩, k, M => if h : _ then some (Rfc8032.Ed25519.sign .Ed25519 k M h) else none
  | ⟨.Ed448, _⟩, k, M => some (Rfc8032.Ed448.sign (.Ed448 ⟨[], by simp⟩) k M)

def verify (e : Rfc8032.Equation) : (a : {a : Algorithm // a.Signs}) → Key a → Bytes → Signature a → Bool
  | ⟨.Ed25519, _⟩, A, M, s => if h : _ then Rfc8032.Ed25519.verify e .Ed25519 A M s h else false
  | ⟨.Ed448, _⟩, A, M, s => Rfc8032.Ed448.verify e (.Ed448 ⟨[], by simp⟩) A M s

/-- 6: the certificate for `tbs`. -/
def issue (a : {a : Algorithm // a.Signs}) (k : Key a) (tbs : Encoding) : Option Bytes :=
  (tbs.octets.bind (sign a k)).bind fun s => EdCertificate.encode ⟨tbs, a, s⟩

/-- 6: `x` is a certificate with a signature under the key `A`, and it names the algorithm of this key. -/
def issuedBy (e : Rfc8032.Equation) (A : (a : Algorithm) × Key a) (x : Bytes) : Bool :=
  if h : A.1.Signs then ((EdCertificate.decode x).bind (·.parts ⟨A.1, h⟩)).any fun (M, s) => verify e _ A.2 M s
  else false

/-! ## 7 Private key format -/

/-- 7: a type and a set of values. -/
def Attribute : Ty (Oid × Bag Encoding) := .pair .objectIdentifier (.setOf .any)

/-- 7: the fields that the version does not determine. -/
structure Package (ι : Type) (κ π : ι → Type) where
  algorithm : ι
  privateKey : κ algorithm
  attributes : Option (Bag (Oid × Bag Encoding))
  publicKey : Option (π algorithm)

/-- 7, A: the version is 1 if the public key is present and 0 otherwise. -/
def OneAsymmetricKey {ι : Type} {κ π : ι → Type} (algorithm : Ty ι) (privateKey : (i : ι) → Ty (κ i))
    (publicKey : (i : ι) → Ty (π i)) : Ty (Package ι κ π) :=
  (Ty.sequence (.required .integer fun _ => .required algorithm fun i => .required (privateKey i) fun _ =>
    .optional (.implicit (context 0) (.setOf Attribute)) (.optional (.implicit (context 1) (publicKey i)) .nil))).as
    (fun k => ⟨k.publicKey.isSome.toNat, k.algorithm, k.privateKey, k.attributes, k.publicKey, ()⟩)
    fun v => ⟨v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩

/-- 7: the type for algorithms of which nothing is known. -/
def anyPackage : Ty (Package (Oid × Option Encoding) (fun _ => Bytes) fun _ => Bits) :=
  OneAsymmetricKey anyAlgorithm (fun _ => .octetString) fun _ => .bitString

/-- 7. -/
def CurvePrivateKey (a : Algorithm) : Ty (Key a) := Ty.octetString.sized a.size

def PrivateKey : Ty (Package Algorithm Key Key) :=
  OneAsymmetricKey Algorithm.type (fun a => .containing false (CurvePrivateKey a)) fun a => octetsInBits.sized a.size

/-! ## 8, 11 Names -/

/-- 8: the name if the curve is known, and if it is not. -/
def Algorithm.name : Algorithm → String
  | X25519 => "X25519" | X448 => "X448" | Ed25519 => "Ed25519" | Ed448 => "Ed448"

def Algorithm.family (a : Algorithm) : String := if a.Signs then "EdDSA" else "ECDH"

/-- 11: the arc of the modules. -/
def idMod : Oid := {X := 1, Y := 3, rest := [6, 1, 5, 5, 7, 0]}
def module : Oid := idMod.child 93

/-! ## A Invalid encodings -/

/-- A: a private key for Diffie-Hellman is a multiple of the cofactor with its highest bit in a fixed place. -/
def Masked : (a : Algorithm) → Key a → Prop
  | .X25519, k => 8 ∣ natOfBytesLE k ∧ 2 ^ 254 ≤ natOfBytesLE k ∧ natOfBytesLE k < 2 ^ 255
  | .X448, k => 4 ∣ natOfBytesLE k ∧ 2 ^ 447 ≤ natOfBytesLE k
  | .Ed25519, _ | .Ed448, _ => True

instance (a k) : Decidable (Masked a k) := by cases a <;> unfold Masked <;> infer_instance

/-- A: a public key for EdDSA encodes a point. Each string is a key for Diffie-Hellman, after masking and reduction. -/
def wellFormed : (a : Algorithm) → Key a → Bool
  | .X25519, _ | .X448, _ => true
  | .Ed25519, A => (Rfc8032.Ed25519.decode A).isSome
  | .Ed448, A => (Rfc8032.Ed448.decode A).isSome

/-- A: the three kinds of error. -/
inductive Refusal
  | asn1 | key | mismatch
  deriving DecidableEq

def acceptPublic (x : Bytes) : Except Refusal ((a : Algorithm) × Key a) :=
  match PublicKey.decode x with
  | none => .error .asn1
  | some A => if wellFormed A.1 A.2 then .ok A else .error .key

/-- A: if `strict`, a key that is not masked is refused. Otherwise RFC 7748 masks it when it is used. -/
def acceptPrivate (strict : Bool) (x : Bytes) : Except Refusal (Package Algorithm Key Key) :=
  match PrivateKey.decode x with
  | none => .error .asn1
  | some k =>
    if strict ∧ ¬Masked k.algorithm k.privateKey then .error .key
    else if k.publicKey.all (· = derive k.algorithm k.privateKey) then .ok k else .error .mismatch

end Standards.Rfc8410Second
