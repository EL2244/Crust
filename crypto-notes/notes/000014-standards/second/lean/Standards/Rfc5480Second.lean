import Standards.Basic.Lemmas
import Standards.Sec1
import Standards.X690Second

/-!
# RFC 5480, Elliptic Curve Cryptography Subject Public Key Information (March 2009), second text

What the document requires of an encoding is part of its type, so that a string that breaks a rule represents no
value. Sets of key usages are numbers, as for every list of named bits. Section 3 includes RFC 8813.
-/
namespace Standards.Rfc5480Second
open X690Second

/-! ## 2 Subject public key information fields -/

/-- 2: the algorithm determines which parameters follow. -/
def AlgorithmIdentifier {ι : Type} {π : ι → Type} (algorithm : Ty ι) (parameters : (i : ι) → Components (π i)) :
    Ty ((i : ι) × π i) :=
  .sequence (.required algorithm parameters)

/-- 2: the algorithm identifier determines how the bit string is read. -/
def SubjectPublicKeyInfo {ι : Type} {κ : ι → Type} (algorithm : Ty ι) (key : (i : ι) → Ty (κ i)) : Ty ((i : ι) × κ i) :=
  (Ty.sequence (.required algorithm fun i => .required (key i) fun _ => .nil)).as
    (fun v => ⟨v.1, v.2, ()⟩) fun v => ⟨v.1, v.2.1⟩

/-- 2: the two types for algorithms of which nothing is known. -/
def anyAlgorithm : Ty (Oid × Option Encoding) :=
  (AlgorithmIdentifier .objectIdentifier fun _ => .optional .any .nil).as
    (fun v => ⟨v.1, v.2, ()⟩) fun v => (v.1, v.2.1)

def anyKey : Ty ((_ : Oid × Option Encoding) × Bits) := SubjectPublicKeyInfo anyAlgorithm fun _ => .bitString

/-- 2.1: the object identifiers of the members of a list. -/
def named {ι : Type} (all : List ι) (id : ι → Oid)
    (h : ∀ i, all.find? (id · = id i) = some i := by intro i; cases i <;> decide) : Ty ι :=
  .via .objectIdentifier id (fun o => all.find? (id · = o)) h

/-- 2: an algorithm identifier whose parameters are absent. -/
def bare {ι : Type} (algorithm : Ty ι) : Ty ι := (AlgorithmIdentifier algorithm fun _ => .nil).as (⟨·, ()⟩) (·.1)

/-- 2.1.1, 2.1.1.1: arcs that several identifiers share. -/
def us : Oid := {X := 1, Y := 2, rest := [840]}
def ansiX962 : Oid := us.child 10045
def certicom : Oid := {X := 1, Y := 3, rest := [132]}

/-- 2.1: what a key may be used for. -/
inductive Use
  | unrestricted | ecDH | ecMQV
  deriving DecidableEq

/-- 2.1.1, 2.1.2. -/
def Use.id : Use → Oid
  | unrestricted => (ansiX962.child 2).child 1
  | ecDH => (certicom.child 1).child 12
  | ecMQV => (certicom.child 1).child 13

/-- 2.1.1: a choice with one alternative. -/
def ECParameters : Ty Oid := .objectIdentifier

/-- 2.1.1.1. -/
inductive NamedCurve
  | secp192r1 | sect163k1 | sect163r2 | secp224r1 | sect233k1 | sect233r1 | secp256r1 | sect283k1 | sect283r1
  | secp384r1 | sect409k1 | sect409r1 | secp521r1 | sect571k1 | sect571r1
  deriving DecidableEq

open NamedCurve in
def NamedCurve.all : List NamedCurve := [secp192r1, sect163k1, sect163r2, secp224r1, sect233k1, sect233r1, secp256r1,
  sect283k1, sect283r1, secp384r1, sect409k1, sect409r1, secp521r1, sect571k1, sect571r1]

def NamedCurve.id : NamedCurve → Oid :=
  let prime := ((ansiX962.child 3).child 1).child
  let curve := (certicom.child 0).child
  fun
  | secp192r1 => prime 1 | secp256r1 => prime 7
  | secp224r1 => curve 33 | secp384r1 => curve 34 | secp521r1 => curve 35
  | sect163k1 => curve 1 | sect163r2 => curve 15
  | sect233k1 => curve 26 | sect233r1 => curve 27
  | sect283k1 => curve 16 | sect283r1 => curve 17
  | sect409k1 => curve 36 | sect409r1 => curve 37
  | sect571k1 => curve 38 | sect571r1 => curve 39

open Sp800186 in
/-- 2.1.1.1: the domain parameters that a name stands for. -/
def NamedCurve.domain : NamedCurve → (K : Fq) × Domain K
  | secp192r1 => ⟨_, P192⟩ | secp224r1 => ⟨_, P224⟩ | secp256r1 => ⟨_, P256⟩ | secp384r1 => ⟨_, P384⟩
  | secp521r1 => ⟨_, P521⟩
  | sect163k1 => ⟨_, K163⟩ | sect233k1 => ⟨_, K233⟩ | sect283k1 => ⟨_, K283⟩ | sect409k1 => ⟨_, K409⟩
  | sect571k1 => ⟨_, K571⟩
  | sect163r2 => ⟨_, B163⟩ | sect233r1 => ⟨_, B233⟩ | sect283r1 => ⟨_, B283⟩ | sect409r1 => ⟨_, B409⟩
  | sect571r1 => ⟨_, B571⟩

/-- 2.2: a bit string that holds an octet string. -/
def octetsInBits : Ty Bytes :=
  Ty.bitString.as bitsOfBytesMsb (fun b => bytesOfBitsMsb (n := b.length / 8) (first _ b)) fun x =>
    bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb]; simp [List.take_of_length_le])

/-- 2.2: the octet strings that begin with one of the three allowed octets. -/
abbrev ECPoint := {x : Bytes // x.head? ∈ [some 0x02, some 0x03, some 0x04]}

/-- 2: the value of the field for an elliptic curve key. -/
structure PublicKey where
  use : Use
  curve : Oid
  point : ECPoint

def PublicKey.type : Ty PublicKey :=
  (SubjectPublicKeyInfo ((named [.unrestricted, .ecDH, .ecMQV] Use.id).pair ECParameters) fun _ =>
    (octetsInBits.such _ : Ty ECPoint)).as (fun k => ⟨(k.use, k.curve), k.point⟩) fun v => ⟨v.1.1, v.1.2, v.2⟩

/-- 2.2: the key for a point on a named curve. -/
def PublicKey.ofPoint (use : Use) (c : NamedCurve) (compress : Bool) (Q : c.domain.1 × c.domain.1) : PublicKey :=
  ⟨use, c.id, Sec1.pointToOctets compress (some Q), by
    cases compress <;> simp only [Sec1.pointToOctets, ↓reduceIte, Bool.false_eq_true] <;> (try split) <;> simp⟩

/-! ## 3 Key usage bits -/

/-- 3: the named bits of RFC 5280, 4.2.1.3. -/
def digitalSignature : Nat := 2 ^ 0
def nonRepudiation : Nat := 2 ^ 1
def keyEncipherment : Nat := 2 ^ 2
def dataEncipherment : Nat := 2 ^ 3
def keyAgreement : Nat := 2 ^ 4
def keyCertSign : Nat := 2 ^ 5
def cRLSign : Nat := 2 ^ 6
def encipherOnly : Nat := 2 ^ 7
def decipherOnly : Nat := 2 ^ 8

def KeyUsage : Ty Nat := .namedBits

/-- 3: inclusion of sets, and sets with a common member. -/
abbrev Within (u S : Nat) : Prop := u &&& S = u
abbrev Meets (u S : Nat) : Prop := u &&& S ≠ 0

/-- 3: what RFC 5280 asks of every certificate. -/
abbrev General (ca : Bool) (u : Nat) : Prop := u ≠ 0 ∧ (Meets u keyCertSign → ca)

/-- 3: either of the two bits, and only with `keyAgreement`. -/
abbrev OneWay (u : Nat) : Prop :=
  ¬Within (encipherOnly ||| decipherOnly) u ∧ (Meets u (encipherOnly ||| decipherOnly) → Meets u keyAgreement)

/-- 3: the sets that the requirements allow. -/
def Permitted (use : Use) (ca : Bool) (u : Nat) : Prop :=
  OneWay u ∧
    if use = .unrestricted then
      Within u (digitalSignature ||| nonRepudiation ||| keyAgreement ||| encipherOnly ||| decipherOnly |||
        if ca then keyCertSign ||| cRLSign else 0)
    else
      Meets u keyAgreement ∧
        ¬Meets u (digitalSignature ||| nonRepudiation ||| keyEncipherment ||| dataEncipherment ||| keyCertSign |||
          cRLSign)

/-- 3: the recommendation for a certification authority. -/
def Recommended (u : Nat) : Prop :=
  Meets u (keyCertSign ||| cRLSign) → ¬Meets u (keyAgreement ||| encipherOnly ||| decipherOnly)

instance (use ca u) : Decidable (Permitted use ca u) := by unfold Permitted; infer_instance
instance (u) : Decidable (Recommended u) := by unfold Recommended; infer_instance

/-! ## 4 Security considerations -/

/-- 4: the row of the first table for a key size or a digest of `size` bits. -/
def strength (size : Nat) : Option Nat := ([80, 112, 128, 192, 256].filter (2 * · ≤ size)).max?

/-- 4: the size of a key is the length of the order of the base point. -/
def NamedCurve.keySize (c : NamedCurve) : Nat := c.domain.2.n.log2 + 1

/-- 4: the digests of the tables. -/
inductive Digest
  | sha1 | sha224 | sha256 | sha384 | sha512
  deriving DecidableEq

def Digest.all : List Digest := [sha1, sha224, sha256, sha384, sha512]

def Digest.size : Digest → Nat
  | sha1 => 160 | sha224 => 224 | sha256 => 256 | sha384 => 384 | sha512 => 512

/-- 4: the digests and curves in the row for `s` bits of security. -/
def digests (s : Nat) : List Digest := Digest.all.filter (2 * s ≤ ·.size)
def curves (s : Nat) : List NamedCurve := NamedCurve.all.filter (strength ·.keySize = some s)

/-- 4: the second table takes the shortest digest in the row from SHA-256 on, and the curve over a prime field. -/
def recommended (s : Nat) : Option Digest × Option NamedCurve :=
  ((digests s).find? (256 ≤ ·.size), (curves s).find? (·.domain.1 matches @Fq.prime ..))

/-- 4: how far a candidate is validated. -/
inductive Validation
  | subgroup | group
  deriving DecidableEq

/-- 4: why a string gives no key. -/
inductive Refusal
  | encoding | curve | point | order
  deriving DecidableEq

/-- 2.1.1, 2.2, 4: the point that a string represents. -/
def accept (v : Validation) (x : Bytes) : Except Refusal (Use × (c : NamedCurve) × (c.domain.1 × c.domain.1)) :=
  match PublicKey.type.decode x with
  | none => .error .encoding
  | some k =>
    match NamedCurve.all.find? (·.id = k.curve) with
    | none => .error .curve
    | some c =>
      match (Sec1.octetsToPoint c.domain.2.toCurve k.point).join with
      | none => .error .point
      | some Q =>
        if v = .subgroup → c.domain.2.mul c.domain.2.n (some Q) = none then .ok (k.use, ⟨c, Q⟩) else .error .order

/-! ## A ASN.1 module -/

/-- A. -/
def module : Oid := {X := 1, Y := 3, rest := [6, 1, 5, 5, 7, 0, 45]}
def rsadsi : Oid := us.child 113549
def pkcs1 : Oid := (rsadsi.child 1).child 1
def x9algorithm : Oid := (us.child 10040).child 4
def gov : Oid := {X := 2, Y := 16, rest := [840, 1, 101]}
def nistAlgorithm : Oid := (gov.child 3).child 4

/-- A: what the comments say of the parameters. -/
inductive Rule
  | null | preferredAbsent | absent

abbrev Rule.Value : Rule → Type
  | null => (_ : Unit) × Unit
  | preferredAbsent => Option Unit × Unit
  | absent => Unit

def Rule.parameters : (r : Rule) → Components r.Value
  | null => .required .null fun _ => .nil
  | preferredAbsent => .optional .null .nil
  | absent => .nil

/-- A: the digest and signature algorithms. -/
inductive Algorithm
  | md2 | md5 | sha (d : Digest)
  | md2WithRSA | md5WithRSA | sha1WithRSA
  | dsaWithSha1 | dsaWithSha224 | dsaWithSha256
  | ecdsaWith (d : Digest)
  deriving DecidableEq

def Algorithm.all : List Algorithm := [md2, md5, md2WithRSA, md5WithRSA, sha1WithRSA, dsaWithSha1, dsaWithSha224,
  dsaWithSha256] ++ Digest.all.map sha ++ Digest.all.map ecdsaWith

def Algorithm.id : Algorithm → Oid
  | md2 => (rsadsi.child 2).child 2
  | md5 => (rsadsi.child 2).child 5
  | sha .sha1 => {X := 1, Y := 3, rest := [14, 3, 2, 26]}
  | sha .sha224 => (nistAlgorithm.child 2).child 4
  | sha .sha256 => (nistAlgorithm.child 2).child 1
  | sha .sha384 => (nistAlgorithm.child 2).child 2
  | sha .sha512 => (nistAlgorithm.child 2).child 3
  | md2WithRSA => pkcs1.child 2
  | md5WithRSA => pkcs1.child 4
  | sha1WithRSA => pkcs1.child 5
  | dsaWithSha1 => x9algorithm.child 3
  | dsaWithSha224 => (nistAlgorithm.child 3).child 1
  | dsaWithSha256 => (nistAlgorithm.child 3).child 2
  | ecdsaWith .sha1 => (ansiX962.child 4).child 1
  | ecdsaWith .sha224 => ((ansiX962.child 4).child 3).child 1
  | ecdsaWith .sha256 => ((ansiX962.child 4).child 3).child 2
  | ecdsaWith .sha384 => ((ansiX962.child 4).child 3).child 3
  | ecdsaWith .sha512 => ((ansiX962.child 4).child 3).child 4

def Algorithm.rule : Algorithm → Rule
  | md2 | md5 | md2WithRSA | md5WithRSA | sha1WithRSA => .null
  | sha _ => .preferredAbsent
  | dsaWithSha1 | dsaWithSha224 | dsaWithSha256 | ecdsaWith _ => .absent

def Algorithm.type : Ty ((a : Algorithm) × a.rule.Value) :=
  AlgorithmIdentifier (named all id (by intro a; cases a <;> (try rename_i d; cases d) <;> decide)) (·.rule.parameters)

/-- A: public key algorithms, keys and parameters. -/
def rsaEncryption : Oid := pkcs1.child 1
def RSAPublicKey : Ty (Int × Int) := .pair .integer .integer
def dsa : Oid := x9algorithm.child 1
def DSAPublicKey : Ty Int := .integer
def DSSParms : Ty ((_p : Int) × (_q : Int) × (_g : Int) × Unit) :=
  .sequence (.required .integer fun _ => .required .integer fun _ => .required .integer fun _ => .nil)
def dhpublicnumber : Oid := ((us.child 10046).child 2).child 1
def DHPublicKey : Ty Int := .integer
def ValidationParms : Ty (Bits × Int) := .pair .bitString .integer
def DomainParameters : Ty ((_p : Int) × (_g : Int) × (_q : Int) × (Option Int × Option (Bits × Int) × Unit)) :=
  .sequence (.required .integer fun _ => .required .integer fun _ => .required .integer fun _ =>
    .optional .integer (.optional ValidationParms .nil))
def keyExchangeAlgorithm : Oid := (((gov.child 2).child 1).child 1).child 22
def KEAParmsId : Ty Bytes := .octetString

/-- A: `DSA-Sig-Value` and `ECDSA-Sig-Value`. -/
def SigValue : Ty (Int × Int) := .pair .integer .integer

end Standards.Rfc5480Second
