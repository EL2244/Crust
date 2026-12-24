import Standards.Pkix
import Standards.Rfc9474
import Standards.Rfc9497Second

/-!
# RFC 9578, Privacy Pass Issuance Protocols (June 2024), second text

Each message is a structure with its encoding and a reader, and each party is a function from the bytes that it receives
to the bytes that it sends. The structures of RFC 9577 that the protocols use stand under sections 3 and 8.2. HTTP and
JSON are left out.
-/
namespace Standards.Rfc9578Second
open Rfc9497Second Rfc9497Second.Context

/-! ## 2 Terminology -/

/-- 2: a reader consumes the front of a string. -/
abbrev Reader := StateT Bytes Option

def bytes (n : Nat) : Reader (Vector Byte n) := fun x => if h : n ≤ x.length then some (first n x, x.drop n) else none

def rest : Reader Bytes := fun x => some (x, [])

def uint16 : Reader (Fin (2 ^ 16)) := (fun b => ⟨256 * b[0].toNat + b[1].toNat, by omega⟩) <$> bytes 2

/-- 2: the value that a whole string holds. -/
def Reader.all {α : Type} (r : Reader α) (x : Bytes) : Option α :=
  match r x with
  | some (a, []) => some a
  | _ => none

/-- 2: the ways in which a step ends without a result. -/
inductive Failure
  | random                -- no random bytes
  | unprocessable         -- the issuer answers with the status 422
  | malformed             -- the response does not have the length of its structure
  | oprf (e : Error)      -- an error of RFC 9497
  | blindRsa              -- an error of RFC 9474
  deriving DecidableEq

def orFail {α : Type} (f : Failure) (x : Option α) : Except Failure α := x.elim (throw f) pure

def sha256 (x : Upto (2 ^ 61 - 1)) : Vector Byte 32 :=
  Fips180.SHA256.bytes x (by have := x.property; show _ < 2 ^ 61; omega)

/-! ## 8.2 Token types -/

/-- 8.2. -/
inductive TokenType | voprf | blindRsa
  deriving DecidableEq

/-- 8.2.1: the registered values, with those of 8.2.2. -/
def TokenType.value : TokenType → Nat
  | voprf => 0x0001
  | blindRsa => 0x0002

abbrev TokenType.Nk : TokenType → Nat
  | voprf => 48
  | blindRsa => 256

abbrev TokenType.Nid : TokenType → Nat
  | voprf | blindRsa => 32

def TokenType.bytes (t : TokenType) : Upto 2 := twoBytes t.value (by cases t <;> decide)

def TokenType.expect (t : TokenType) : Reader Unit := do guard ((← uint16).val = t.value)

/-! ## 3 Protocol overview -/

/-- 3: RFC 9577, 2.1.1. -/
structure TokenChallenge where
  tokenType : Fin (2 ^ 16)
  issuerName : {x : Input // x.val ≠ []}
  redemptionContext : Option (Vector Byte 32)
  originInfo : Input

def TokenChallenge.encode (c : TokenChallenge) : Upto (2 ^ 61 - 1) :=
  let context : Upto 33 := c.redemptionContext.elim ⟨[0], by decide⟩ fun x => exactly #v[32] ++ exactly x
  (twoBytes c.tokenType ++ framed c.issuerName ++ context ++ framed c.originInfo).within

def input : Reader Input := do
  let n ← uint16
  return (exactly (← bytes n)).within (by omega)

def TokenChallenge.read : Reader TokenChallenge := do
  let tokenType ← uint16
  let name ← input
  let size ← bytes 1
  let redemptionContext ← if size[0] = 0 then pure none else if size[0] = 32 then some <$> bytes 32 else failure
  let originInfo ← input
  if h : name.val ≠ [] then return ⟨tokenType, ⟨name, h⟩, redemptionContext, originInfo⟩ else failure

/-- 3: RFC 9577, 2.2.3. -/
structure AuthenticatorInput (t : TokenType) where
  nonce : Vector Byte 32
  challengeDigest : Vector Byte 32
  tokenKeyId : Vector Byte t.Nid

def AuthenticatorInput.encode {t : TokenType} (a : AuthenticatorInput t) : Input :=
  (t.bytes ++ exactly a.nonce ++ exactly a.challengeDigest ++ exactly a.tokenKeyId).within (by cases t <;> decide)

/-- 3: RFC 9577, 2.2.1. -/
structure Token (t : TokenType) extends AuthenticatorInput t where
  authenticator : Vector Byte t.Nk

def Token.encode {t : TokenType} (τ : Token t) : Bytes := τ.toAuthenticatorInput.encode ++ τ.authenticator

def Token.read (t : TokenType) : Reader (Token t) := do
  t.expect
  return ⟨⟨← bytes _, ← bytes _, ← bytes _⟩, ← bytes _⟩

/-! ## 4 Configuration -/

/-- Table 2: with the optional field, and the key after the removal of base64url. -/
structure DirectoryKey where
  tokenType : Nat
  tokenKey : Bytes
  notBefore : Option Nat

/-- Table 1. -/
structure Directory where
  issuerRequestUri : String
  tokenKeys : List DirectoryKey

/-- 4: the key that a client takes at the time `now`. -/
def Directory.preferred (D : Directory) (t : TokenType) (now : Nat) : Option DirectoryKey :=
  D.tokenKeys.find? fun k => k.tokenType = t.value ∧ ∀ time ∈ k.notBefore, time ≤ now

/-! ## What sections 5 and 6 share -/

/-- 5.1: the challenge, and `token_input`, as in 6.1. -/
abbrev Challenge := Upto (2 ^ 61 - 1)

def tokenInput (t : TokenType) (challenge : Challenge) (tokenKeyId : Vector Byte t.Nid) (random : RBG 32) :
    Except Failure (AuthenticatorInput t) :=
  (fun nonce => ⟨nonce, sha256 challenge, tokenKeyId⟩) <$> orFail .random random

/-- 5.1: the condition on the type in the challenge. -/
def Matches (t : TokenType) (challenge : Challenge) : Prop := t.bytes.val <+: challenge.val

/-- 5.1: the request of either type, as in 6.1. -/
def truncate (tokenKeyId : Vector Byte 32) : Byte := .ofFin (natOfBytesBE tokenKeyId mod 256)

structure TokenRequest where
  truncatedTokenKeyId : Byte
  blindedMsg : Bytes

def TokenRequest.encode (t : TokenType) (r : TokenRequest) : Bytes := t.bytes ++ r.truncatedTokenKeyId :: r.blindedMsg

def TokenRequest.read (t : TokenType) : Reader TokenRequest := do
  t.expect
  return ⟨(← bytes 1)[0], ← rest⟩

/-- 5.2: the three conditions, as in 6.2, with the key that the request selects and its blinded message. -/
def validate {Key : Type} (t : TokenType) (size : Nat) (id : Key → Vector Byte 32) (keys : List Key) (request : Bytes) :
    Except Failure (Key × Bytes) := orFail .unprocessable do
  let r ← (TokenRequest.read t).all request
  let key ← keys.find? fun k => truncate (id k) = r.truncatedTokenKeyId
  guard (r.blindedMsg.length = size)
  return (key, r.blindedMsg)

/-! ## 5 Privately verifiable tokens -/

namespace Private

/-- 5. -/
abbrev Scalar := GF P384.order
abbrev Element := Points Sp800186.P384
abbrev Keys := KeyPair Scalar Element

def context : Context Scalar Element := ⟨P384.suite, .voprf⟩

/-- 5.5. -/
def generateKeys (random : RBG context.Ns) : Except Failure Keys := do
  let seed ← orFail .random random
  (context.deriveFrom ((exactly seed).within (by decide)) (literal "PrivacyPass").within).mapError .oprf

def tokenKeyId (pkI : Element) : Vector Byte 32 := sha256 (context.serializeElement pkI).within

/-- 5.1: what the client stores, and its request. -/
structure Pending where
  pkI : Element
  input : AuthenticatorInput .voprf
  blinded : Blinded Scalar Element

def begin (pkI : Element) (challenge : Challenge) (random : RBG 32) (blind : NonZero Scalar) : Except Failure Pending := do
  let input ← tokenInput .voprf challenge (tokenKeyId pkI) random
  return ⟨pkI, input, ← (context.blind input.encode blind).mapError .oprf⟩

def Pending.request (s : Pending) : Bytes :=
  TokenRequest.encode .voprf ⟨truncate s.input.tokenKeyId, context.serializeElement s.blinded.element⟩

/-- 5.2. -/
def respond (keys : List Keys) (request : Bytes) (r : NonZero Scalar) : Except Failure Bytes := do
  let (key, blindedMsg) ← validate .voprf context.Ne (tokenKeyId ·.pkS) keys request
  let blinded ← (context.deserializeElement blindedMsg).mapError fun _ => .unprocessable
  let (evaluated, proof) := VOPRF.blindEvaluate context key #v[blinded] r
  return context.serializeElement evaluated[0] ++ (context.serializeProof proof).toList

/-- 5.3. -/
def Pending.finalize (s : Pending) (response : Bytes) : Except Failure (Token .voprf) := do
  let (msg, proof) ← orFail .malformed ((Prod.mk <$> bytes context.Ne <*> bytes (context.Ns + context.Ns)).all response)
  Except.mapError .oprf do
    let evaluated ← context.deserializeElement msg
    let outputs ← VOPRF.finalize context #v[s.blinded] #v[evaluated] s.pkI (← context.deserializeProof proof)
    return ⟨s.input, outputs[0]⟩

/-- 5.4. -/
def Valid (skI : Scalar) (τ : Token .voprf) : Prop :=
  (OPRF.evaluate context skI τ.toAuthenticatorInput.encode).toOption = some τ.authenticator

end Private

/-! ## 6 Publicly verifiable tokens -/

namespace Public
open Rfc8017 (PublicKey PrivateKey modBits)

/-- 6: the two variants of RFC 9474. -/
inductive Variant | pss | pssZero

def Variant.parameters : Variant → Rfc9474.Parameters
  | pss => Rfc9474.RSABSSA_SHA384_PSS_Deterministic.toParameters
  | pssZero => Rfc9474.RSABSSA_SHA384_PSSZERO_Deterministic.toParameters

/-- 6.5: a public key, and whether each of the two identifiers of SHA-384 in its encoding has the parameters NULL. -/
structure Key where
  pkI : PublicKey
  bits : modBits pkI.n = 2048
  small : pkI.e.val < pkI.n
  null : Bool × Bool := (false, false)

/-- 6.5: DER for contents of fewer than `2^16` bytes. -/
def tlv (tag : Byte) (contents : Bytes) : Bytes :=
  let n := contents.length
  tag :: (if n < 128 then [.ofNat 8 n] else if n < 256 then [0x81, .ofNat 8 n] else [0x82, .ofNat 8 (n / 256), .ofNat 8 n]) ++
    contents

def integer (x : Nat) : Bytes := tlv 0x02 (bytesBE (.ofNat (8 * (modBits x / 8 + 1)) x))

def sha384 (null : Bool) : Bytes :=
  tlv 0x30 (tlv 0x06 [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02] ++ if null then tlv 0x05 [] else [])

def pkcs1 (last : Byte) : Bytes := tlv 0x06 [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, last]

def Key.encode (K : Key) : Bytes :=
  tlv 0x30 (
    tlv 0x30 (pkcs1 10 ++ tlv 0x30 (
      tlv 0xa0 (sha384 K.null.1) ++ tlv 0xa1 (tlv 0x30 (pkcs1 8 ++ sha384 K.null.2)) ++ tlv 0xa2 (integer 48))) ++
    tlv 0x03 (0 :: tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e)))

theorem length_tlv (tag contents) : (tlv tag contents).length ≤ 4 + contents.length := by
  simp only [tlv]; split <;> (try split) <;> simp <;> omega

theorem Key.length_encode (K : Key) : K.encode.length ≤ 640 := by
  have : modBits K.pkI.e ≤ 2048 := K.bits ▸ Nat.succ_le_succ ((Nat.le_log2 (NeZero.ne _)).2
    (Nat.le_trans (Nat.log2_self_le (NeZero.ne _)) (Nat.le_of_lt K.small)))
  have a : ∀ x y, (tlv 0x30 (pkcs1 10 ++ tlv 0x30 (tlv 0xa0 (sha384 x) ++ tlv 0xa1 (tlv 0x30 (pkcs1 8 ++ sha384 y)) ++
    tlv 0xa2 (integer 48)))).length ≤ 67 := by decide +kernel
  have i (x) : (integer x).length ≤ 4 + (modBits x / 8 + 1) := by simpa [integer] using length_tlv _ (Vector.toList _)
  have := a K.null.1 K.null.2; have := i K.pkI.n; have := i K.pkI.e; have := K.bits
  have := length_tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e)
  have := length_tlv 0x03 (0 :: tlv 0x30 (integer K.pkI.n ++ integer K.pkI.e))
  refine Nat.le_trans (length_tlv ..) ?_
  simp only [List.length_append, List.length_cons] at *; omega

def Key.tokenKeyId (K : Key) : Vector Byte 32 := sha256 (Upto.within ⟨K.encode, K.length_encode⟩)

/-- 8.2.2: the key that a string encodes. -/
def Key.decode (buf : Bytes) : Option Key := do
  let I : Pkix.SubjectPublicKeyInfo ← X690.decode buf
  let pkI : PublicKey ← X690.decode (← Pkix.octets (I.subjectPublicKey.length / 8) I.subjectPublicKey)
  if h : modBits pkI.n = 2048 ∧ pkI.e.val < pkI.n then
    ([(false, false), (false, true), (true, false), (true, true)].map (Key.mk pkI h.1 h.2)).find? (·.encode = buf)
  else none

/-- 6.1: what the client stores, and its request. -/
structure Pending where
  variant : Variant
  key : Key
  input : AuthenticatorInput .blindRsa
  blindedMsg : Bytes
  blindInv : Nat

def begin (V : Variant) (K : Key) (challenge : Challenge) (random : RBG 32) (salt : RBG V.parameters.salt_len)
    (r : Rfc9474.random_integer_uniform 1 K.pkI.n) : Except Failure Pending := do
  let input ← tokenInput .blindRsa challenge K.tokenKeyId random
  let (msg, inv) ← orFail .blindRsa (Rfc9474.Blind V.parameters K.pkI (Rfc9474.PrepareIdentity input.encode) salt r)
  return ⟨V, K, input, msg, inv⟩

def Pending.request (s : Pending) : Bytes := TokenRequest.encode .blindRsa ⟨truncate s.input.tokenKeyId, s.blindedMsg⟩

/-- 6.2. -/
def respond (keys : List (Key × PrivateKey)) (request : Bytes) : Except Failure Bytes := do
  let ((K, skI), blindedMsg) ← validate .blindRsa TokenType.blindRsa.Nk (·.1.tokenKeyId) keys request
  orFail .blindRsa ((Rfc9474.BlindSign K.pkI skI blindedMsg).map (·.toList))

/-- 6.3. -/
def Pending.finalize (s : Pending) (response : Bytes) : Except Failure (Token .blindRsa) := do
  let blindSig ← orFail .malformed ((bytes TokenType.blindRsa.Nk).all response)
  let signature ← orFail .blindRsa
    (Rfc9474.Finalize s.variant.parameters s.key.pkI (Rfc9474.PrepareIdentity s.input.encode) blindSig s.blindInv)
  return ⟨s.input, signature.cast (by simp [Rfc9474.modulus_len, Rfc8017.k, s.key.bits, ceilDiv])⟩

/-- 6.4: as printed, and with the salt length of a variant. -/
def Valid (K : Key) (τ : Token .blindRsa) : Prop :=
  Rfc8017.RSASSA_PSS_VERIFY Fips180.SHA384.bytes (Rfc8017.MGF1 Fips180.SHA384.bytes) 48 K.pkI
    τ.toAuthenticatorInput.encode τ.authenticator

def ValidFor (V : Variant) (K : Key) (τ : Token .blindRsa) : Prop :=
  Rfc9474.Verify V.parameters K.pkI τ.toAuthenticatorInput.encode τ.authenticator

end Public
end Standards.Rfc9578Second
