import Standards.Rfc7515Second

/-!
# RFC 7516, JSON Web Encryption (May 2015), second text

The five key management modes have two effects: a mode either determines the CEK or gives a cipher that carries
it. One type describes a mode for the producer and for the recipient. The producer's headers are inputs, and an
algorithm refuses a header that does not record the parameters that it computes.
-/
namespace Standards.Rfc7516Second
open Rfc7515Second Json

variable {α V : Type} {n : Nat} [Json V]

/-! ## 2 Terminology -/

/-- 2: an AEAD algorithm with its lengths of keys and of initialization vectors, in octets. -/
structure ContentEncryption where
  (keyLength ivLength : Nat)
  encrypt : Vector Byte keyLength → Vector Byte ivLength → (aad plaintext : Bytes) → Result (Bytes × Bytes)
  decrypt : Vector Byte keyLength → Vector Byte ivLength → (aad ciphertext tag : Bytes) → Result Bytes

/-- 2: a cipher encrypts the CEK for a producer, and decrypts the Encrypted Key for a recipient. -/
abbrev Cipher := Bytes → Result Bytes

inductive KeyManagement
  | keyEncryption (cipher : Cipher)
  | keyWrapping (cipher : Cipher)
  | directKeyAgreement (agreed : Result Bytes)
  | keyAgreementWithKeyWrapping (agreed : Result Bytes) (cipher : (key : Bytes) → Cipher)
  | directEncryption (shared : Bytes)

/-- 2: the CEK, or the cipher that carries it. -/
def KeyManagement.effect : KeyManagement → Result (Bytes ⊕ Cipher)
  | keyEncryption cipher | keyWrapping cipher => pure (.inr cipher)
  | directKeyAgreement agreed => .inl <$> agreed
  | keyAgreementWithKeyWrapping agreed cipher => (.inr ∘ cipher) <$> agreed
  | directEncryption shared => pure (.inl shared)

/-! ## 3 Overview -/

/-- 3: the headers that all recipients share. -/
structure Shared (V : Type) where
  protectedHeader : Option String
  unprotectedHeader : Object V

/-- 3: the values that all recipients share. The AAD is absent if it is empty. -/
structure Content (V : Type) extends Shared V where
  (iv aad ciphertext tag : Bytes)

structure Recipient (V : Type) where
  header : Object V
  encryptedKey : Bytes

structure JWE (V : Type) extends Content V where
  recipients : List (Recipient V)

/-! ## 4 JOSE Header -/

/-- 4.1. -/
def registered : List String :=
  ["alg", "enc", "zip", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"]

/-- 4.1.13: the names that this specification and JWA define for use with JWE. -/
def defined : List String := registered ++ ["epk", "apu", "apv", "iv", "tag", "p2s", "p2c"]

/-- 4: the JOSE Header for one recipient, if the party can process it. -/
def Shared.accept (H : Shared V) (S : Support V) (perRecipient : Object V) : Result (Object V) := do
  let unprotected := [H.unprotectedHeader, perRecipient]
  let h ← joseHeader H.protectedHeader unprotected
  S.check defined unprotected h
  ensure .malformed (∀ u ∈ unprotected, (u.val.lookup "zip").isNone)
  return h

/-- 4.1.1: the mode and key that a party uses for a header, where the CEK has `keyLength` octets. -/
abbrev Keying (V : Type) := (alg : Ascii) → Object V → (keyLength : Nat) → Result KeyManagement

/-- 4.1.2 and 4.1.3: the supported values of "enc" and "zip". A compression writes by compressing. -/
structure Algorithms where
  enc : Ascii → Option ContentEncryption
  zip : String → Option (Format Bytes Bytes)

def Algorithms.encryption (A : Algorithms) (h : Object V) : Result ContentEncryption := do
  require .notUnderstood (A.enc (← algorithm h "enc"))

/-- 4.1.3. -/
def Algorithms.compression (A : Algorithms) (m : Members V) : Result (Format Bytes Bytes) :=
  require .notUnderstood do (← (optional "zip" string).read m).elim (some ⟨id, some⟩) A.zip

/-! ## 7 Serializations -/

/-- 7.1: a JWE with one recipient, no unprotected header and no AAD. -/
structure Compact where
  protectedHeader : String
  (encryptedKey iv ciphertext tag : Bytes)

def Compact.content (c : Compact) : Content V := ⟨⟨c.protectedHeader, .empty⟩, c.iv, [], c.ciphertext, c.tag⟩

def compact : Format String Compact := segments 5 ≫ {
  write c := #v[UTF8 c.protectedHeader, c.encryptedKey, c.iv, c.ciphertext, c.tag]
  read v := do return ⟨← utf8.read v[0], v[1], v[2], v[3], v[4]⟩}

/-- 7.2.1. -/
def octets (name : String) : Format (Members V) Bytes := unlessEmpty name encoded [] (·.isEmpty)

def Content.members : Format (Members V) (Content V) where
  write c := «protected».write c.protectedHeader ++ (unprotected "unprotected").write c.unprotectedHeader ++
    (octets "aad").write c.aad ++ (octets "iv").write c.iv ++ (required "ciphertext" encoded).write c.ciphertext ++
    (octets "tag").write c.tag
  read m := do return {
    protectedHeader := ← «protected».read m, unprotectedHeader := ← (unprotected "unprotected").read m
    aad := ← (octets "aad").read m, iv := ← (octets "iv").read m
    ciphertext := ← (required "ciphertext" encoded).read m, tag := ← (octets "tag").read m}

def Recipient.members : Format (Members V) (Recipient V) where
  write r := (unprotected "header").write r.header ++ (octets "encrypted_key").write r.encryptedKey
  read m := do return ⟨← (unprotected "header").read m, ← (octets "encrypted_key").read m⟩

def general (j : JWE V) : V :=
  record.write (Content.members.write j.toContent ++
    (required "recipients" (array ≫ (record ≫ Recipient.members).each)).write j.recipients)

/-- 7.2.2. -/
def flattened (c : Content V) (r : Recipient V) : V := record.write (Content.members.write c ++ Recipient.members.write r)

/-! ## 5 Producing and consuming JWEs -/

/-- 5: a string as a key or an initialization vector of `n` octets. -/
def sized (r : Refusal) (n : Nat) (X : Bytes) : Result (Vector Byte n) := require r ((Format.length n).read X)

/-- 5: the Additional Authenticated Data encryption parameter. -/
def additionalData (protectedHeader : Option String) (aad : Bytes) : Bytes :=
  ASCII (encodedHeader protectedHeader ++ if aad = [] then [] else period :: BASE64URL aad)

/-- 5.1: the CEK and the Encrypted Key. -/
def KeyManagement.send (mode : KeyManagement) (random : RBG n) : Result (Vector Byte n × Bytes) := do
  match ← mode.effect with
  -- 3., 5., 6.
  | .inl CEK => return (← sized .noKey n CEK, [])
  -- 2., 4.
  | .inr encrypt =>
    let CEK ← require .noRandomness random
    return (CEK, ← encrypt CEK)

/-- 5.1: the one value in a list that is not empty. -/
def common [DecidableEq α] (l : List α) : Option α := l.head?.filter fun a => ∀ b ∈ l, b = a

/-- 5.1: the logical values, which `general` and `flattened` serialize. The CEK is drawn once. -/
def encrypt (A : Algorithms) (H : Shared V) (recipients : List (Object V × Keying V)) (aad plaintext : Bytes)
    (randomCEK randomIV : (n : Nat) → RBG n) : Result (JWE V) := do
  -- 12.
  let headers ← recipients.mapM fun (perRecipient, _) => H.accept .producer perRecipient
  let enc ← require .malformed (common (← headers.mapM (algorithm · "enc")))
  let E ← require .notUnderstood (A.enc enc)
  -- 1., 8.
  let keys ← (headers.zip recipients).mapM fun (h, _, keying) => do
    (← keying (← algorithm h) h E.keyLength).send (randomCEK E.keyLength)
  let CEK ← require .noKey (common (keys.map (·.1)))
  -- 9.
  let IV ← (if E.ivLength = 0 then sized .malformed _ [] else require .noRandomness (randomIV E.ivLength))
  -- 11.
  let M := (← A.compression (← parse (V := V) H.protectedHeader)).write plaintext
  -- 13., 14., 15.
  let (C, T) ← E.encrypt CEK IV (additionalData H.protectedHeader aad) M
  return ⟨⟨H, IV, aad, C, T⟩, (recipients.zip keys).map fun ((perRecipient, _), _, EK) => ⟨perRecipient, EK⟩⟩

def encryptCompact (A : Algorithms) (protectedHeader : String) (keying : Keying V) (plaintext : Bytes)
    (randomCEK randomIV : (n : Nat) → RBG n) : Result String := do
  let j ← encrypt A ⟨protectedHeader, .empty⟩ [(.empty, keying)] [] plaintext randomCEK randomIV
  let [r] := j.recipients | throw .malformed
  -- 7., 10., 16., 17., 18., 19.
  return compact.write ⟨protectedHeader, r.encryptedKey, j.iv, j.ciphertext, j.tag⟩

/-- 5.2: the CEK. `substitute` is the random CEK of 11.5, and `none` for a recipient that substitutes nothing. -/
def KeyManagement.receive (mode : KeyManagement) (substitute : RBG n) (encryptedKey : Bytes) :
    Result (Vector Byte n) := do
  match ← mode.effect with
  -- 8., 10., 11.
  | .inl CEK => do ensure .malformed (encryptedKey = []); sized .noKey n CEK
  -- 9.
  | .inr decrypt => require .invalid ((decrypt encryptedKey >>= sized .invalid n).toOption <|> substitute)

section
variable (A : Algorithms) (S : Support V) (keying : Keying V) (substitute : (n : Nat) → RBG n)

/-- 5.2: the plaintext for one recipient. -/
def Content.decrypt (c : Content V) (r : Recipient V) : Result Bytes := do
  -- 3., 4., 5.
  let h ← c.accept S r.header
  let E ← A.encryption h
  let zip ← A.compression h.val
  -- 6., 7., 12.
  let CEK ← (← keying (← algorithm h) h E.keyLength).receive (substitute E.keyLength) r.encryptedKey
  -- 14., 15., 16.
  let M ← E.decrypt CEK (← sized .invalid _ c.iv) (additionalData c.protectedHeader c.aad) c.ciphertext c.tag
  -- 17.
  require .invalid (zip.read M)

def decryptCompact (representation : String) : Result Bytes := do
  -- 1., 2.
  let c ← require .malformed (compact.read representation)
  c.content.decrypt A S keying substitute ⟨.empty, c.encryptedKey⟩

/-- 5.2: what the headers have to pass for the JWE to be processed at all. -/
def JWE.admit (j : JWE V) : Result Unit := do
  let headers ← j.recipients.mapM fun r => j.accept S r.header
  discard (require .malformed (common (← headers.mapM (algorithm · "enc"))))

/-- 5.2: the plaintext of the first recipient that succeeds, and the outcome for each recipient. There is one draw
for each recipient. -/
def decryptJSON (substitutes : (n : Nat) → Nat → RBG n) (representation : String) :
    Result (Bytes × List (Result Bytes)) := do
  let m ← require .malformed (text representation >>= record.read)
  let c ← require .malformed (Content.members.read m)
  let recipients ← require .malformed (elements "recipients" m >>= Recipient.members.each.read)
  JWE.admit S ⟨c, recipients⟩
  -- 13.
  let outcomes := recipients.mapIdx fun i => c.decrypt A S keying (substitutes · i)
  -- 18.
  return (← require .invalid (outcomes.findSome? (·.toOption)), outcomes)

end

/-! ## 9 Distinguishing between JWS and JWE objects -/

/-- 9. -/
inductive Kind
  | JWS | JWE
  deriving DecidableEq

/-- 9: the kind for which exactly one of two tests holds. -/
def Kind.which : (isJWS isJWE : Bool) → Option Kind
  | true, false => some JWS
  | false, true => some JWE
  | _, _ => none

def Kind.byPeriods (representation : String) : Option Kind :=
  let periods := representation.toList.count '.'
  which (periods = 2) (periods = 4)

def Kind.byMembers (m : Members V) : Option Kind := which (m.lookup "payload").isSome (m.lookup "ciphertext").isSome

def Kind.byAlg (signs manages : Ascii → Bool) (h : Object V) : Option Kind := do
  let alg ← (algorithm h).toOption
  which (signs alg) (manages alg)

def Kind.byEnc (h : Object V) : Kind := if (h.val.lookup "enc").isSome then JWE else JWS

end Standards.Rfc7516Second
