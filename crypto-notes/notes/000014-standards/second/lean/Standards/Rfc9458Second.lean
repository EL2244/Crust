import Standards.Rfc9180

/-!
# RFC 9458, Oblivious HTTP (January 2024), second text

A format is read by the positions of its fields. A gateway is a table with a row for each header that it accepts.
Both ends keep of an exchange only what the response depends on, which is `enc` and the exported secret.
-/
namespace Standards.Rfc9458Second
open Rfc8032 (ascii)
open Rfc9180

/-- 2: the `w` bytes of `X` from position `i`, and the integer that they encode. -/
def slice (X : Bytes) (i w : Nat) (h : i + w ≤ X.length := by bound) : Vector Byte w := first w (X.drop i)

def word (X : Bytes) (i w : Nat) (h : i + w ≤ X.length := by bound) : BitVec (8 * w) :=
  .ofNat _ (natOfBytesBE (slice X i w))

/-! ## 3 Key configuration -/

/-- Figure 2. A symmetric algorithm is a word of 32 bits, and 4 to 65532 bytes hold 1 to 16383 of them. -/
structure KeyConfig where
  key_id : Byte
  kem_id : BitVec 16
  {Npk : Nat}
  publicKey : Vector Byte Npk
  {n : Nat}
  symmetric : Vector (BitVec 32) n
  count : 1 ≤ n ∧ n ≤ 16383

def symmetricAlgorithm (kdf_id aead_id : BitVec 16) : BitVec 32 := kdf_id ++ aead_id

def KeyConfig.bytes (c : KeyConfig) : Vector Byte (3 + c.Npk + 2 + c.n * 4) :=
  bytesBE (n := 3) (c.key_id ++ c.kem_id) ++ c.publicKey ++
    bytesBE (n := 2) (.ofNatLT (c.n * 4) (by have := c.count; omega)) ++ (c.symmetric.map (bytesBE (n := 4))).flatten

inductive ConfigError
  | malformed
  | unknownKEM
  deriving DecidableEq

/-- 3.1: the configuration that `X` encodes, for a reader who knows `Npk` for some KEMs. -/
def KeyConfig.read (known : BitVec 16 → Option Nat) (X : Bytes) : Except ConfigError KeyConfig :=
  if _ : 3 ≤ X.length then
    match known (word X 1 2) with
    | none => .error .unknownKEM
    | some Npk =>
      if _ : 3 + Npk + 2 ≤ X.length then
        let length := (word X (3 + Npk) 2).toNat
        if h : X.length = 3 + Npk + 2 + length ∧ 4 ∣ length ∧ 4 ≤ length ∧ length ≤ 65532 then
          .ok ⟨word X 0 1, word X 1 2, slice X 3 Npk,
            .ofFn (n := length / 4) fun j => word X (3 + Npk + 2 + 4 * j) 4, by omega⟩
        else .error .malformed
      else .error .malformed
  else .error .malformed

/-- 3.2: strings, each after its length, and the strings of which `X` is such a list. -/
def framed (parts : List {x : Bytes // x.length < 2 ^ 16}) : Bytes :=
  parts.flatMap fun x => (bytesBE (n := 2) (.ofNatLT x.1.length x.2)).toList ++ x.1

def frames (X : Bytes) : Option (List Bytes) :=
  if X = [] then some []
  else if _ : 2 ≤ X.length then
    let length := (word X 0 2).toNat
    if _ : 2 + length ≤ X.length then ((slice X 2 length).toList :: ·) <$> frames (X.drop (2 + length)) else none
  else none
termination_by X.length

/-- 3.2: the content of the media type. -/
def collection (configs : List {c : KeyConfig // 3 + c.Npk + 2 + c.n * 4 < 2 ^ 16}) (_h : configs ≠ [] := by bound) :
    Bytes :=
  framed (configs.map fun c => ⟨c.1.bytes, by simpa using c.2⟩)

/-- 3.2: what a Client takes from a collection. It discards the whole if a part is malformed, and, if it is
`strict`, also if a part has a KEM that it does not know. Otherwise it passes over that part. -/
def readCollection (known : BitVec 16 → Option Nat) (strict : Bool) (X : Bytes) : Option (List KeyConfig) := do
  let results := (← frames X).map (KeyConfig.read known)
  guard (results ≠ [] ∧ ∀ r ∈ results, r matches .ok _ ∨ !strict ∧ r matches .error .unknownKEM)
  return results.filterMap Except.toOption

/-! ## 4 HPKE encapsulation -/

/-- 4.6: the two strings that name the format of the payload. -/
structure Labels where
  request : Bytes
  response : Bytes

def Labels.of (mediaType : String) : Labels := ⟨ascii (mediaType ++ " request"), ascii (mediaType ++ " response")⟩

def bhttp : Labels := .of "message/bhttp"

/-- 4.2: `max(Nn, Nk)`. -/
abbrev nonceLength (C : Ciphersuite) : Nat := max C.AEAD.Nn C.AEAD.Nk

/-- 4: a ciphersuite whose KDF admits the strings that it is given here. -/
structure Suite (ℓ : Labels) extends Ciphersuite where
  fits : 7 + 10 + 9 + (ℓ.request.length + 1 + 7) ≤ KDF.max_ikm ∧ 2 + 7 + 10 + 3 + ℓ.response.length ≤ KDF.max_info ∧
    KEM.Nenc + nonceLength toCiphersuite ≤ KDF.max_salt ∧ nonceLength toCiphersuite ≤ KDF.max_ikm

variable {ℓ : Labels}

/-- Figure 4: the first four fields. -/
def hdr (key_id : Byte) (C : Suite ℓ) : Vector Byte 7 :=
  bytesBE (key_id ++ C.KEM.kem_id ++ C.KDF.kdf_id ++ C.AEAD.aead_id)

/-- 4.3. -/
def info (ℓ : Labels) (hdr : Vector Byte 7) : Bytes := ℓ.request ++ 0 :: hdr

theorem Suite.lengths (C : Suite ℓ) (hdr : Vector Byte 7) : Lengths C.toCiphersuite (info ℓ hdr) [] [] := by
  have := C.fits; simp [Lengths, info] at *; omega

theorem Suite.exportLengths (C : Suite ℓ) : ExportLengths C.toCiphersuite ℓ.response (nonceLength C.toCiphersuite) := by
  have := C.fits; have := C.sizes; simp only [ExportLengths, nonceLength]; omega

/-- 4.3, 4.4: what is kept for the response. -/
structure Exchange (C : Suite ℓ) where
  enc : Vector Byte C.KEM.Nenc
  secret : Vector Byte (nonceLength C.toCiphersuite)

/-- 4.3: `pkR`, if the configuration offers the suite. -/
def KeyConfig.pkR (c : KeyConfig) (C : Suite ℓ) : Option C.KEM.PublicKey :=
  if h : c.Npk = C.KEM.Npk ∧ c.kem_id = C.KEM.kem_id ∧
      symmetricAlgorithm C.KDF.kdf_id C.AEAD.aead_id ∈ c.symmetric then
    C.KEM.DeserializePublicKey (c.publicKey.cast h.1)
  else none

/-- 4.3: the Client seals and exports once, after one setup. -/
def encapsulateRequest (C : Suite ℓ) (key_id : Byte) (pkR : C.KEM.PublicKey) (request : Bytes)
    (random : C.KEM.EncapRandom) : Option (Vector Byte (7 + C.KEM.Nenc + (request.length + C.AEAD.Nt)) × Exchange C) := do
  let setup := SetupBaseS C.toCiphersuite pkR (info ℓ (hdr key_id C)) random (C.lengths _)
  let (enc, ct) ← Seal setup [] request
  let (_, secret) ← SendExport setup ℓ.response _ C.exportLengths
  return (hdr key_id C ++ enc ++ ct, ⟨enc, secret⟩)

/-- 4.3: a key, with a KDF and an AEAD algorithm that the gateway is willing to use with it. -/
structure Row (ℓ : Labels) where
  key_id : Byte
  suite : Suite ℓ
  skR : suite.KEM.PrivateKey

inductive RequestError
  | malformed
  | unknownKey
  | unwilling
  | undecryptable
  deriving DecidableEq

structure Received (ℓ : Labels) where
  suite : Suite ℓ
  request : Bytes
  exchange : Exchange suite

/-- 4.3: the row that the header names. The first three bytes name the key and its KEM. -/
def findRow (gateway : List (Row ℓ)) (header : Vector Byte 7) : Except RequestError (Row ℓ) :=
  match gateway.find? fun r => hdr r.key_id r.suite = header with
  | some r => .ok r
  | none => if ∃ r ∈ gateway, first 3 (hdr r.key_id r.suite).toList = first 3 header.toList then .error .unwilling
    else .error .unknownKey

def decapsulateRequest (gateway : List (Row ℓ)) (X : Bytes) : Except RequestError (Received ℓ) :=
  if _ : 7 ≤ X.length then do
    let ⟨_, C, skR⟩ ← findRow gateway (slice X 0 7)
    if _ : 7 + C.KEM.Nenc ≤ X.length then
      let enc := slice X 7 C.KEM.Nenc
      let setup := SetupBaseR C.toCiphersuite enc skR (info ℓ (slice X 0 7)) (C.lengths _)
      match Open setup [] (X.drop (7 + C.KEM.Nenc)), ReceiveExport setup ℓ.response _ C.exportLengths with
      | some request, some secret => .ok ⟨C, request, enc, secret⟩
      | _, _ => .error .undecryptable
    else .error .malformed
  else .error .malformed

variable {C : Suite ℓ}

/-- 4.4. -/
def Exchange.prk (e : Exchange C) (response_nonce : Vector Byte (nonceLength C.toCiphersuite)) : Vector Byte C.KDF.Nh :=
  C.KDF.Extract (e.enc ++ response_nonce) e.secret (by simpa using C.fits.2.2)

/-- 4.4: what both ends have in common, the AEAD function `F` with its key, nonce and associated data. -/
def Exchange.keyed {α : Type} (e : Exchange C) (response_nonce : Vector Byte (nonceLength C.toCiphersuite))
    (F : Vector Byte C.AEAD.Nk → Vector Byte C.AEAD.Nn → Bytes → α) : α :=
  have := C.sizes
  let prk := e.prk response_nonce
  F (C.KDF.Expand prk (ascii "key") _) (C.KDF.Expand prk (ascii "nonce") _) []

def Exchange.encapsulate (e : Exchange C) (response : Bytes) (random : RBG (nonceLength C.toCiphersuite)) :
    Option (Vector Byte (nonceLength C.toCiphersuite + (response.length + C.AEAD.Nt))) := do
  let response_nonce ← random
  (e.keyed response_nonce C.AEAD.Seal response).map (response_nonce ++ ·)

def Exchange.decapsulate (e : Exchange C) (X : Bytes) : Option Bytes :=
  if _ : nonceLength C.toCiphersuite ≤ X.length then
    e.keyed (first _ X) C.AEAD.Open (X.drop (nonceLength C.toCiphersuite))
  else none

end Standards.Rfc9458Second
