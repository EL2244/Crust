import Standards.Fips180.Fast
import Standards.Rfc5869
import Standards.Rfc7748
import Standards.Rfc8032
import Standards.Rfc8439
import Standards.Sp800186

/-!
# RFC 9180, Hybrid Public Key Encryption (February 2022), second text

The text writes one procedure for each mode, role and family of groups. Here a mode is a pair of flags that the
inputs determine, so that there is one encapsulation, one setup and one single-shot function for each role. An error
is a value, a context is the state of a monad, and what must not be called has no type. Masks, clamps and nonces
are arithmetic on numbers, and the sizes in the tables are computed. `Theorems/Rfc9180Second` recovers the steps and
tables of the text, and states the groups as Mathlib's. Section 8.2 comes first, since everything can fail.
-/
namespace Standards.Rfc9180Second
open Rfc8032 (ascii)

variable {w : Nat} {α : Type}

/-- 8.2: the seven errors of the list, the three exceptions of 5.1, an input beyond the limits of a KDF, and a
failure of the random bit generator. -/
inductive Error
  | ValidationError | DeserializeError | EncapError | DecapError | OpenError | MessageLimitReachedError
  | DeriveKeyPairError | inconsistentPSK | unneededPSK | missingPSK | tooLong | noRandomness
  deriving DecidableEq

abbrev Result := Except Error

/-- 8.2: the value, or else the error. -/
def Error.unless (e : Error) : Option α → Result α
  | some x => .ok x
  | none => .error e

/-! ## 3 Notation -/

inductive Role
  | S
  | R

/-- 3: the digits of a number in base 256, the most significant first. -/
def I2OSP (w : Nat) (n : Fin (256 ^ w)) : Vector Byte w := .ofFn fun i => .ofNat 8 (n.val / 256 ^ i.rev.val)

theorem natOfBytesLE_lt (x : Bytes) : natOfBytesLE x < 256 ^ x.length := by
  induction x with
  | nil => simp [natOfBytesLE]
  | cons b x ih => have := b.isLt; simp [natOfBytesLE, Nat.pow_succ] at *; omega

/-- 3. -/
def OS2IP (x : Vector Byte w) : Fin (256 ^ w) :=
  ⟨natOfBytesBE x, by simpa [natOfBytesBE] using natOfBytesLE_lt x.toList.reverse⟩

theorem pow_eq (w : Nat) : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]

/-- A string in quotation marks stands for its bytes in ASCII. -/
scoped instance : Coe String Bytes := ⟨ascii⟩

/-! ## 4 Cryptographic dependencies -/

/-- 4: an algorithm identifier. -/
abbrev Code := Fin (256 ^ 2)

/-- 4: an argument that can be left out, and that can be given only if `allowed`. -/
abbrev Given (allowed : Bool) (α : Type) := Option {_x : α // allowed}

/-- 4: `encap` is `Encap` without a key of the sender and `AuthEncap` with one, as a function of its random choices,
and so for `decap`. `DeriveKeyPair` gives the private key, and `pk` the other half of the pair. -/
structure KEM where
  id : Code
  (Nsecret Nenc Npk Nsk : Nat)
  Auth : Bool
  (SK PK Coins : Type)
  pk : SK → PK
  DeriveKeyPair : Bytes → Result SK
  SerializePublicKey : PK → Vector Byte Npk
  DeserializePublicKey : Vector Byte Npk → Result PK
  encap : PK → Given Auth SK → Coins → Result (Vector Byte Nsecret × Vector Byte Nenc)
  decap : Vector Byte Nenc → SK → Given Auth PK → Result (Vector Byte Nsecret)

def KEM.GenerateKeyPair (K : KEM) (random : RBG K.Nsk) : Result K.SK :=
  Error.noRandomness.unless random >>= fun ikm => K.DeriveKeyPair ikm

structure KDF where
  id : Code
  Nh : Nat
  Extract : (salt ikm : Bytes) → Result (Vector Byte Nh)
  Expand : (prk : Vector Byte Nh) → (info : Bytes) → (L : Nat) → Result (Vector Byte L)

structure AEAD where
  id : Code
  (Nk Nn Nt : Nat)
  Seal : Vector Byte Nk → Vector Byte Nn → (aad pt : Bytes) → Result (Vector Byte (pt.length + Nt))
  Open : Vector Byte Nk → Vector Byte Nn → (aad ct : Bytes) → Result Bytes

/-- 4, 5.3: a ciphersuite, which has no AEAD if it is for export only. -/
structure Suite where
  kem : KEM
  kdf : KDF
  aead : Option AEAD

/-- 4: where a KDF is used. -/
inductive Scope
  | kem (kem_id : Code)
  | hpke (kem_id kdf_id aead_id : Code)

/-- 4.1, 5.1. -/
def Scope.suite_id : Scope → Bytes
  | kem a => ascii "KEM" ++ I2OSP 2 a
  | hpke a b c => ascii "HPKE" ++ [a, b, c].flatMap (I2OSP 2 ·)

/-- 4: what the two labeled functions put before their input. -/
def Scope.header (s : Scope) (label : Bytes) : Bytes := ascii "HPKE-v1" ++ s.suite_id ++ label

def KDF.LabeledExtract (F : KDF) (s : Scope) (salt label ikm : Bytes) : Result (Vector Byte F.Nh) :=
  F.Extract salt (s.header label ++ ikm)

def KDF.LabeledExpand (F : KDF) (s : Scope) (prk : Vector Byte F.Nh) (label info : Bytes) (L : Nat) :
    Result (Vector Byte L) :=
  if h : L < 256 ^ 2 then F.Expand prk (I2OSP 2 ⟨L, h⟩ ++ s.header label ++ info) L else .error .tooLong

/-- 4.1: a Diffie-Hellman group. `sample` is the part of `DeriveKeyPair` that depends on the group, and asks for
strings by label and info. -/
structure Group where
  (Ndh Npk Nsk : Nat)
  (SK PK : Type)
  pk : SK → PK
  DH : SK → PK → Result (Vector Byte Ndh)
  SerializePublicKey : PK → Vector Byte Npk
  DeserializePublicKey : Vector Byte Npk → Result PK
  SerializePrivateKey : SK → Vector Byte Nsk
  DeserializePrivateKey : Vector Byte Nsk → Result SK
  sample : ((label info : Bytes) → Result (Vector Byte Nsk)) → Result SK

def ExtractAndExpand (F : KDF) (kem_id : Code) (dh kem_context : Bytes) : Result (Vector Byte F.Nh) :=
  F.LabeledExtract (.kem kem_id) "" "eae_prk" dh >>= (F.LabeledExpand (.kem kem_id) · "shared_secret" kem_context F.Nh)

/-- 4.1: the secret from a list of exchanges, the encapsulated key and the static public keys. -/
def Group.secret (G : Group) (F : KDF) (kem_id : Code) (exchanges : List (G.SK × G.PK)) (enc : Bytes)
    (static : List G.PK) : Result (Vector Byte F.Nh) :=
  exchanges.mapM (fun (sk, pk) => G.DH sk pk) >>= fun dh =>
    ExtractAndExpand F kem_id (dh.flatMap (·.toList)) (enc ++ static.flatMap (G.SerializePublicKey ·))

/-- 4.1, 7.1.3: each key of the sender, the ephemeral one first, is paired with the key of the recipient. -/
abbrev DHKEM (kem_id : Code) (G : Group) (F : KDF) : KEM :=
  { G with
    id := kem_id
    Nsecret := F.Nh
    Nenc := G.Npk
    Auth := true
    Coins := G.SK
    DeriveKeyPair ikm :=
      F.LabeledExtract (.kem kem_id) "" "dkp_prk" ikm >>= fun dkp_prk =>
        G.sample (F.LabeledExpand (.kem kem_id) dkp_prk · · G.Nsk)
    encap pkR skS skE :=
      let enc := G.SerializePublicKey (G.pk skE)
      let skS := skS.toList.map (·.val)
      (·, enc) <$> G.secret F kem_id ((skE :: skS).map (·, pkR)) enc (pkR :: skS.map G.pk)
    decap enc skR pkS :=
      let pkS := pkS.toList.map (·.val)
      G.DeserializePublicKey enc >>= fun pkE =>
        G.secret F kem_id ((pkE :: pkS).map (skR, ·)) enc (G.pk skR :: pkS) }

/-! ## 5 Hybrid public key encryption -/

/-- Table 1: whether a pre-shared key and a key pair of the sender are used. These are the two bits of the value. -/
structure Mode where
  (psk auth : Bool)

def Mode.value (m : Mode) : Byte :=
  .ofNatLT (m.psk.toNat + 2 * m.auth.toNat) (by cases m.psk <;> cases m.auth <;> decide)

/-- 5.1, 5.3. -/
def Suite.scope (S : Suite) : Scope := .hpke S.kem.id S.kdf.id (S.aead.elim 0xFFFF (·.id))

/-- 5.1: both fields differ from their defaults in the modes with a pre-shared key, and neither does in the others. -/
structure PSKInputs (mode : Mode) where
  (psk psk_id : Bytes)
  valid : (psk ≠ [] ↔ mode.psk) ∧ (psk_id ≠ [] ↔ mode.psk)

def VerifyPSKInputs (mode : Mode) (psk psk_id : Bytes) : Result (PSKInputs mode) :=
  if h : _ then .ok ⟨psk, psk_id, h⟩
  else .error (if psk = [] ↔ psk_id = [] then if mode.psk then .missingPSK else .unneededPSK else .inconsistentPSK)

structure KeyScheduleContext (Nh : Nat) where
  mode : Mode
  (psk_id_hash info_hash : Vector Byte Nh)

def KeyScheduleContext.serialize {Nh : Nat} (c : KeyScheduleContext Nh) : Vector Byte (1 + Nh + Nh) :=
  #v[c.mode.value] ++ c.psk_id_hash ++ c.info_hash

/-- 5.1: the two values from which the key schedule expands its outputs. -/
structure Schedule (S : Suite) where
  context : KeyScheduleContext S.kdf.Nh
  secret : Vector Byte S.kdf.Nh

def Suite.schedule (S : Suite) {mode : Mode} (shared_secret : Vector Byte S.kem.Nsecret) (info : Bytes)
    (p : PSKInputs mode) : Result (Schedule S) :=
  let extract := S.kdf.LabeledExtract S.scope
  .mk <$> (.mk mode <$> extract "" "psk_id_hash" p.psk_id <*> extract "" "info_hash" info)
    <*> extract shared_secret "secret" p.psk

def Schedule.expand {S : Suite} (σ : Schedule S) (label : Bytes) (L : Nat) : Result (Vector Byte L) :=
  S.kdf.LabeledExpand S.scope σ.secret label σ.context.serialize L

/-- 5.2: the AEAD parameters. -/
structure Channel (A : AEAD) where
  key : Vector Byte A.Nk
  base_nonce : Vector Byte A.Nn
  seq : Fin (256 ^ A.Nn)

/-- 5.3: a suite for export only has none. -/
abbrev Channel? : Option AEAD → Type
  | some A => Channel A
  | none => Unit

/-- 5.2. -/
structure Context (S : Suite) (role : Role) where
  channel : Channel? S.aead
  exporter_secret : Vector Byte S.kdf.Nh

/-- 5.1. -/
def Schedule.channel {S : Suite} (σ : Schedule S) : (aead : Option AEAD) → Result (Channel? aead)
  | some A => (Channel.mk · · 0) <$> σ.expand "key" A.Nk <*> σ.expand "base_nonce" A.Nn
  | none => .ok ()

def KeySchedule (S : Suite) (role : Role) (mode : Mode) (shared_secret : Vector Byte S.kem.Nsecret)
    (info psk psk_id : Bytes) : Result (Context S role) :=
  VerifyPSKInputs mode psk psk_id >>= S.schedule shared_secret info >>= fun σ =>
    .mk <$> σ.channel S.aead <*> σ.expand "exp" S.kdf.Nh

/-- 5.1.1, 5.1.2, 5.1.3, 5.1.4: the parameters that depend on the mode. `psk` holds the key and its identifier, and
`sender` the private key for the sender and the public key for the recipient. -/
structure Extras (K : KEM) (Key : Type) where
  psk : Option (Bytes × Bytes) := none
  sender : Given K.Auth Key := none

def Extras.KeySchedule {S : Suite} {Key : Type} (x : Extras S.kem Key) (role : Role) (info : Bytes)
    (shared_secret : Vector Byte S.kem.Nsecret) : Result (Context S role) :=
  Rfc9180Second.KeySchedule S role ⟨x.psk.isSome, x.sender.isSome⟩ shared_secret info
    (x.psk.elim "" (·.1)) (x.psk.elim "" (·.2))

def SetupS (S : Suite) (pkR : S.kem.PK) (info : Bytes) (x : Extras S.kem S.kem.SK) (coins : S.kem.Coins) :
    Result (Vector Byte S.kem.Nenc × Context S .S) :=
  S.kem.encap pkR x.sender coins >>= fun (shared_secret, enc) => (enc, ·) <$> x.KeySchedule .S info shared_secret

def SetupR (S : Suite) (enc : Vector Byte S.kem.Nenc) (skR : S.kem.SK) (info : Bytes) (x : Extras S.kem S.kem.PK) :
    Result (Context S .R) :=
  S.kem.decap enc skR x.sender >>= x.KeySchedule .R info

variable {K : KEM} {F : KDF} {A : AEAD} {S : Suite} {role : Role}

/-- 5.2: the exclusive or of two numbers. -/
def ComputeNonce (base_nonce : Vector Byte w) (seq : Fin (256 ^ w)) : Vector Byte w :=
  I2OSP w ⟨(OS2IP base_nonce).val ^^^ seq.val, by
    have := (OS2IP base_nonce).isLt; have := seq.isLt
    simp only [pow_eq] at *; exact Nat.xor_lt_two_pow ‹_› ‹_›⟩

/-- 5.2: the next number, if it has as many bytes. -/
def IncrementSeq (seq : Fin (256 ^ w)) : Result (Fin (256 ^ w)) :=
  if h : seq.val + 1 < 256 ^ w then .ok ⟨seq.val + 1, h⟩ else .error .MessageLimitReachedError

/-- 5.2: an operation of the AEAD with the key and the current nonce. -/
def Context.step (operation : Vector Byte A.Nk → Vector Byte A.Nn → Result α) :
    StateT (Context ⟨K, F, some A⟩ role) Result α := fun ⟨⟨key, base_nonce, seq⟩, exporter_secret⟩ =>
  (fun x seq => (x, ⟨⟨key, base_nonce, seq⟩, exporter_secret⟩))
    <$> operation key (ComputeNonce base_nonce seq) <*> IncrementSeq seq

def Context.Seal (aad pt : Bytes) : StateT (Context ⟨K, F, some A⟩ .S) Result (Vector Byte (pt.length + A.Nt)) :=
  step (A.Seal · · aad pt)

def Context.Open (aad ct : Bytes) : StateT (Context ⟨K, F, some A⟩ .R) Result Bytes :=
  step (A.Open · · aad ct)

/-- 5.3. -/
def Context.Export (c : Context S role) (exporter_context : Bytes) (L : Nat) : Result (Vector Byte L) :=
  S.kdf.LabeledExpand S.scope c.exporter_secret "sec" exporter_context L

/-! ## 6 Single-shot APIs -/

/-- 6.1. -/
def Seal (pkR : K.PK) (info aad pt : Bytes) (x : Extras K K.SK) (coins : K.Coins) :
    Result (Vector Byte K.Nenc × Vector Byte (pt.length + A.Nt)) :=
  SetupS ⟨K, F, some A⟩ pkR info x coins >>= fun (enc, ctx) => (enc, ·) <$> (Context.Seal aad pt).run' ctx

def Open (enc : Vector Byte K.Nenc) (skR : K.SK) (info aad ct : Bytes) (x : Extras K K.PK) : Result Bytes :=
  SetupR ⟨K, F, some A⟩ enc skR info x >>= (Context.Open aad ct).run'

/-- 6.2. -/
def SendExport (pkR : S.kem.PK) (info exporter_context : Bytes) (L : Nat) (x : Extras S.kem S.kem.SK)
    (coins : S.kem.Coins) : Result (Vector Byte S.kem.Nenc × Vector Byte L) :=
  SetupS S pkR info x coins >>= fun (enc, ctx) => (enc, ·) <$> ctx.Export exporter_context L

def ReceiveExport (enc : Vector Byte S.kem.Nenc) (skR : S.kem.SK) (info exporter_context : Bytes) (L : Nat)
    (x : Extras S.kem S.kem.PK) : Result (Vector Byte L) :=
  SetupR S enc skR info x >>= (·.Export exporter_context L)

/-! ## 7 Algorithm identifiers -/

/-- 7.2. -/
abbrev HKDF (id : Code) (H : Hash) : KDF where
  id := id
  Nh := H.L
  Extract salt ikm := if h : _ then .ok (Rfc5869.HKDF_Extract H salt ikm h) else .error .tooLong
  Expand prk info L :=
    if h : L ≤ 255 * H.L ∧ H.B + H.L + info.length + 1 < H.max then
      .ok (Rfc5869.HKDF_Expand H prk info L (by bound) (by have := H.sizes; bound))
    else .error .tooLong

/-- Table 3. -/
abbrev HKDF_SHA256 := HKDF 0x0001 Fips180.SHA256.bytes
abbrev HKDF_SHA384 := HKDF 0x0002 Fips180.SHA384.bytes
abbrev HKDF_SHA512 := HKDF 0x0003 Fips180.SHA512.bytes
def kdfs : List KDF := [HKDF_SHA256, HKDF_SHA384, HKDF_SHA512]

/-- 7.2.1: the two expressions. -/
def maxIkm (H : Hash) (s : Scope) (label : Bytes) : Int :=
  (H.max - 1) - H.B - (ascii "HPKE-v1").length - s.suite_id.length - label.length
def maxInfo (H : Hash) (s : Scope) (label : Bytes) : Int := maxIkm H s label - H.L - 2 - 1

/-- 7.1.1: the number of bytes of `m`. -/
def width (m : Nat) : Nat := m.log2 / 8 + 1

theorem lt_width (m : Nat) : m < 256 ^ width m :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (pow_eq _ ▸ Nat.pow_le_pow_right (by omega) (by unfold width; omega))

/-- 7.1.1, 7.1.2: a coordinate or a scalar as a string, and back. -/
def encode {m : Nat} (a : GF m) : Vector Byte (width m) := I2OSP _ ⟨a.val, Nat.lt_trans (Fin.isLt a) (lt_width m)⟩
def decode (m : Nat) (x : Vector Byte (width m)) : Result (GF m) :=
  Error.DeserializeError.unless (GF.ofNat? m (OS2IP x))

namespace Nist
variable {p : Nat} [NeZero p] (D : Domain (.prime p))

/-- 7.1.2: a private key given as any integer. -/
def serializeInteger (k : Int) : Vector Byte (width D.n) := encode (k mod D.n)

/-- 7.1.2: a scalar that holds its public key, which is not the point at infinity. -/
structure PrivateKey where
  d : GF D.n
  Q : GF p × GF p
  eq : D.mul d.val D.G = some Q

def PrivateKey.ofScalar (d : GF D.n) : Option (PrivateKey D) :=
  match h : D.mul d.val D.G with
  | some Q => some ⟨d, Q, h⟩
  | none => none

/-- 7.1.4: a pair of field elements has its coordinates in range and is not at infinity, so that the equation of the
curve is left to check. -/
def validate (e : Error) (P : GF p × GF p) : Result (GF p × GF p) := if D.OnCurve (some P) then .ok P else .error e

/-- 7.1.3: the key, if any, that the low bits of a string give, as many as the order has. -/
def candidate (bytes : Vector Byte (width D.n)) : Option (PrivateKey D) :=
  GF.ofNat? D.n ((OS2IP bytes).val % 2 ^ (D.n.log2 + 1)) >>= PrivateKey.ofScalar D

/-- 4.1, 7.1.1, 7.1.2, 7.1.3, 7.1.4. -/
abbrev group : Group where
  Ndh := width p
  Npk := 1 + width p + width p
  Nsk := width D.n
  SK := PrivateKey D
  PK := GF p × GF p
  pk := (·.Q)
  DH sk pk := validate D .ValidationError pk >>= fun P =>
    (encode ·.1) <$> Error.ValidationError.unless (D.mul sk.d.val P)
  SerializePublicKey P := #v[(0x04 : Byte)] ++ encode P.1 ++ encode P.2
  DeserializePublicKey M :=
    if M[0] = 0x04 then
      Prod.mk <$> decode p (.ofFn fun i => M[1 + i.val]) <*> decode p (.ofFn fun i => M[1 + width p + i.val])
        >>= validate D .DeserializeError
    else .error .DeserializeError
  SerializePrivateKey sk := encode sk.d
  DeserializePrivateKey M := decode D.n M >>= fun d => Error.DeserializeError.unless (PrivateKey.ofScalar D d)
  sample expand :=
    (List.finRange (256 ^ 1)).findSomeM? (fun counter => candidate D <$> expand "candidate" (I2OSP 1 counter))
      >>= Error.DeriveKeyPairError.unless

end Nist

/-- 7.1.2: the little-endian number that has bit `top` set, no higher bit, and the bits of `k` below, rounded
down to a multiple of the cofactor. -/
def clamp (top cofactor : Nat) (k : Vector Byte w) (h : top < 8 * w := by decide) : Vector Byte w :=
  (I2OSP w ⟨2 ^ top + (OS2IP k.reverse).val % 2 ^ top / cofactor * cofactor, by
    have := Nat.div_mul_le_self ((OS2IP k.reverse).val % 2 ^ top) cofactor
    have := Nat.mod_lt (OS2IP k.reverse).val (Nat.two_pow_pos top)
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show top + 1 ≤ 8 * w from h)
    have := pow_eq w; omega⟩).reverse

/-- 4.1, 7.1.1, 7.1.2, 7.1.3, 7.1.4: the group of a function `X` of RFC 7748. -/
abbrev montgomery (w : Nat) (X : Vector Byte w → Vector Byte w → Vector Byte w) (base : Vector Byte w)
    (clamp : Vector Byte w → Vector Byte w) (order : Nat) : Group where
  Ndh := w
  Npk := w
  Nsk := w
  SK := Vector Byte w
  PK := Vector Byte w
  pk := (X · base)
  DH sk pk := let dh := X sk pk; if (OS2IP dh).val = 0 then .error .ValidationError else .ok dh
  SerializePublicKey := id
  DeserializePublicKey := .ok
  SerializePrivateKey := clamp
  DeserializePrivateKey M :=
    if (OS2IP (clamp M).reverse).val % order = 0 then .error .DeserializeError else .ok (clamp M)
  sample expand := expand "sk" ""

open Rfc7748 in
/-- 7.1. -/
abbrev X25519 := montgomery 32 Rfc7748.X25519 base25519 (clamp 254 curve25519.cofactor ·) curve25519.order
open Rfc7748 in
abbrev X448 := montgomery 56 Rfc7748.X448 base448 (clamp 447 curve448.cofactor ·) curve448.order
abbrev P256 := Nist.group Sp800186.P256
abbrev P384 := Nist.group Sp800186.P384
abbrev P521 := Nist.group Sp800186.P521

/-- Table 2. -/
def dhkems : List (Code × Group × KDF) := [
  (0x0010, P256, HKDF_SHA256), (0x0011, P384, HKDF_SHA384), (0x0012, P521, HKDF_SHA512),
  (0x0020, X25519, HKDF_SHA256), (0x0021, X448, HKDF_SHA512)]
def kems : List KEM := dhkems.map fun (id, G, F) => DHKEM id G F

/-- 7.3, 10: an algorithm with the interface of RFC 5116, nonces of one length and tags of `Nt` bytes. -/
abbrev AEAD.of (id : Code) (X : Rfc5116.AEAD) (Nt : Nat) (h : ∀ p, X.C_LEN p = p + Nt := by intro; rfl) : AEAD where
  id := id
  Nk := X.K_LEN
  Nn := X.N_MIN
  Nt := Nt
  Seal key nonce aad pt := (·.cast (h _)) <$> Error.MessageLimitReachedError.unless (X.tryEncrypt key nonce pt aad)
  Open key nonce aad ct :=
    if aad.length ≤ X.A_MAX ∧ ct.length ≤ X.C_MAX then Error.OpenError.unless (X.tryDecrypt key nonce aad ct)
    else .error .MessageLimitReachedError

/-- Table 5. -/
abbrev AES_128_GCM := AEAD.of 0x0001 Rfc5116.AEAD_AES_128_GCM 16
abbrev AES_256_GCM := AEAD.of 0x0002 Rfc5116.AEAD_AES_256_GCM 16
abbrev ChaCha20Poly1305 := AEAD.of 0x0003 Rfc8439.AEAD_CHACHA20_POLY1305 16
def aeads : List (Option AEAD) := [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305, none]

/-! ## 9 Security considerations -/

/-- 9.8: the key and the nonce of the example. -/
def response (c : Context ⟨K, F, some A⟩ role) : Result (Vector Byte A.Nk × Vector Byte A.Nn) :=
  Prod.mk <$> c.Export "response key" A.Nk <*> c.Export "response nonce" A.Nn

end Standards.Rfc9180Second
