import Standards.Rfc9420

/-!
# RFC 9605, Secure Frame (SFrame) (August 2024), second text

A header is a pair of terms of a small syntax, which has a spelling in bytes and a value. Fields that the figures
draw side by side are bit vectors joined by `++`. A client is a map from KID values to what it stores.
-/
namespace Standards.Rfc9605Second
open Rfc8032 (ascii)

/-! ## 4.3 SFrame header -/

/-- 4.3: a KID or a CTR as it stands in a header, in three bits of the config byte or in `k + 1` bytes after it. -/
inductive Compact
  | short (v : Fin 8)
  | long (k : Fin 8) (digits : Vector Byte (k + 1))

namespace Compact

/-- Figure 3: the flag with the three bits that follow it, and what is appended after the config byte. -/
def half : Compact → BitVec 4
  | short v => 0#1 ++ BitVec.ofFin (w := 3) v
  | long k _ => 1#1 ++ BitVec.ofFin (w := 3) k

def appended : Compact → Bytes
  | short _ => []
  | long _ digits => digits

/-- 4.3: the number that is meant. -/
def value : Compact → BitVec 64
  | short v => .ofNat 64 v
  | long _ digits => .ofNat 64 (natOfBytesBE digits)

/-- 4.3: neither the config byte nor `k` bytes would hold the value. -/
def Minimal : Compact → Prop
  | short _ => True
  | long k digits => 8 ≤ natOfBytesBE digits ∧ 256 ^ k.val ≤ natOfBytesBE digits

instance : DecidablePred Minimal
  | short _ => isTrue trivial
  | long .. => inferInstanceAs (Decidable (_ ∧ _))

/-- 4.3: the form that a sender uses. A number whose highest bit is `log2 x` has `log2 x / 8 + 1` digits. -/
def of (x : BitVec 64) : Compact :=
  if h : x.toNat < 8 then short ⟨x.toNat, h⟩
  else
    have : x.toNat.log2 < 64 := (Nat.log2_lt (by omega)).2 x.isLt
    long ⟨x.toNat.log2 / 8, by omega⟩ (bytesBE (x.setWidth _))

/-- 4.3: the term that half of a config byte announces at the start of `X`, and the rest of `X`. -/
def read (half : BitVec 4) (X : Bytes) : Option (Compact × Bytes) :=
  let k : Fin 8 := (half.setWidth 3).toFin
  if !half.msb then some (short k, X)
  else if h : k + 1 ≤ X.length then some (long k (first _ X), X.drop (k + 1))
  else none

end Compact

/-- Figure 4. -/
structure Header where
  KID : Compact
  CTR : Compact

def Header.bytes (H : Header) : Bytes := (H.KID.half ++ H.CTR.half) :: H.KID.appended ++ H.CTR.appended

def Header.Minimal (H : Header) : Prop := H.KID.Minimal ∧ H.CTR.Minimal

instance : DecidablePred Header.Minimal := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def Header.of (KID CTR : BitVec 64) : Header := ⟨.of KID, .of CTR⟩

/-- Figure 2: an SFrame ciphertext as its header and the output of the AEAD algorithm. -/
def split : Bytes → Option (Header × Bytes)
  | [] => none
  | config :: X => do
    let (KID, X) ← Compact.read (config.extractLsb' 4 4) X
    let (CTR, X) ← Compact.read (config.extractLsb' 0 4) X
    return (⟨KID, CTR⟩, X)

/-! ## 4.4 Encryption schema -/

/-- 4.4. -/
structure AEAD (Nk Nn Nt : Nat) where
  Encrypt : Vector Byte Nk → Vector Byte Nn → (aad pt : Bytes) → Option (Vector Byte (pt.length + Nt))
  Decrypt : Vector Byte Nk → Vector Byte Nn → (aad ct : Bytes) → Option Bytes

/-- 4.5: a cipher suite, whose nonces hold a CTR and whose hash function admits what HKDF is given here. -/
structure Suite where
  value : BitVec 16
  Hash : Hash
  {Nk Nn Nt : Nat}
  AEAD : AEAD Nk Nn Nt
  sizes : 8 ≤ Nn ∧ Nk ≤ 255 * Hash.L ∧ Nn ≤ 255 * Hash.L ∧ Hash.B + Hash.L + 33 + 1 < Hash.max := by decide

variable (S : Suite)

/-- 4.4.1. -/
abbrev BaseKey := {k : Bytes // S.Hash.B + k.length < S.Hash.max}

variable {S}

/-- 4.4.2. -/
def sframe_secret (base_key : BaseKey S) : Vector Byte S.Hash.L :=
  have := base_key.2
  Rfc5869.HKDF_Extract S.Hash [] base_key

/-- 4.4.2, 5.1: every value that is derived from a base key. -/
def derive (base_key : BaseKey S) (label : Bytes) (L : Nat)
    (h : label.length ≤ 33 ∧ L ≤ 255 * S.Hash.L := by bound) : Vector Byte L :=
  have := S.sizes
  Rfc5869.HKDF_Expand S.Hash (sframe_secret base_key) label L

/-- 4.4.2: the label for `key` or for `salt`. -/
def label (S : Suite) (word : String) (KID : BitVec 64) : Bytes :=
  ascii ("SFrame 1.0 Secret " ++ word ++ " ") ++ bytesBE (n := 10) (KID ++ S.value)

def sframe_key (base_key : BaseKey S) (KID : BitVec 64) : Vector Byte S.Nk :=
  derive base_key (label S "key" KID) S.Nk ⟨by simp [label], S.sizes.2.1⟩

def sframe_salt (base_key : BaseKey S) (KID : BitVec 64) : Vector Byte S.Nn :=
  derive base_key (label S "salt" KID) S.Nn ⟨by simp [label], S.sizes.2.2.1⟩

/-- 4.4.3: the exclusive or of two integers, then encoded. -/
def nonce {Nn : Nat} (salt : Vector Byte Nn) (CTR : BitVec 64) : Vector Byte Nn :=
  bytesBE (.ofNat _ (natOfBytesBE salt ^^^ CTR.toNat))

/-- Figure 5, Figure 6: what both figures have in common, the AEAD function `F` with its key, nonce and AAD. -/
def keyed {α : Type} (F : Vector Byte S.Nk → Vector Byte S.Nn → Bytes → α) (base_key : BaseKey S) (H : Header)
    (metadata : Bytes) : α :=
  F (sframe_key base_key H.KID.value) (nonce (sframe_salt base_key H.KID.value) H.CTR.value) (H.bytes ++ metadata)

/-- 4.4.3. -/
def encrypt (base_key : BaseKey S) (KID CTR : BitVec 64) (metadata plaintext : Bytes) : Option Bytes :=
  let H := Header.of KID CTR
  (keyed S.AEAD.Encrypt base_key H metadata plaintext).map (H.bytes ++ ·.toList)

/-- 4.4.1: what a client stores for a KID. `next` is `2 ^ 64` once every CTR value is used. -/
inductive Entry (S : Suite)
  | sending (base_key : BaseKey S) (next : Fin (2 ^ 64 + 1))
  | receiving (base_key : BaseKey S)

abbrev Client (S : Suite) := BitVec 64 → Option (Entry S)

def Client.set (c : Client S) (KID : BitVec 64) (e : Entry S) : Client S := fun k => if k = KID then e else c k

/-- 4.4.1: "never both", read of the value of a base key. Read of a KID with its base key, it holds of every client. -/
def Client.OneUse (c : Client S) : Prop :=
  ∀ k k' b n b', c k = some (.sending b n) → c k' = some (.receiving b') → b ≠ b'

inductive Refusal
  | noKey
  | exhausted
  | tooLong
  deriving DecidableEq

/-- 4.4.1, 7.4: encryption under the next CTR value of a KID. -/
def Client.send (c : Client S) (KID : BitVec 64) (metadata plaintext : Bytes) : Except Refusal (Bytes × Client S) :=
  match c KID with
  | some (.sending base_key next) =>
    if h : next.val < 2 ^ 64 then
      match encrypt base_key KID (.ofNatLT next h) metadata plaintext with
      | some X => .ok (X, c.set KID (.sending base_key ⟨next + 1, by omega⟩))
      | none => .error .tooLong
    else .error .exhausted
  | _ => .error .noKey

/-- 4.4.4: the ciphertext may be kept until a key arrives, or has to be discarded. -/
inductive Failure
  | noKey (KID : BitVec 64)
  | discard
  deriving DecidableEq

/-- 4.4.4. A receiver that is `strict` discards a header that is not minimal. -/
def Client.decrypt (c : Client S) (strict : Bool) (metadata X : Bytes) : Except Failure Bytes :=
  match split X with
  | none => .error .discard
  | some (H, ciphertext) =>
    if strict ∧ ¬H.Minimal then .error .discard else
    match c H.KID.value with
    | some (.receiving base_key) => (keyed S.AEAD.Decrypt base_key H metadata ciphertext).elim (.error .discard) .ok
    | _ => .error (.noKey H.KID.value)

/-! ## 4.5 Cipher suites -/

/-- 4.5.1: counter block `j`, from 0, if the whole block counts and if its last four bytes do. -/
def counterBlock (nonce : Vector Byte 12) (j : Nat) : Vector Byte 16 :=
  bytesBE (.ofNat 128 (natOfBytesBE nonce * 2 ^ 32 + j))

def counterBlock32 (nonce : Vector Byte 12) (j : Nat) : Vector Byte 16 := nonce ++ bytesBE (n := 4) (.ofNat 32 j)

/-- 4.5.1: the counter mode adds the ciphers of the counter blocks to `X`. -/
def CTR_mode (cipher : Vector Byte 16 → Vector Byte 16) (nonce : Vector Byte 12) (X : Bytes) : Vector Byte X.length :=
  let stream := (Vector.ofFn (n := ceilDiv X.length 16) fun j => cipher (counterBlock nonce j)).flatten
  first _ X ^^^ first _ stream (by simpa using le_ceilDiv_mul X.length 16)

/-- 4.5.1: what the compound AEAD is made from. -/
structure Compound where
  Nka : Nat
  AES : Vector Byte Nka → Vector Byte 16 → Vector Byte 16
  Hash : Hash
  Nt : Nat
  sizes : Nt ≤ Hash.L ∧ Nt < 2 ^ 64 := by decide

namespace Compound
variable (P : Compound)

/-- 4.5.1. -/
def enc_key (key : Vector Byte (P.Nka + P.Hash.L)) : Vector Byte P.Nka := .ofFn fun i => key[i.val]
def auth_key (key : Vector Byte (P.Nka + P.Hash.L)) : Vector Byte P.Hash.L := .ofFn fun i => key[P.Nka + i.val]

/-- 4.5.1: the lengths at which every step is defined. -/
abbrev Takes (aad_len ct_len : Nat) : Prop :=
  aad_len < 2 ^ 64 ∧ ct_len ≤ 16 * 2 ^ 32 ∧ P.Hash.B + (3 * 8 + 12 + aad_len + ct_len) < P.Hash.max

/-- 4.5.1. -/
def tag (auth_key : Vector Byte P.Hash.L) (nonce : Vector Byte 12) (aad ct : Bytes)
    (h : P.Takes aad.length ct.length := by bound) : Vector Byte P.Nt :=
  have := P.sizes
  have := P.Hash.sizes
  let lengths := BitVec.ofNatLT (w := 64) aad.length h.1 ++ BitVec.ofNatLT (w := 64) ct.length (by omega) ++
    BitVec.ofNatLT (w := 64) P.Nt P.sizes.2
  first _ (Rfc2104.HMAC P.Hash auth_key ((bytesBE (n := 24) lengths ++ nonce).toList ++ aad ++ ct))

def AEAD : AEAD (P.Nka + P.Hash.L) 12 P.Nt where
  Encrypt key nonce aad pt :=
    if h : P.Takes aad.length pt.length then
      let ct := CTR_mode (P.AES (P.enc_key key)) nonce pt
      some (ct ++ P.tag (P.auth_key key) nonce aad ct)
    else none
  Decrypt key nonce aad X :=
    if h : P.Nt ≤ X.length ∧ P.Takes aad.length (X.length - P.Nt) then
      let ct := first (X.length - P.Nt) X
      if X = ct ++ P.tag (P.auth_key key) nonce aad ct then some (CTR_mode (P.AES (P.enc_key key)) nonce ct) else none
    else none

end Compound

/-- 4.5: an algorithm of RFC 5116 with nonces of 12 bytes and tags of 16. -/
def AEAD.ofRfc5116 (X : Rfc5116.AEAD) (h : ∀ p, X.C_LEN p = p + 16 := by intro; rfl) : AEAD X.K_LEN 12 16 where
  Encrypt key nonce aad pt := (X.tryEncrypt key nonce pt aad).map (·.cast (h _))
  Decrypt key nonce aad ct := X.tryDecrypt key nonce aad ct

/-- Table 1: the first three rows, which differ in `Nt`. -/
abbrev AES_128_CTR_HMAC_SHA256 (Nt : Nat) (h : Nt ≤ 32 := by decide) : Compound :=
  ⟨16, fun key block => Fips197.AES_128 block key, Fips180.SHA256.bytes, Nt, h, by omega⟩

/-- Table 1, Table 2. -/
abbrev AES_128_CTR_HMAC_SHA256_80 : Suite :=
  { value := 0x0001, Hash := Fips180.SHA256.bytes, AEAD := (AES_128_CTR_HMAC_SHA256 10).AEAD }
abbrev AES_128_CTR_HMAC_SHA256_64 : Suite :=
  { value := 0x0002, Hash := Fips180.SHA256.bytes, AEAD := (AES_128_CTR_HMAC_SHA256 8).AEAD }
abbrev AES_128_CTR_HMAC_SHA256_32 : Suite :=
  { value := 0x0003, Hash := Fips180.SHA256.bytes, AEAD := (AES_128_CTR_HMAC_SHA256 4).AEAD }
abbrev AES_128_GCM_SHA256_128 : Suite :=
  { value := 0x0004, Hash := Fips180.SHA256.bytes, AEAD := .ofRfc5116 Rfc5116.AEAD_AES_128_GCM }
abbrev AES_256_GCM_SHA512_128 : Suite :=
  { value := 0x0005, Hash := Fips180.SHA512.bytes, AEAD := .ofRfc5116 Rfc5116.AEAD_AES_256_GCM }

/-! ## 5 Key management -/

/-- 5.1: one step, and `base_key[i]` from `base_key[0]`. -/
def ratchet (base_key : BaseKey S) : BaseKey S :=
  ⟨derive base_key (ascii "SFrame 1.0 Ratchet") S.Hash.L, by simpa using S.Hash.sizes.2.2⟩

def ratcheted (base_key : BaseKey S) (i : Nat) : BaseKey S := i.repeat ratchet base_key

/-- Figure 7. -/
def senderKID (R : Nat) (key_generation : BitVec (64 - R)) (ratchet_step : Nat) (h : R ≤ 64 := by bound) : BitVec 64 :=
  (key_generation ++ BitVec.ofNat R ratchet_step).cast (by omega)

/-- 5.2. -/
def mlsBaseKey (S : Suite) (C : Rfc9420.Suite) (exporter_secret : C.Secret) : Option (Vector Byte S.Nk) :=
  Rfc9420.MLS_Exporter C exporter_secret (ascii "SFrame 1.0 Base Key") [] S.Nk

/-- 5.2: `S`, the number of bits of the greatest index. -/
def indexBits (group_size : Nat) : Nat := if group_size ≤ 1 then 0 else (group_size - 1).log2 + 1

/-- Figure 8. -/
def mlsKID (S E : Nat) (context : BitVec (64 - S - E)) (sender_index : BitVec S) (epoch : Nat)
    (h : S + E ≤ 64 := by bound) : BitVec 64 :=
  (context ++ sender_index ++ BitVec.ofNat E epoch).cast (by omega)

/-- 5.2: a receiver has one place for each value of the low-order `E` bits, so a new epoch removes the old one. -/
abbrev Epochs (E : Nat) (α : Type) := BitVec E → Option α

def Epochs.introduce {E : Nat} {α : Type} (t : Epochs E α) (epoch : Nat) (x : α) : Epochs E α :=
  fun low => if low = .ofNat E epoch then x else t low

def Epochs.find {E : Nat} {α : Type} (t : Epochs E α) (KID : BitVec 64) : Option α := t (KID.setWidth E)

/-! ## 7, 8 and appendices -/

/-- 7.5. -/
def attacker_success_rate (attempts_per_second : Rat) (Nt : Nat) : Rat := attempts_per_second / 2 ^ (8 * Nt)

/-- 8.1. -/
def registry (value : BitVec 16) : Option Suite :=
  [AES_128_CTR_HMAC_SHA256_80, AES_128_CTR_HMAC_SHA256_64, AES_128_CTR_HMAC_SHA256_32, AES_128_GCM_SHA256_128,
    AES_256_GCM_SHA512_128].find? (·.value = value)

def Reserved (value : BitVec 16) : Prop := value = 0 ∨ 0xF000 ≤ value

/-- A. -/
def Client.create : Client S := fun _ => none
def Client.addSendKey (c : Client S) (KID : BitVec 64) (base_key : BaseKey S) := c.set KID (.sending base_key 0)
def Client.addRecvKey (c : Client S) (KID : BitVec 64) (base_key : BaseKey S) := c.set KID (.receiving base_key)

/-- B. -/
def OverheadKbps (CTR KID TAG : Nat) (CTPerSecond : Rat) : Rat := (1 + CTR + KID + TAG) * 8 * CTPerSecond / 1024

end Standards.Rfc9605Second
