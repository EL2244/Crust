import Standards.Rfc9846Second

/-!
# RFC 9001, Using TLS to Secure QUIC (May 2021), second text

Header protection is the addition of one mask as long as the packet, which is given byte by byte. A packet that is
discarded is `none`. The functions of TLS are those of RFC 9846, which replaces RFC 8446.
-/
namespace Standards.Rfc9001Second
open Rfc9846Second
open Rfc5116 (AEAD_AES_128_GCM)
open Rfc8032 (ascii)

/-! ## 4 Carrying TLS messages -/

/-- Table 1. -/
inductive PacketType | initial | zeroRTT | handshake | retry | versionNegotiation | short
inductive Encryption | initial | zeroRTT | handshake | retry | oneRTT
inductive Space | initial | handshake | application

def PacketType.row : PacketType → Option Encryption × Option Space
  | initial => (some .initial, some .initial)
  | zeroRTT => (some .zeroRTT, some .application)
  | handshake => (some .handshake, some .handshake)
  | retry => (some .retry, none)
  | versionNegotiation => (none, none)
  | short => (some .oneRTT, some .application)

/-- 4.6.1: whether a ticket allows 0-RTT, and `none` for PROTOCOL_VIOLATION. -/
def allowsEarly : (max_early_data_size : Option Nat) → Option Bool
  | none => false
  | some 0xffffffff => true
  | some _ => none

/-- 4.8. -/
def errorCode (description : Byte) : Nat := 0x0100 + description.toNat

/-! ## 5.4.3, 5.4.4 Header protection algorithms -/

/-- 5.4.1: an algorithm with keys of `keyLength` bytes. -/
structure Masking where
  keyLength : Nat
  mask : Vector Byte keyLength → (sample : Vector Byte 16) → Vector Byte 5

/-- 5.4.3. -/
def aes {n : Nat} (AES : Fips197.Block → Vector Byte n → Fips197.Block) : Masking :=
  ⟨n, fun key sample => .ofFn fun i => (AES sample key)[i.val]⟩

/-- 5.4.4: the sample is a little-endian number, whose lowest 32 bits are the counter. -/
def chacha : Masking where
  keyLength := 32
  mask key sample :=
    let s := value sample.reverse
    Rfc8439.ChaCha20 key (.ofNat 32 s) (digits 12 (s / 2 ^ 32)).reverse [0, 0, 0, 0, 0]
      (by have := (BitVec.ofNat 32 s).isLt; simp only [Rfc8439.Fits, List.length]; omega)

/-- 5.3, 6.6: a cipher suite with its header protection and its limits, which are given as twice their logarithms. -/
structure Protection extends Suite where
  masking : Masking
  confidentiality : Option Nat
  integrity : Nat

def protection (code : CipherSuite.Val) : Option Protection := do
  let S ← suite code
  match code with
  | [0x13, 0x01] => some ⟨S, aes Fips197.AES_128, some 46, 104⟩
  | [0x13, 0x02] => some ⟨S, aes Fips197.AES_256, some 46, 104⟩
  | [0x13, 0x03] => some ⟨S, chacha, none, 72⟩
  | [0x13, 0x04] => some ⟨S, aes Fips197.AES_128, some 43, 43⟩
  | _ => none

/-- 5.2, 5.4.1: the protection of Initial packets. -/
abbrev initialProtection : Protection := ⟨⟨AEAD_AES_128_GCM, Fips180.SHA256.bytes⟩, aes Fips197.AES_128, some 46, 104⟩

/-- 6.6: whether `n` packets do not exceed a limit. -/
def Protection.mayEncrypt (Q : Protection) (n : Nat) : Bool := Q.confidentiality.all (n ^ 2 ≤ 2 ^ ·)
def Protection.mayFail (Q : Protection) (n : Nat) : Bool := n ^ 2 ≤ 2 ^ Q.integrity

/-! ## 5.1, 5.2, 6.1 Keys -/

/-- 5.1: every use has the empty context. -/
def KDF (H : Hash) (secret : Bytes) (label : String) (length : Nat) : Option (Vector Byte length) :=
  ExpandLabel H secret (ascii label) [] length

def packetKeys (S : Suite) (secret : Bytes) : Option (Keys S.AEAD) := do
  return ⟨← KDF S.HASH secret "quic key" _, ← KDF S.HASH secret "quic iv" _⟩

def headerKey (Q : Protection) (secret : Bytes) : Option (Vector Byte Q.masking.keyLength) :=
  KDF Q.HASH secret "quic hp" _

/-- 5.2. -/
abbrev ConnectionID := {id : Bytes // id.length ≤ 20}

def initialSalt : Vector Byte 20 := digits 20 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a

def initialPRK (id : ConnectionID) : Option (Vector Byte 32) := Extract Fips180.SHA256.bytes initialSalt id

def initialSecret (id : ConnectionID) (sender : Sender) : Option (Vector Byte 32) := do
  KDF Fips180.SHA256.bytes (← initialPRK id) (match sender with | .client => "client in" | .server => "server in") 32

/-- 6.1: `secret_<n>`. -/
def generation (H : Hash) (secret₀ : Vector Byte H.L) (n : Nat) : Option (Vector Byte H.L) :=
  n.repeat (·.bind fun s => KDF H s "quic ku" H.L) secret₀

/-- 6: the Key Phase bit after `n` updates. -/
def phase (n : Nat) : Bool := n % 2 = 1

/-- 6.1: the keys after `n` updates, with the header protection key of the first secret. -/
def keysAt (Q : Protection) (secret₀ : Vector Byte Q.HASH.L) (n : Nat) :
    Option (Keys Q.AEAD × Vector Byte Q.masking.keyLength) := do
  return (← packetKeys Q.toSuite (← generation Q.HASH secret₀ n), ← headerKey Q secret₀)

/-- 6.1: the condition on a subsequent update. -/
def mayInitiate (lowestSent : Nat) (highestAcknowledged : Option Nat) : Bool := highestAcknowledged.any (· ≥ lowestSent)

/-- 6.4: the pairs of a packet number and the generation of its keys. -/
def Monotone (packets : List (Nat × Nat)) : Prop := ∀ a ∈ packets, ∀ b ∈ packets, a.1 < b.1 → a.2 ≤ b.2

/-- 6.5. -/
inductive Choice | previous | current | next
  deriving DecidableEq

/-- 6.5: "any packet number from the current key phase", read as every one or as some one. -/
inductive Any | every | some

/-- 6.5: the keys that the text names for a packet with the bit `bit` and the number `pn`, at generation `n`. -/
def choices (reading : Any) (n : Nat) (current : List Nat) (bit : Bool) (pn : Nat) : List Choice :=
  let any := match reading with | .every => current.all | .some => current.any
  if bit = phase n then [.current] else
    (if any (pn < ·) then [.previous] else []) ++ (if any (pn > ·) then [.next] else [])

/-! ## 5.3, 5.4 Packets -/

/-- Figure 7: the packet number. -/
abbrev Number := Fin (2 ^ 62)

/-- Figure 7: fields of the first byte. -/
def isLong (first : Byte) : Bool := first.toNat ≥ 128
def numberLength (first : Byte) : Nat := first.toNat % 4 + 1
def keyPhase (first : Byte) : Bool := first.toNat / 4 % 2 = 1

/-- Figure 7: a packet before protection, where `middle` is what lies between the first byte and the number. -/
structure Packet where
  first : Byte
  middle : Bytes
  number : Number
  payload : Bytes
  deriving DecidableEq

/-- Figure 7: the middle of a long header. The variable-length integers are given in their encoding, and only an
Initial packet has a token. -/
def longMiddle (version : Vector Byte 4) (destination source : ConnectionID) (token : Option (Bytes × Bytes))
    (length : Bytes) : Bytes :=
  version.toList ++ (digits 1 destination.val.length).toList ++ destination ++ (digits 1 source.val.length).toList ++
    source ++ (token.elim [] fun (tokenLength, token) => tokenLength ++ token) ++ length

/-- 5.4.2. -/
def Packet.offset (p : Packet) : Nat := 1 + p.middle.length

/-- 5.3: the associated data. -/
def Packet.header (p : Packet) : Bytes := p.first :: p.middle ++ digits (numberLength p.first) p.number

/-- 5.4.2. -/
def sample (X : Bytes) (offset : Nat) : Option (Vector Byte 16) := do
  return (← cut 16 (← cut (offset + 4) X).2).1

/-- 5.4.1: the byte that is added to the first byte, which has `form` as its value before or after. -/
def firstMask (mask : Vector Byte 5) (form : Byte) : Byte := .ofNat 8 (mask[0].toNat % if isLong form then 16 else 32)

/-- 5.4.1: the byte that is added at position `i`, if the unprotected first byte is `first`. -/
def spread (mask : Vector Byte 5) (first : Byte) (offset i : Nat) : Byte :=
  if i = 0 then firstMask mask first
  else if h : offset ≤ i ∧ i < offset + numberLength first then mask[1 + (i - offset)]'(by unfold numberLength at h; omega)
  else 0

def masked (mask : Vector Byte 5) (first : Byte) (offset : Nat) (X : Bytes) : Bytes :=
  X.mapIdx fun i b => b ^^^ spread mask first offset i

variable (Q : Protection) (hp : Vector Byte Q.masking.keyLength)

/-- 5.3, 5.4. -/
def protect (k : Keys Q.AEAD) (p : Packet) : Option Bytes := do
  let X := p.header ++ (← Q.AEAD.tryEncrypt k.key (nonce k.iv p.number) p.payload p.header)
  return masked (Q.masking.mask hp (← sample X p.offset)) p.first p.offset X

/-- 5.4.1: the first byte, the middle, the number as it is encoded, and the ciphertext. -/
def unmask (offset : Nat) (X : Bytes) :
    Option ((first : Byte) × Bytes × Vector Byte (numberLength first) × Bytes) := do
  let mask := Q.masking.mask hp (← sample X offset)
  let form ← X.head?
  let first := form ^^^ firstMask mask form
  let (start, rest) ← cut offset (masked mask first offset X)
  let (number, C) ← cut (numberLength first) rest
  guard (offset ≠ 0)
  return ⟨first, start.toList.tail, number, C⟩

/-- 5.3, 5.5: `recover` gives the number from its last bytes, and `keys` chooses by the first byte and the number. -/
def unprotect (recover : Bytes → Option Number) (keys : Byte → Number → Option (Keys Q.AEAD)) (offset : Nat)
    (X : Bytes) : Option Packet := do
  let ⟨first, middle, encoded, C⟩ ← unmask Q hp offset X
  let number ← recover encoded
  let k ← keys first number
  return ⟨first, middle, number, ← Q.AEAD.tryDecrypt k.key (nonce k.iv number) (first :: middle ++ encoded) C⟩

/-! ## 5.8 Retry packet integrity -/

/-- 5.8. -/
def retryKeys : Keys AEAD_AES_128_GCM := ⟨digits 16 0xbe0c690b9f66575a1d766b54e368c84e, digits 12 0x461599d35d632bf2239825bb⟩

def retrySecret : Vector Byte 32 := digits 32 0xd9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e

/-- Figure 8: `retry` is the packet without its tag. -/
def pseudoPacket (original : ConnectionID) (retry : Bytes) : Bytes :=
  (digits 1 original.val.length).toList ++ original ++ retry

/-- 5.8. -/
def retryTag (original : ConnectionID) (retry : Bytes) : Option (Vector Byte 16) :=
  AEAD_AES_128_GCM.tryEncrypt retryKeys.key retryKeys.iv [] (pseudoPacket original retry)

/-- 5.8: a packet is valid if, read as a ciphertext of nothing, its last 16 bytes are authentic. -/
def retryValid (original : ConnectionID) (X : Bytes) : Bool :=
  (cut (X.length - 16) X).any fun (retry, tag) =>
    AEAD_AES_128_GCM.tryDecrypt retryKeys.key retryKeys.iv (pseudoPacket original retry) tag = some []

/-! ## 6.7, 8.2 Code points -/

/-- 6.7. -/
def KEY_UPDATE_ERROR : Nat := 0x0e

/-- 8.2. -/
def quic_transport_parameters : Nat := 0x39

end Standards.Rfc9001Second
