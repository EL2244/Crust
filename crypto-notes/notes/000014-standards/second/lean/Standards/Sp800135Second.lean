import Standards.X690
import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Fips198
import Standards.Rfc2104

/-!
# SP 800-135 Revision 1, Existing Application-Specific Key Derivation Functions (December 2011), second text

Each function gives a sequence of blocks `K 0, K 1, …`, stated by its formula or recurrence, and a key is a slice of
their concatenation, stated position by position. Hash functions and PRFs are partial functions, so that a
derivation is defined exactly where every value that it needs is. The letters of a string are bits or bytes.
-/
namespace Standards.Sp800135Second

/-! ## 3 Symbols and operations -/

/-- 3.3: why a value is not defined. -/
inductive Refusal
  /-- A hash function, PRF or encoding does not take this input. -/
  | input
  /-- The function gives no output that long. -/
  | output

abbrev Result := Except Refusal

/-- 3.3: a condition under which a value is defined. -/
def require (c : Prop) [Decidable c] (otherwise : Refusal) : Result Unit := if c then .ok () else .error otherwise

/-- 3.3: `HASH` and `HMAC-PRF`, with outputs of `h` letters. -/
abbrev Digest (α : Type) (h : Nat) := List α → Result (Vector α h)
abbrev Prf (α : Type) (h : Nat) := List α → Digest α h

/-- 3.3: `HASH` and `HMAC-HASH` on bytes. -/
def hash (H : Hash) : Digest Byte H.L := fun M => if h : _ then .ok (H M h) else .error .input
def hmac (H : Hash) : Prf Byte H.L := fun K text => if h : _ then .ok (Rfc2104.HMAC H K text h) else .error .input

/-- 3.3: the same on bits. -/
def hashBits {B L : Nat} (H : Fips198.HashFunction B L) : Digest Bool (8 * L) := fun M =>
  if h : _ then .ok (H M h) else .error .input
def hmacBits {B L : Nat} (H : Fips198.HashFunction B L) : Prf Bool (8 * L) := fun K text =>
  if h : _ ∧ _ then .ok (Fips198.HMAC bitsMsb (@H) K text h.1 h.2) else .error .input

/-- 3.3: how bytes are written in the letters `α`, as in `0x02 = 00000010`. -/
class Letters (α : Type) where
  spell : Bytes → List α

export Letters (spell)
instance bytes : Letters Byte := ⟨id⟩
instance bits : Letters Bool := ⟨bitsOfBytesMsb⟩

/-- 3.3: the digits of `x` to the base 256 in `k` places, the highest first. -/
def digits (k x : Nat) : Vector Byte k := .ofFn fun i => .ofNat 8 (x / 256 ^ (k - 1 - i))

/-- 3.3: a number that has to fit its field. -/
def field (k x : Nat) (otherwise : Refusal) : Result (Vector Byte k) := do
  require (x < 256 ^ k) otherwise
  return digits k x

/-- 3.3: a string constant. -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 8 c.toNat

/-- 3.3: keying material `K 0 || K 1 || …`. -/
abbrev Blocks (α : Type) (h : Nat) := Nat → Result (Vector α h)

variable {α : Type} {h n : Nat}

/-- 3.3: the letter at position `j`, counted from 0. -/
def Blocks.letter [NeZero h] (K : Blocks α h) (j : Nat) : Result α :=
  (·[j % h]'(Nat.mod_lt _ (Nat.pos_of_neZero h))) <$> K (j / h)

/-- 3.3: the `n` letters from position `a`. -/
def Blocks.slice [NeZero h] (K : Blocks α h) (a n : Nat) : Result (Vector α n) :=
  Vector.ofFnM fun j : Fin n => K.letter (a + j)

/-- 3.3: the same material as bits. -/
def Blocks.bits (K : Blocks Byte h) : Blocks Bool (8 * h) := fun i =>
  (fun b : Vector Byte h => first (8 * h) (bitsOfBytesMsb b)) <$> K i

instance (H : Hash) : NeZero H.L := ⟨by have := H.sizes; omega⟩

/-! ## 4.1 Internet Key Exchange -/

/-- 4.1: the recurrence of all expansions in IKE. Each block is the value of `f` on the block before, if any, and `S i`. -/
def feedback (f : Digest α h) (S : Nat → Result (List α)) : Blocks α h
  | 0 => do f (← S 0)
  | i + 1 => do f ((← feedback f S i).toList ++ (← S (i + 1)))

namespace IKEv1
variable [Letters α] (prf : Prf α h)

/-- 4.1.1: the values of phase 1. -/
structure Phase1 (α : Type) where
  (Ni_b Nr_b gxy CKY_I CKY_R : List α)

/-- 4.1.1. -/
inductive Authentication (α : Type)
  | signatures
  | publicKeyEncryption {k : Nat} (HASH : Digest α k)
  | preSharedKey (key : List α)

/-- 4.1.1. -/
def SKEYID (x : Phase1 α) : Authentication α → Result (Vector α h)
  | .signatures => prf (x.Ni_b ++ x.Nr_b) x.gxy
  | .publicKeyEncryption HASH => do prf (← HASH (x.Ni_b ++ x.Nr_b)) (x.CKY_I ++ x.CKY_R)
  | .preSharedKey key => prf key (x.Ni_b ++ x.Nr_b)

/-- Figure 2. -/
def expansion (x : Phase1 α) (SKEYID : List α) (i : Fin 3) : Result (Vector α h) :=
  feedback (prf SKEYID) (fun i => pure (x.gxy ++ x.CKY_I ++ x.CKY_R ++ spell (digits 1 i))) i

/-- 4.1.1. -/
abbrev SKEYID_d (x : Phase1 α) (SKEYID : List α) := expansion prf x SKEYID 0
abbrev SKEYID_a (x : Phase1 α) (SKEYID : List α) := expansion prf x SKEYID 1
abbrev SKEYID_e (x : Phase1 α) (SKEYID : List α) := expansion prf x SKEYID 2

/-- 4.1.1 (RFC 2409, 5.5 and Appendix B): the output of `prf(K, S)`, expanded. -/
def expanded (K S : List α) : Blocks α h := feedback (prf K) fun _ => pure S

/-- 4.1.1 (RFC 2409, 5.5). -/
structure QuickMode (α : Type) where
  gqm : Option (List α)
  protocol : Byte
  (SPI Ni_b Nr_b : List α)

def KEYMAT (SKEYID_d : List α) (q : QuickMode α) : Blocks α h :=
  expanded prf SKEYID_d (q.gqm.toList.flatten ++ spell [q.protocol] ++ q.SPI ++ q.Ni_b ++ q.Nr_b)

/-- 4.1.1 (RFC 2409, Appendix B). -/
def Ka (SKEYID_e : List α) : Blocks α h := feedback (prf SKEYID_e) fun
  | 0 => pure (spell [0])
  | _ + 1 => pure []

/-- 4.1.1 (RFC 2409, Appendix B): a key of `n` letters for a cipher. -/
def cipherKey [NeZero h] (SKEYID_e : List α) (n : Nat) : Result (Vector α n) :=
  if enough : n ≤ SKEYID_e.length then pure (first n SKEYID_e) else (Ka prf SKEYID_e).slice 0 n

/-- 4.1.1 (RFC 2409, 5.3): `Ke_i` from `Ni_b` and `CKY-I`, and `Ke_r` from `Nr_b` and `CKY-R`. -/
def Ke [NeZero h] (N_b CKY : List α) (n : Nat) : Result (Vector α n) := do cipherKey prf (← prf N_b CKY) n

end IKEv1

namespace IKEv2
variable [Letters α] (prf : Prf α h)

/-- 4.1.2 (RFC 7296, 2.13): `prf+(K, S)`, whose block `i` is `T(i+1)`. -/
def prfPlus (K S : List α) : Blocks α h :=
  feedback (prf K) fun i => do return S ++ spell (← field 1 (i + 1) .output)

/-- 4.1.2 (RFC 7296, 2.14): a shared secret modulo `p`, in as many octets as `p` has. -/
def sharedSecret (p : Nat) (g : Fin p) : Vector Byte (p.log2 / 8 + 1) := digits _ g

/-- 4.1.2: the values of an exchange. -/
structure Exchange (α : Type) where
  (Ni Nr gir : List α)
  (SPIi SPIr : Vector Byte 8)

/-- 4.1.2. -/
def SKEYSEED (x : Exchange α) : Result (Vector α h) := prf (x.Ni ++ x.Nr) x.gir

/-- 4.1.2 (RFC 7296, 2.18): `prf` is the PRF of the old SA, and `x` the new exchange. -/
def SKEYSEED.rekeyed (SK_d : List α) (x : Exchange α) : Result (Vector α h) := prf SK_d (x.gir ++ x.Ni ++ x.Nr)

/-- 4.1.2 (RFC 7296, 2.14). -/
def material (SKEYSEED : List α) (x : Exchange α) : Blocks α h :=
  prfPlus prf SKEYSEED (x.Ni ++ x.Nr ++ spell (x.SPIi ++ x.SPIr))

/-- 4.1.2 (RFC 7296, 2.14): the keys, for integrity keys of `a` and encryption keys of `e` letters. -/
structure Keys (α : Type) (h a e : Nat) where
  (SK_d SK_pi SK_pr : Vector α h)
  (SK_ai SK_ar : Vector α a)
  (SK_ei SK_er : Vector α e)

def keys [NeZero h] (a e : Nat) (SKEYSEED : List α) (x : Exchange α) : Result (Keys α h a e) := do
  let T := material prf SKEYSEED x
  return {
    SK_d := ← T.slice 0 h
    SK_ai := ← T.slice h a
    SK_ar := ← T.slice (h + a) a
    SK_ei := ← T.slice (h + 2 * a) e
    SK_er := ← T.slice (h + 2 * a + e) e
    SK_pi := ← T.slice (h + 2 * a + 2 * e) h
    SK_pr := ← T.slice (2 * h + 2 * a + 2 * e) h }

/-- 4.1.2 (RFC 7296, 2.17). -/
def KEYMAT (SK_d : List α) (gir_new : Option (List α)) (Ni Nr : List α) : Blocks α h :=
  prfPlus prf SK_d (gir_new.toList.flatten ++ Ni ++ Nr)

/-- 4.1.2 (RFC 7296, 2.17): who sends the data that an SA carries. -/
inductive Sender | initiator | responder

/-- 4.1.2 (RFC 7296, 2.17): the encryption and integrity keys of one SA in a pair of ESP or AH SAs. -/
def childKeys [NeZero h] (e a : Nat) (KEYMAT : Blocks α h) (s : Sender) : Result (Vector α e × Vector α a) := do
  let start := match s with | .initiator => 0 | .responder => e + a
  return (← KEYMAT.slice start e, ← KEYMAT.slice (start + e) a)

end IKEv2

/-! ## 4.2 Transport Layer Security -/

namespace TLS

/-- 4.2.1 (RFC 2246, 5) and 4.2.2 (RFC 5246, 5): `A(i)` is the `i`-th iterate of HMAC on the seed. -/
def A (H : Hash) (secret seed : Bytes) (i : Nat) : Result Bytes :=
  i.repeat (fun a => do return ← hmac H secret (← a)) (pure seed)

def P_hash (H : Hash) (secret seed : Bytes) : Blocks Byte H.L := fun i => do
  hmac H secret ((← A H secret seed (i + 1)) ++ seed)

/-- 4.2: TLS 1.0 and 1.1, with the function that stands for MD5, and TLS 1.2 with the hash function of its PRF. -/
inductive Version
  | tls10 (MD5 : Hash)
  | tls12 (H : Hash)

/-- 4.2.1 (RFC 2246, 5): the halves of a secret of `L` bytes begin at `0` and at `⌊L / 2⌋`. -/
def S1 (secret : Bytes) : Vector Byte ((secret.length + 1) / 2) := .ofFn fun i => secret[i.val]
def S2 (secret : Bytes) : Vector Byte ((secret.length + 1) / 2) := .ofFn fun i => secret[secret.length / 2 + i.val]

/-- 4.2.1 and 4.2.2: `PRF(secret, label, seed)[a..a+n-1]`. -/
def PRF (v : Version) (secret label seed : Bytes) (a n : Nat) : Result (Vector Byte n) :=
  match v with
  | .tls10 MD5 => do
    return (← (P_hash MD5 (S1 secret) (label ++ seed)).slice a n) ^^^
      (← (P_hash Fips180.SHA1.bytes (S2 secret) (label ++ seed)).slice a n)
  | .tls12 H => (P_hash H secret (label ++ seed)).slice a n

/-- 4.2 (RFC 5246, 6.1). -/
structure Randoms where
  (client server : Vector Byte 32)

/-- 4.2 (RFC 5246, 8.1.2): the pre-master secret for the Diffie-Hellman value `Z`. -/
def stripped (Z : Bytes) : Bytes := Z.dropWhile (· = 0)

variable (v : Version)

/-- 4.2.1 (RFC 2246, 8.1) and 4.2.2 (RFC 5246, 8.1). -/
def master_secret (pre_master_secret : Bytes) (hello : Randoms) : Result (Vector Byte 48) :=
  PRF v pre_master_secret (ascii "master secret") (hello.client ++ hello.server) 0 48

/-- 4.2 (RFC 7627, 3, and 7.4.9 of RFCs 2246 and 5246): the hash of handshake messages. -/
def Version.hash : Version → Bytes → Result Bytes
  | .tls10 MD5, M => do return (← Sp800135Second.hash MD5 M).toList ++ (← Sp800135Second.hash Fips180.SHA1.bytes M)
  | .tls12 H, M => do return ← Sp800135Second.hash H M

/-- 4.2 (RFC 7627, 4). -/
def extended_master_secret (pre_master_secret session_hash : Bytes) : Result (Vector Byte 48) :=
  PRF v pre_master_secret (ascii "extended master secret") session_hash 0 48

/-- 4.2.1 (RFC 2246, 6.3) and 4.2.2 (RFC 5246, 6.3): `key_block[a..a+n-1]`. -/
def key_block (master_secret : Vector Byte 48) (r : Randoms) (a n : Nat) : Result (Vector Byte n) :=
  PRF v master_secret (ascii "key expansion") (r.server ++ r.client) a n

/-- 4.2 (RFC 5246, 6.1). -/
inductive ConnectionEnd | client | server

/-- 4.2.1 (RFC 2246, 6.3): of two fields of `n` bytes, the client's comes first. -/
def ConnectionEnd.offset (n : Nat) : ConnectionEnd → Nat
  | client => 0
  | server => n

/-- 4.2.1 (RFC 2246, 6.3) and 4.2.2 (RFC 5246, 6.3): the write MAC key, write key and write IV of one end. -/
def writeKeys (mac key iv : Nat) (master_secret : Vector Byte 48) (r : Randoms) (e : ConnectionEnd) :
    Result (Vector Byte mac × Vector Byte key × Vector Byte iv) := do
  let key_block := key_block v master_secret r
  return (← key_block (e.offset mac) mac, ← key_block (2 * mac + e.offset key) key,
    ← key_block (2 * mac + 2 * key + e.offset iv) iv)

/-- 4.2.1 (RFC 2246, 6.3 and 7.4.9). -/
def ConnectionEnd.name : ConnectionEnd → String
  | client => "client"
  | server => "server"

/-- 4.2.1 (RFC 2246, 6.3): the final write key and the IV of an exportable cipher. -/
def final_write_key (MD5 : Hash) (write_key : Bytes) (r : Randoms) (e : ConnectionEnd) (n : Nat) :
    Result (Vector Byte n) :=
  PRF (.tls10 MD5) write_key (ascii (e.name ++ " write key")) (r.client ++ r.server) 0 n
def export_IV (MD5 : Hash) (r : Randoms) (e : ConnectionEnd) (n : Nat) : Result (Vector Byte n) :=
  PRF (.tls10 MD5) [] (ascii "IV block") (r.client ++ r.server) (e.offset n) n

/-- 4.2 (7.4.9 of RFCs 2246 and 5246). -/
def verify_data (master_secret : Vector Byte 48) (e : ConnectionEnd) (handshake_messages : Bytes) (n : Nat := 12) :
    Result (Vector Byte n) := do
  PRF v master_secret (ascii (e.name ++ " finished")) (← v.hash handshake_messages) 0 n

end TLS

/-! ## 5.1 ANS X9.42 and ANS X9.63 -/

/-- 5.1: block `i` is the hash of the shared secret and a string that holds the counter `i + 1` in four octets. -/
def counted (H : Hash) (Z : Bytes) (info : Vector Byte 4 → Result Bytes) : Blocks Byte H.L := fun i => do
  hash H (Z ++ (← info (← field 4 (i + 1) .output)))

/-- 5.1: the counter is appended to the shared secret. -/
def concatenation (H : Hash) (Z info : Bytes) : Blocks Byte H.L := counted H Z fun counter => pure (counter ++ info)

/-- 5.1 (SEC 1, 3.6.1). An absent `SharedInfo` is the empty string. -/
def X963 (H : Hash) (Z : Bytes) (keydatalen : Nat) (SharedInfo : Bytes := []) : Result (Vector Byte keydatalen) := do
  let hashmaxlen := H.max - 1
  require (Z.length + SharedInfo.length + 4 < hashmaxlen) .input
  require (keydatalen < H.L * (2 ^ 32 - 1)) .output
  (concatenation H Z SharedInfo).slice 0 keydatalen

/-- 5.1: an encoding that may not exist. -/
def encoded : Option Bytes → Result Bytes
  | some X => .ok X
  | none => .error .input

/-- 5.1 (RFC 2631, 2.1.2): `rest` is what follows `keyInfo` in the contents of `OtherInfo`. -/
def X942.der (H : Hash) (ZZ : Bytes) (algorithm : X690.OID) (rest : Bytes) : Blocks Byte H.L :=
  counted H ZZ fun counter => do
    let keyInfo ← encoded (X690.Value.sequence [.oid algorithm, .octetString counter]).encode
    encoded (X690.encoding 0x30 (keyInfo ++ rest))

/-- 5.1 (RFC 2631, 2.1.2 and 2.1.3): a KEK of `n` bytes. -/
def X942.KEK (ZZ : Bytes) (algorithm : X690.OID) (partyAInfo : Option (Vector Byte 64)) (n : Nat) :
    Result (Vector Byte n) := do
  let suppPubInfo ← field 4 (8 * n) .output
  let rest ← encoded (X690.encodeAll
    (partyAInfo.toList.map (fun x => .tagged 0 (.octetString x)) ++ [.tagged 2 (.octetString suppPubInfo)]))
  (der Fips180.SHA1.bytes ZZ algorithm rest).slice 0 n

/-! ## 5.2 Secure Shell -/

namespace SSH

/-- 5.2 (RFC 4251, 5): the number of bytes in the shortest two's complement form of `x`. -/
def size : Int → Nat
  | 0 => 0
  | .ofNat m | .negSucc m => (m.log2 + 1) / 8 + 1

def mpint (x : Int) : Result Bytes := do
  return (← field 4 (size x) .input).toList ++ digits (size x) (x % 256 ^ size x).toNat

/-- 5.2 (RFC 4253, 7.2): the output of a key exchange, with `K` as it is hashed. -/
structure Exchange where
  (K H session_id : Bytes)

variable (HASH : Digest Byte h) (x : Exchange)

/-- 5.2 (RFC 4253, 7.2): a key is extended by the hash of `K`, `H` and the entire key so far. -/
def extend (key : Vector Byte n) : Result (Vector Byte (n + h)) := (key ++ ·) <$> HASH (x.K ++ x.H ++ key)

/-- 5.2 (RFC 4253, 7.2): the key after `i` extensions. -/
def soFar (X : Byte) : (i : Nat) → Result (Vector Byte (h * i + h))
  | 0 => (·.cast (by omega)) <$> HASH (x.K ++ x.H ++ [X] ++ x.session_id)
  | i + 1 => soFar X i >>= extend HASH x

/-- Figure 4: block `i` is `K(i+1)`, what the last step has added. -/
def blocks (X : Byte) : Blocks Byte h := fun i =>
  (fun key => .ofFn fun k => key[h * i + k.val]) <$> soFar HASH x X i

/-- 5.2: the `L` leftmost bits. -/
def KEY [NeZero h] (X : Byte) (L : Nat) : Result (Vector Bool L) := (blocks HASH x X).bits.slice 0 L

/-- 5.2 (RFC 4253, 7.2). -/
inductive Use | IV | encryption | integrity
inductive Direction | clientToServer | serverToClient

/-- 5.2 (RFC 4253, 7.2): the letters A to F. -/
def letter (u : Use) (d : Direction) : Byte :=
  65 + 2 * (match u with | .IV => 0 | .encryption => 1 | .integrity => 2) +
    match d with | .clientToServer => 0 | .serverToClient => 1

/-- 5.2 (RFC 4253, 7.2): `n` bytes for the shared secret `K`. -/
def key [NeZero h] (K : Int) (H session_id : Bytes) (u : Use) (d : Direction) (n : Nat) : Result (Vector Byte n) := do
  (blocks HASH ⟨← mpint K, H, session_id⟩ (letter u d)).slice 0 n

end SSH

/-! ## 5.3 Secure Real-time Transport Protocol -/

namespace SRTP

/-- 5.3. -/
inductive MasterKey
  | aes128 (k : Vector Byte 16)
  | aes192 (k : Vector Byte 24)
  | aes256 (k : Vector Byte 32)

/-- 3.3: `AES(k, input)`, on the number `input` modulo `2^128`. -/
def AES (k : MasterKey) (input : Nat) : Vector Byte 16 :=
  match k with
  | .aes128 k => Fips197.AES_128 (digits 16 input) k
  | .aes192 k => Fips197.AES_192 (digits 16 input) k
  | .aes256 k => Fips197.AES_256 (digits 16 input) k

/-- 5.3: `kdr` is `0` or `2^e`. -/
inductive Rate
  | zero
  | power (e : Fin 25)

/-- 5.3 (RFC 3711, 4.3.1). -/
def DIV (a : Nat) : Rate → Nat
  | .zero => 0
  | .power e => a >>> e.val

/-- 5.3: `input` as a number, for an index of `w` bits. -/
def input {w : Nat} (master_salt : Fin (2 ^ 112)) (kdr : Rate) (label : Byte) (index : Fin (2 ^ w)) : Nat :=
  ((label.toNat * 2 ^ w + DIV index kdr) ^^^ master_salt) * 2 ^ 16

/-- 5.3: block `i` is `Derived_keying(i+1)`. -/
def keystream (k_master : MasterKey) (input : Nat) : Blocks Byte 16 := fun i => pure (AES k_master (input + i))

/-- 5.3 (RFC 3711, 4.3.3): the `L` leftmost bits. -/
def K (k_master : MasterKey) (input L : Nat) : Result (Vector Bool L) := do
  require (L ≤ 2 ^ 23) .output
  (keystream k_master input).bits.slice 0 L

/-- 5.3 (RFC 3711, 4.3.1): what the cryptographic context holds for key derivation. -/
structure Context where
  k_master : MasterKey
  master_salt : Fin (2 ^ 112)
  kdr : Rate

/-- 5.3 (RFC 3711, 4.3.1 and 4.3.2): the packet for which keys are derived. The SRTCP index takes 32 bits in
`key_id` as printed, and 48 bits as in erratum 3712. -/
inductive Packet
  | srtp (index : Fin (2 ^ 48))
  | srtcp32 (index : Fin (2 ^ 31))
  | srtcp48 (index : Fin (2 ^ 31))

inductive Use | encryption | authentication | salting

/-- 5.3 (RFC 3711, 4.3.1 and 4.3.2). -/
def label (p : Packet) (u : Use) : Byte :=
  (match p with | .srtp _ => 0 | _ => 3) + match u with | .encryption => 0 | .authentication => 1 | .salting => 2

def sessionKey (c : Context) (p : Packet) (u : Use) (L : Nat) : Result (Vector Bool L) :=
  let input {w : Nat} := input (w := w) c.master_salt c.kdr (label p u)
  K c.k_master (L := L) <| match p with
    | .srtp i => input i
    | .srtcp32 i => input (w := 32) (i.castLE (by omega))
    | .srtcp48 i => input (w := 48) (i.castLE (by omega))

end SRTP

/-! ## 5.4 Simple Network Management Protocol -/

namespace SNMP
variable (HASH : Digest Byte h)

/-- 5.4: the password, which is not empty, repeats without end. -/
def Expanded_password (password : Vector Byte (n + 1)) : Vector Byte 1048576 :=
  .ofFn fun i => password[i.val % (n + 1)]'(Nat.mod_lt _ n.succ_pos)

/-- 5.4: `Ku` of RFC 3414, 2.6. -/
def Derived_password (password : Vector Byte (n + 1)) : Result (Vector Byte h) := HASH (Expanded_password password)

/-- 5.4 (RFC 3414, 2.6): `Kul`. -/
def localized (Ku snmpEngineID : Bytes) : Result (Vector Byte h) := HASH (Ku ++ snmpEngineID ++ Ku)

/-- 5.4. -/
def Shared_key (password : Vector Byte (n + 1)) (snmpEngineID : Bytes) : Result (Vector Byte h) := do
  localized HASH (← Derived_password HASH password) snmpEngineID

end SNMP

/-! ## 5.5 Trusted Platform Module -/

/-- 5.5. -/
def TPM.SKEY (Auth Nonce_even Nonce_odd : Bytes) : Result (Vector Byte 20) :=
  hmac Fips180.SHA1.bytes Auth (Nonce_even ++ Nonce_odd)

end Standards.Sp800135Second
