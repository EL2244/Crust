import Run.Rfc2104
import Standards.Sp800135Second.Fast

/-! Each name begins with `second.` and most end with the name of a hash function. In IKE a string is given as bytes and
its length in letters, which are bits unless the name has `bytes`. For TLS 1.0 the last arguments are pairs that stand
for MD5: the SHA-256 digest of a message, and its MD5 digest. -/
namespace Run.Sp800135Second
open Standards Standards.Fips180 Standards.Sp800135Second

def result : Result (List Value) → Option (List Value)
  | .ok x => some x
  | .error _ => some [.fail]

/-- A function small enough for the limits on lengths to be reached: the message as a number, reduced. -/
def small : Hash := ⟨4, 2, 40, fun M _ => digits 2 (natOfBytesBE (1 :: M) % 65521), by decide⟩

def md5 : List Value → Option Hash
  | [] => some ⟨64, 16, 2 ^ 61, fun _ _ => .replicate 16 0, by decide⟩
  | .bytes q :: .bytes a :: rest => do
    let a ← vector? 16 a
    let H ← md5 rest
    let other (M : Bytes) := match Sp800135Second.hash H M with
      | .ok d => (vector? 16 d.toList).getD a
      | .error _ => a
    some ⟨64, 16, 2 ^ 61, fun M h => if SHA256.bytes M h = q then a else other M, by decide⟩
  | _ => none

def named (name : String) (ops : List Op) : List Op := ops.map fun (s, f) => (s!"second.{s}-{name}", f)

def family (name : String) (f : Hash → List Value → Option (List Value)) : List Op :=
  (("small", small) :: Rfc2104.hashes).map fun (s, H) => (s!"second.{name}-{s}", f H)

section IKE
variable {α : Type} [Letters α] {h : Nat} [NeZero h] (write : List α → Value) (HASH : Digest α h) (prf : Prf α h)

def strings : List Value → Option (List (List α))
  | [] => some []
  | .bytes x :: .int (.ofNat n) :: rest => do
    if n ≤ (spell (α := α) x).length then some ((spell x).take n :: (← strings rest)) else none
  | _ => none

def ike (name : String) : List Op := named name [
  ("IKEv1", fun
    | .int method :: args => do
      let Ni :: Nr :: gxy :: I :: R :: rest ← strings args | none
      let x : IKEv1.Phase1 α := ⟨Ni, Nr, gxy, I, R⟩
      let a ← match method, rest with
        | 0, [] => some .signatures
        | 1, [] => some (.publicKeyEncryption HASH)
        | 2, [key] => some (.preSharedKey key)
        | _, _ => none
      result do
        let k ← IKEv1.SKEYID prf x a
        return [write k, write (← IKEv1.SKEYID_d prf x k), write (← IKEv1.SKEYID_a prf x k),
          write (← IKEv1.SKEYID_e prf x k)]
    | _ => none),
  ("IKEv1-KEYMAT", fun
    | .int (.ofNat n) :: .bytes [protocol] :: args => do
      let d :: SPI :: Ni :: Nr :: rest ← strings args | none
      result do return [write (← (IKEv1.KEYMAT prf d ⟨rest.head?, protocol, SPI, Ni, Nr⟩).slice 0 n)]
    | _ => none),
  ("IKEv1-cipher", fun
    | .int (.ofNat n) :: args => do
      match ← strings args with
      | [e] => result do return [write (← IKEv1.cipherKey prf e n), write (← (IKEv1.Ka prf e).slice 0 n)]
      | [N, CKY] => result do return [write (← IKEv1.Ke prf N CKY n)]
      | _ => none
    | _ => none),
  ("prf+", fun
    | .int (.ofNat a) :: .int (.ofNat n) :: args => do
      let [K, S] ← strings args | none
      result do return [write (← (IKEv2.prfPlus prf K S).slice a n)]
    | _ => none),
  -- The form of the validation system, where SK_d is the first block.
  ("IKEv2", fun
    | .int (.ofNat n) :: .int (.ofNat m) :: .bytes i :: .bytes r :: args => do
      let [Ni, Nr, g, g'] ← strings args | none
      let x : IKEv2.Exchange α := ⟨Ni, Nr, g, ← vector? 8 i, ← vector? 8 r⟩
      result do
        let seed ← IKEv2.SKEYSEED prf x
        let d := (← IKEv2.keys prf 0 0 seed x).SK_d
        return [write seed, write (← (IKEv2.material prf seed x).slice 0 n),
          write (← (IKEv2.KEYMAT prf d none Ni Nr).slice 0 m),
          write (← (IKEv2.KEYMAT prf d (some g') Ni Nr).slice 0 m),
          write (← IKEv2.SKEYSEED.rekeyed prf d {x with gir := g'})]
    | _ => none),
  ("IKEv2-keys", fun
    | .int (.ofNat a) :: .int (.ofNat e) :: .bytes i :: .bytes r :: args => do
      let [seed, Ni, Nr] ← strings args | none
      let x : IKEv2.Exchange α := ⟨Ni, Nr, [], ← vector? 8 i, ← vector? 8 r⟩
      result do
        let k ← IKEv2.keys prf a e seed x
        let T := IKEv2.KEYMAT prf k.SK_d none Ni Nr
        let (ei, ai) ← IKEv2.childKeys e a T .initiator
        let (er, ar) ← IKEv2.childKeys e a T .responder
        return [k.SK_d.toList, k.SK_ai, k.SK_ar, k.SK_ei, k.SK_er, k.SK_pi, k.SK_pr, ei, ai, er, ar].map write
    | _ => none)]

end IKE

/-- The validation system fills a key with zero bits to whole bytes, which matters if the key is hashed. -/
def ikeBits {B L : Nat} [NeZero L] (name : String) (H : Standards.Fips198.HashFunction B L) : List Op :=
  ike Fips180.output (hashBits @H) (fun K => hmacBits (@H) (K ++ zeros (-K.length mod 8))) name

open TLS in
def tls (name : String) (version : List Value → Option Version) : List Op :=
  let randoms (c s : Bytes) : Option Randoms := do some ⟨← vector? 32 c, ← vector? 32 s⟩
  let ends {β : Type} (f : ConnectionEnd → Result β) : Result (β × β) := do return (← f .client, ← f .server)
  named name [
  ("PRF", fun
    | .bytes secret :: .bytes label :: .bytes seed :: .int (.ofNat a) :: .int (.ofNat n) :: rest => do
      let v ← version rest
      result do return [.bytes (← PRF v secret label seed a n)]
    | _ => none),
  ("TLS", fun
    | .bytes pms :: .bytes c :: .bytes s :: .bytes c' :: .bytes s' :: .int (.ofNat n) :: rest => do
      let (v, hello, r) := (← version rest, ← randoms c s, ← randoms c' s')
      result do
        let ms ← master_secret v pms hello
        return [.bytes ms, .bytes (← key_block v ms r 0 n)]
    | _ => none),
  ("TLS-extended", fun
    | .bytes pms :: .bytes session_hash :: .bytes c :: .bytes s :: .int (.ofNat n) :: rest => do
      let (v, r) := (← version rest, ← randoms c s)
      result do
        let ms ← extended_master_secret v pms session_hash
        return [.bytes ms, .bytes (← key_block v ms r 0 n)]
    | _ => none),
  ("TLS-keys", fun
    | .bytes ms :: .bytes c :: .bytes s :: .int (.ofNat mac) :: .int (.ofNat key) :: .int (.ofNat iv) :: rest => do
      let (v, r, ms) := (← version rest, ← randoms c s, ← vector? 48 ms)
      result do
        let (x, y) ← ends (writeKeys v mac key iv ms r)
        return [x.1.toList, y.1, x.2.1, y.2.1, x.2.2, y.2.2].map .bytes
    | _ => none),
  ("TLS-finished", fun
    | .bytes ms :: .bytes messages :: rest => do
      let (v, ms) := (← version rest, ← vector? 48 ms)
      result do
        let (x, y) ← ends (verify_data v ms · messages)
        return [.bytes (← v.hash messages), .bytes x, .bytes y]
    | _ => none),
  ("TLS-export", fun
    | .bytes key :: .bytes c :: .bytes s :: .int (.ofNat n) :: rest => do
      let (.tls10 MD5, r) := (← version rest, ← randoms c s) | none
      result do
        let (x, y) ← ends (final_write_key MD5 key r · n)
        let (u, w) ← ends (export_IV MD5 r · n)
        return [x.toList, y, u, w].map .bytes
    | _ => none)]

def below? (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none

def masterKey (k : Bytes) : Option SRTP.MasterKey :=
  .aes128 <$> vector? 16 k <|> .aes192 <$> vector? 24 k <|> .aes256 <$> vector? 32 k

def rate (kdr : Nat) : Option SRTP.Rate :=
  if kdr = 0 then some .zero else .power <$> (List.finRange 25).find? (2 ^ ·.val = kdr)

def oid (x : Bytes) : Option X690.OID := do
  let .oid id ← X690.Value.decode x | none
  some id

def snmp (H : Hash) : List Value → Option (List Value)
  | [.bytes (p :: rest), .bytes id] => do
    let password ← vector? (rest.length + 1) (p :: rest)
    result do return [.bytes (← SNMP.Shared_key (Sp800135Second.hash H) password id)]
  | [.bytes (p :: rest)] => do
    let password ← vector? (rest.length + 1) (p :: rest)
    result do return [.bytes (← SNMP.Derived_password (Sp800135Second.hash H) password)]
  | _ => none

def ops : List Op :=
  ikeBits (B := 64) (L := 20) "SHA-1" @SHA1 ++ ikeBits (B := 64) (L := 28) "SHA-224" @SHA224 ++
  ikeBits (B := 64) (L := 32) "SHA-256" @SHA256 ++ ikeBits (B := 128) (L := 48) "SHA-384" @SHA384 ++
  ikeBits (B := 128) (L := 64) "SHA-512" @SHA512 ++
  (("small", small) :: Rfc2104.hashes).flatMap (fun (s, H) =>
    ike .bytes (Sp800135Second.hash H) (hmac H) ("bytes-" ++ s) ++
    tls s fun | [] => some (.tls12 H) | _ => none) ++
  tls "1.0" (fun pairs => .tls10 <$> md5 pairs) ++
  family "X963" (fun H => fun
    | [.bytes Z, .int (.ofNat n), .bytes info] => result do return [.bytes (← X963 H Z n info)]
    | [.bytes Z, .int (.ofNat n)] => result do return [.bytes (← X963 H Z n)]
    | _ => none) ++
  family "X942" (fun H => fun
    | [.bytes Z, .int (.ofNat a), .int (.ofNat n), .bytes info] =>
      result do return [.bytes ((← (concatenation H Z info).letter a) :: (← (concatenation H Z info).slice 0 n).toList)]
    | [.bytes Z, .int (.ofNat n), .bytes info] => result do return [.bytes (← (concatenation H Z info).slice 0 n)]
    | [.bytes Z, .int (.ofNat n), .bytes id, .bytes rest] => do
      let id ← oid id
      result do return [.bytes (← (X942.der H Z id rest).slice 0 n)]
    | _ => none) ++
  family "SSH" (fun H => fun
    | [.bytes K, .bytes h, .bytes id, .bytes [X], .int (.ofNat L)] =>
      result do return [Fips180.output (← SSH.KEY (Sp800135Second.hash H) ⟨K, h, id⟩ X L)]
    | [.int K, .bytes h, .bytes id, .int (.ofNat iv), .int (.ofNat e), .int (.ofNat a)] => result do
      let both (u : SSH.Use) (n : Nat) : Result (List Value) :=
        [.clientToServer, .serverToClient].mapM fun d => do
          return .bytes (← SSH.key (Sp800135Second.hash H) K h id u d n)
      return (← both .IV iv) ++ (← both .encryption e) ++ (← both .integrity a)
    | _ => none) ++
  family "SNMP" snmp ++ [
  ("second.SNMP-MD5", fun
    | p :: id :: pairs => do snmp (← md5 pairs) [p, id]
    | _ => none),
  ("second.KEK", fun
    | [.bytes Z, .int (.ofNat n), .bytes id] => do
      let id ← oid id
      result do return [.bytes (← X942.KEK Z id none n)]
    | [.bytes Z, .int (.ofNat n), .bytes id, .bytes info] => do
      let (id, info) := (← oid id, ← vector? 64 info)
      result do return [.bytes (← X942.KEK Z id info n)]
    | _ => none),
  ("second.mpint", fun | [.int x] => result do return [.bytes (← SSH.mpint x)] | _ => none),
  ("second.ascii", fun | [] => some [.bytes (ascii "slithy toves")] | _ => none),
  ("second.halves", fun | [.bytes x] => some [.bytes (TLS.S1 x), .bytes (TLS.S2 x)] | _ => none),
  ("second.stripped", fun | [.bytes x] => some [.bytes (TLS.stripped x)] | _ => none),
  ("second.shared-secret", fun
    | [.int (.ofNat p), .int (.ofNat g)] => do some [.bytes (IKEv2.sharedSecret p (← below? p g))]
    | _ => none),
  -- The first argument is 0 for SRTP, and the width of the index for SRTCP.
  ("second.SRTP", fun
    | [.int w, .bytes k, .bytes salt, .int (.ofNat kdr), .int (.ofNat i), .int (.ofNat e), .int (.ofNat a),
        .int (.ofNat s)] => do
      let c : SRTP.Context := ⟨← masterKey k, ← below? _ (natOfBytesBE salt), ← rate kdr⟩
      let p ← match w with
        | 0 => .srtp <$> below? _ i
        | 32 => .srtcp32 <$> below? _ i
        | 48 => .srtcp48 <$> below? _ i
        | _ => none
      result <| [(.encryption, e), (.authentication, a), (.salting, s)].mapM fun (u, L) => do
        return Fips180.output (← SRTP.sessionKey c p u L)
    | _ => none),
  ("second.SRTP-input", fun
    | [.int (.ofNat w), .bytes salt, .int (.ofNat kdr), .bytes [label], .int (.ofNat i)] => do
      some [.int (SRTP.input (w := w) (← below? _ (natOfBytesBE salt)) (← rate kdr) label (← below? _ i))]
    | _ => none),
  ("second.keystream", fun
    | [.bytes k, .int (.ofNat input), .int (.ofNat i)] => do
      let k ← masterKey k
      result do return [.bytes (← SRTP.keystream k input i)]
    | _ => none),
  ("second.TPM", fun
    | [.bytes auth, .bytes even, .bytes odd] => result do return [.bytes (← TPM.SKEY auth even odd)]
    | _ => none)]

end Run.Sp800135Second
