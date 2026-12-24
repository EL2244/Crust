import Run.Rfc5116
import Run.Rfc8017
import Standards.Rfc9846

/-! Cipher suites, groups and signature schemes are given by their code points, and a message that is omitted by
`fail`. A handshake is thirteen values in the order of `sequence`. -/
namespace Run.Rfc9846
open Standards Standards.Rfc9846

def out (x : Option Bytes) : Value := x.elim .fail .bytes
def nat (n : Nat) : Value := .int n
def bit (b : Bool) : Value := .bits [b]
def optional : Value → Option (Option Bytes)
  | .bytes x => some (some x)
  | .fail => some none
  | _ => none
def strings (args : List Value) : Option (List Bytes) := args.mapM fun | .bytes x => some x | _ => none
def within (floor ceiling : Nat) (x : Bytes) : Option (Opaque floor ceiling) := if h : _ then some ⟨x, h⟩ else none
def ends {α : Type} (x : IfEnds (Option α)) (f : α → List Value) : Option (List Value) := x.map (·.elim [.fail] f)
/-- `f h` if the precondition holds, and a refusal otherwise. -/
def given {p : Prop} [Decidable p] (f : p → List Value) : Option (List Value) := some (if h : p then f h else [.fail])

def suite (value : Nat) : Option CipherSuite := cipherSuites.find? (natOfBytesBE ·.VALUE = value)
def sender (n : Nat) : Option Sender := [.client, .server][n]?

def handshake (args : List Value) : Option MainHandshake := do
  let M ← vector? 13 (← args.mapM optional)
  return fun place => (M[sequence.idxOf place]?).join

/-- An operation for each hash function that meets `SuiteHash`. -/
def family (name : String) (f : (H : Hash) → SuiteHash H → List Value → Option (List Value)) : List Op :=
  Rfc2104.family name fun H args => if h : _ then f H ⟨h⟩ args else some [.fail]

/-- The secrets of Figure 5 in order, with both binder keys, then the two Finished messages. -/
def schedule (H : Hash) [SuiteHash H] (mask : Bits) (PSK shared : Option Bytes) (M : MainHandshake) : Option (List Value) := do
  let early : Secret H ← match PSK with
    | some x => if h : _ then some (Early_Secret H x h) else none
    | none => if h : _ then some (Early_Secret H (h := h)) else none
  let hs : Secret H ← match shared with
    | some x => if h : _ then some (Handshake_Secret H early x h) else none
    | none => if h : _ then some (Handshake_Secret H early (h := h)) else none
  if h : Fits H (M.upTo .ClientHello1) ∧ Fits H (M.upTo .ServerHello) ∧ Fits H (M.upTo .server_Finished) ∧
      Fits H (M.upTo .client_Finished) then
    let main := fun _ : Unit => Main_Secret H hs
    let T : TrafficSecrets H := ⟨zero H, fun
      | .client => client_handshake_traffic_secret H M hs h.2.1
      | .server => server_handshake_traffic_secret H M hs h.2.1, fun _ => zero H⟩
    let finished (mode : Mode) (c v : Place) : Option Bytes :=
      if h : _ then some (Finished H (verify_data H (Base_Key H T mode) (Handshake_Context M mode) (M c) (M v) h)).encode
      else none
    let all : List (Unit → Option Bytes) := [
      fun _ => early, fun _ => binder_key H early .external, fun _ => binder_key H early .resumption,
      fun _ => client_early_traffic_secret H M early h.1, fun _ => early_exporter_secret H M early h.1,
      fun _ => hs, fun _ => T.handshake_traffic_secret .client, fun _ => T.handshake_traffic_secret .server,
      fun _ => main (), fun _ => client_application_traffic_secret_0 H M (main ()) h.2.2.1,
      fun _ => server_application_traffic_secret_0 H M (main ()) h.2.2.1,
      fun _ => exporter_secret H M (main ()) h.2.2.1, fun _ => resumption_secret H M (main ()) h.2.2.2,
      fun _ => finished .Server .server_Certificate .server_CertificateVerify,
      fun _ => finished .Client .client_Certificate .client_CertificateVerify]
    return ((all.zip mask).filter (·.2)).map fun (f, _) => out (f ())
  else none

def secrets (H : Hash) : List Value → Option (TrafficSecrets H)
  | [.bytes e, .bytes ch, .bytes sh, .bytes ca, .bytes sa] => do
    let (ch, sh, ca, sa) := (← vector? H.L ch, ← vector? H.L sh, ← vector? H.L ca, ← vector? H.L sa)
    return ⟨← vector? _ e, fun | .client => ch | .server => sh, fun | .client => ca | .server => sa⟩
  | _ => none

/-- A group, and its key from bytes. -/
abbrev Keyed := Σ G : Group, Bytes → Option G.Key

def interval (n : Nat) (x : Bytes) : Option (Sec1.Interval n) := if h : _ then some ⟨natOfBytesBE x, h⟩ else none
def pair {K : Fq} (D : Domain K) (x : Bytes) : Option (Sp80056a.ECC.KeyPair D) := do
  let d ← interval D.n x
  return ⟨d, ← D.mul d D.G⟩

def groups : List Keyed := open Sp800186 in [
  ⟨secp256r1, pair P256⟩, ⟨secp384r1, pair P384⟩, ⟨secp521r1, pair P521⟩, ⟨x25519, vector? 32⟩, ⟨x448, vector? 56⟩,
  ⟨ffdhe2048, interval _⟩, ⟨ffdhe3072, interval _⟩, ⟨ffdhe4096, interval _⟩, ⟨ffdhe6144, interval _⟩,
  ⟨ffdhe8192, interval _⟩]
def group (value : Nat) : Option Keyed := groups.find? (·.1.value.toNat = value)

/-- A scheme, with its keys and its randomness from values. -/
structure Scheme where
  A : SignatureScheme
  privateKey : List Value → Option A.PrivateKey
  publicKey : List Value → Option A.PublicKey
  random : Value → Option A.Randomness

def one (n : Nat) : List Value → Option (Vector Byte n)
  | [.bytes x] => vector? n x
  | _ => none
def scalar (n : Nat) : List Value → Option (Fips186.Interval n)
  | [.int (.ofNat d)] => if h : _ then some ⟨d, h⟩ else none
  | _ => none
def point (K : Fq) : List Value → Option (Point K)
  | [.int (.ofNat x), .int (.ofNat y)] => do return some (← K.ofNat? x, ← K.ofNat? y)
  | _ => none
def draws (n : Nat) (k : Value) : Option (Nat → Fips186.Interval n) := (scalar n [k]).map fun k _ => k

def schemes : List Scheme := open Rfc8017 in [
  ⟨rsa_pkcs1_sha256, privateKey, publicKey, fun _ => some ()⟩, ⟨rsa_pkcs1_sha384, privateKey, publicKey, fun _ => some ()⟩,
  ⟨rsa_pkcs1_sha512, privateKey, publicKey, fun _ => some ()⟩, ⟨rsa_pkcs1_sha1, privateKey, publicKey, fun _ => some ()⟩,
  ⟨ecdsa_secp256r1_sha256, scalar _, point _, draws _⟩, ⟨ecdsa_secp384r1_sha384, scalar _, point _, draws _⟩,
  ⟨ecdsa_secp521r1_sha512, scalar _, point _, draws _⟩, ⟨ecdsa_sha1 Sp800186.P256, scalar _, point _, draws _⟩,
  ⟨rsa_pss_rsae_sha256, privateKey, publicKey, rbg _⟩, ⟨rsa_pss_rsae_sha384, privateKey, publicKey, rbg _⟩,
  ⟨rsa_pss_rsae_sha512, privateKey, publicKey, rbg _⟩, ⟨rsa_pss_pss_sha256, privateKey, publicKey, rbg _⟩,
  ⟨rsa_pss_pss_sha384, privateKey, publicKey, rbg _⟩, ⟨rsa_pss_pss_sha512, privateKey, publicKey, rbg _⟩,
  ⟨ed25519 .multiplied, one _, one _, fun _ => some ()⟩, ⟨ed448 .multiplied, one _, one _, fun _ => some ()⟩]
def scheme (value : Nat) : Option Scheme := schemes.find? (·.A.value.toNat = value)

def extensions (l : List Extension) : List Value := l.flatMap fun e => [nat e.extension_type.toNat, .bytes e.extension_data]
def entry (e : KeyShareEntry) : List Value := [nat e.group.toNat, .bytes e.key_exchange]
def share (l : List Extension) : Option Bytes := (l.find? (·.extension_type = .key_share)).map (·.extension_data)
def serverShare (M : Bytes) : Option KeyShareEntry := do
  decode KeyShareEntry.read (← share (← Handshake.select .server_hello ServerHello.read M).extensions)
def clientShares (M : Bytes) : Option (List KeyShareEntry) := do
  decode KeyShareClientHello.read (← share (← Handshake.select .client_hello ClientHello.read M).extensions)
def plaintext (P : TLSPlaintext) : List Value := [nat P.type.toNat, nat P.legacy_record_version.toNat, .bytes P.fragment]

/-- An algorithm with a longer nonce and the largest expansion, which appends the nonce and the additional data. -/
def long : Rfc5116.AEAD where
  K_LEN := 1
  P_MAX := 2 ^ 14 + 1
  A_MAX := 5
  N_MIN := 250
  N_MAX := 250
  C_MAX := 2 ^ 14 + 256
  C_LEN p := p + 255
  encrypt _ N P A _ := first _ (P ++ N ++ A ++ List.replicate 5 0)
  decrypt _ N A C _ := if C.drop (C.length - 255) = N ++ A then some (C.take (C.length - 255)) else none
/-- The same with a nonce of at least four bytes, and no expansion. -/
def short : Rfc5116.AEAD :=
  { long with N_MIN := 4, N_MAX := 8, C_MAX := 2 ^ 15, P_MAX := 2 ^ 15, C_LEN p := p,
              encrypt _ _ P _ _ := first _ P, decrypt _ _ _ C _ := some C, sizes := by decide,
              le_C_LEN := by omega, le_C_MAX := by omega, eq_C_MAX := ⟨_, Nat.le_refl _, rfl⟩ }
instance : SuiteAEAD long := ⟨by decide, by simp [long], by decide⟩
instance : SuiteAEAD short := ⟨by decide, by simp [short], by decide⟩
def recordSuite : Nat → Option CipherSuite
  | 0 => some ⟨long, Fips180.SHA256.bytes, #v[0, 0]⟩
  | 1 => some ⟨short, Fips180.SHA256.bytes, #v[0, 1]⟩
  | value => suite value

/-! Ranges that no vector can reach. -/
example (m : Handshake) : Opaque 0 16777215 := m.body
example (l : HkdfLabel) : Opaque 7 255 := l.label
example (m : NewSessionTicket) := RecommendedTicketUse [[m.ticket]]
example (A : SignatureScheme) (k r K) (M : Bytes) (h : M.length < 2305843009213693952) := (A.sign k r M h, A.verify K M M h)
example := rsa_pss 0 ⟨1, 1, 11, fun _ _ => #v[0], by decide⟩
example : SuiteAEAD { short with
    N_MIN := 255, N_MAX := 255, encrypt _ _ P _ _ := first _ P (by simp [short]), decrypt _ _ _ C _ := some C,
    sizes := by decide } := ⟨by decide, by simp [short], by decide⟩

/-- Whether a structure is read in which one vector has `n` bytes. -/
def largest (i n : Nat) : Option Bool :=
  let vec (x : Bytes) : Bytes := (bytesBE (n := 2) (.ofNat _ x.length)).toList ++ x
  let zeros (n : Nat) : Bytes := .replicate n 0
  let one := vec (zeros 2 ++ vec (zeros (n - 4)))
  let binder : Bytes := 32 :: zeros 32
  let reads {α : Type} (T : Reader α) (X : Bytes) (_ : Unit) := (decode T X).isSome
  (· ()) <$> [reads Extension.read (zeros 2 ++ vec (zeros n)), reads KeyShareEntry.read (zeros 2 ++ vec (zeros n)),
    reads KeyShareClientHello.read one, reads PskIdentity.read (vec (zeros n) ++ zeros 4),
    reads OfferedPsks.read (vec (vec (zeros (n - 6)) ++ zeros 4) ++ vec binder),
    reads OfferedPsks.read (vec (vec [0] ++ zeros 4) ++
      vec ((List.replicate (n / 256) (255 :: zeros 255)).flatten ++ .ofNat 8 (n % 256 - 1) :: zeros (n % 256 - 1))),
    reads NewSessionTicket.read (zeros 9 ++ vec (zeros n) ++ vec []),
    reads NewSessionTicket.read (zeros 9 ++ vec [0] ++ one),
    reads ServerHello.read ([3, 3] ++ zeros 36 ++ one),
    reads ClientHello.read ([3, 3] ++ zeros 33 ++ vec (zeros 2) ++ [1, 0] ++ one),
    reads ClientHello.read ([3, 3] ++ zeros 33 ++ vec (zeros n) ++ [1, 0] ++ vec (zeros 8))][i]?

def general : List Op := Rfc5116.aead (fun id => if id = 18 then some AEAD_AES_128_CCM_8 else none) ++ [
  ("width", fun | [.int (.ofNat c)] => some [nat (width c)] | _ => none),
  ("opaque-encode", fun
    | [.int (.ofNat a), .int (.ofNat b), .bytes x] => some [out ((within a b x).map (·.encode))]
    | _ => none),
  -- A vector of numbers of n bytes, and what follows it.
  ("vector", fun
    | [.int (.ofNat n), .int (.ofNat a), .int (.ofNat b), .bytes x] =>
      some ((vector (number n) a b x).elim [.fail] fun (l, rest) => l.map (nat ·.toNat) ++ [.bytes rest])
    | _ => none),
  ("decode-number", fun
    | [.int (.ofNat n), .bytes x] => some [(decode (number n) x).elim .fail (nat ·.toNat)]
    | _ => none),
  ("numbers", fun
    | [.int (.ofNat n)] => some [nat (BitVec.ofNat _ n : uint8).toNat, nat (BitVec.ofNat _ n : uint16).toNat,
        nat (BitVec.ofNat _ n : uint32).toNat, nat (BitVec.ofNat _ n : uint64).toNat]
    | _ => none),
  ("constants", fun
    | [] => open HandshakeType ContentType ExtensionType in
      some ([client_hello, server_hello, certificate_verify, finished, HandshakeType.message_hash, invalid,
        change_cipher_spec, alert, ContentType.handshake, application_data].map (nat ·.toNat) ++
        [pre_shared_key, key_share].map (nat ·.toNat) ++
        [.bytes HelloRetryRequest.random, .bytes downgrade12, .bytes downgrade11])
    | _ => none),
  ("handshake-encode", fun
    | [.int (.ofNat t), .bytes body] => some [out do return Handshake.encode ⟨.ofNat _ t, ← within _ _ body⟩]
    | _ => none),
  ("ClientHello", fun
    | [.bytes M] => some ((Handshake.select .client_hello ClientHello.read M).elim [.fail] fun m =>
        [nat m.legacy_version.toNat, .bytes m.random, .bytes m.legacy_session_id,
          .bytes (m.cipher_suites.flatMap (·.toList)), .bytes m.legacy_compression_methods,
          bit m.nullCompression] ++ extensions m.extensions)
    | _ => none),
  ("ServerHello", fun
    | [.bytes M] => some ((Handshake.select .server_hello ServerHello.read M).elim [.fail] fun m =>
        [nat m.legacy_version.toNat, .bytes m.random, .bytes m.legacy_session_id_echo, .bytes m.cipher_suite,
          nat m.legacy_compression_method.toNat, bit (isHelloRetryRequest M)] ++ extensions m.extensions)
    | _ => none),
  ("NewSessionTicket", fun
    | [.bytes body] => some ((decode NewSessionTicket.read body).elim [.fail] fun m =>
        [nat m.ticket_lifetime.toNat, nat m.ticket_age_add.toNat, .bytes m.ticket_nonce, .bytes m.ticket] ++
          extensions m.extensions)
    | _ => none),
  ("OfferedPsks", fun
    | [.bytes M] => some ((offeredPsks M).elim [.fail] fun m =>
        m.identities.flatMap (fun i => [.bytes i.identity, nat i.obfuscated_ticket_age.toNat]) ++
          m.binders.map (.bytes ·))
    | _ => none),
  ("Truncate", fun | [.bytes M] => some [out (Truncate M)] | _ => none),
  ("overwrite", fun
    | [.bytes r] => do
      let r ← vector? 32 r
      some [.bytes (overwrite r downgrade12), .bytes (overwrite r downgrade11), bit (notDowngraded r)]
    | _ => none),
  ("upTo", fun
    | .int (.ofNat i) :: M => do some (((← handshake M).upTo (← sequence[i]?)).map .bytes)
    | _ => none),
  ("HkdfLabel", fun
    | [.bytes l, .bytes c, .int (.ofNat n)] => do
      let (some l, some c) := (within _ _ l, within _ _ c) | some [.fail]
      given fun h => [.bytes (hkdfLabel l c n h).encode]
    | _ => none),
  ("suite", fun
    | [.int (.ofNat s)] => some ((suite s).elim [.fail] fun S =>
        [S.AEAD.K_LEN, iv_length S.AEAD, S.AEAD.C_LEN 0, S.HASH.L].map nat)
    | _ => none),
  ("write-keys", fun
    | [.int (.ofNat s), .bytes secret] => do
      let S ← recordSuite s
      let secret ← vector? _ secret
      some [.bytes (write_key S secret), .bytes (write_iv S secret)]
    | _ => none),
  ("nonce", fun
    | [.int (.ofNat s), .bytes iv, .int (.ofNat n)] => do
      let S ← recordSuite s
      some [.bytes (nonce S.AEAD (← vector? _ iv) (.ofNat _ n))]
    | _ => none),
  ("protect", fun
    | [.int (.ofNat s), .bytes k, .bytes iv, .int (.ofNat n), .int (.ofNat t), .bytes x, .int (.ofNat pad)] => do
      let S ← recordSuite s
      let (k, iv) := (← vector? _ k, ← vector? _ iv)
      let some x := within _ _ x | some [.fail]
      let P : TLSPlaintext := { type := .ofNat _ t, fragment := x }
      if pad = 0 then given fun h => [.bytes (protect S.AEAD k iv (.ofNat _ n) P (h := h)).encode]
      else given fun h => [.bytes (protect S.AEAD k iv (.ofNat _ n) P pad h).encode]
    | _ => none),
  ("deprotect", fun
    | [.int (.ofNat s), .bytes k, .bytes iv, .int (.ofNat n), .bytes record] => do
      let S ← recordSuite s
      let (k, iv) := (← vector? _ k, ← vector? _ iv)
      some ((decode TLSCiphertext.read record >>= deprotect S.AEAD k iv (.ofNat _ n)).elim [.fail] plaintext)
    | _ => none),
  -- Zeros and a type as the cleartext of a record, and zeros as a fragment: whether they are accepted.
  ("record-limits", fun
    | [.int (.ofNat s), .int (.ofNat n), .int (.ofNat t), .int (.ofNat pad)] => do
      let S ← recordSuite s
      let (k, iv) := (Vector.replicate _ (0 : Byte), Vector.replicate _ (0 : Byte))
      let x : Bytes := List.replicate n 0
      let sent : Option Bytes := do
        let P : TLSPlaintext := { type := .ofNat _ t, fragment := ← within _ _ x }
        if h : _ then some (protect S.AEAD k iv 0 P pad h).encode else none
      let header (l : Nat) : Bytes := [23, 3, 3] ++ (bytesBE (n := 2) (.ofNat _ l)).toList
      let I : Bytes := x ++ [BitVec.ofNat 8 t] ++ List.replicate pad 0
      let l := S.AEAD.C_LEN I.length
      let received : Option TLSPlaintext := do
        let C ← S.AEAD.tryEncrypt k (nonce S.AEAD iv 0) I (header l)
        deprotect S.AEAD k iv 0 (← decode TLSCiphertext.read (header l ++ C.toList))
      some [.bits [sent.isSome, received.isSome, (decode TLSPlaintext.read (header n ++ x)).isSome,
        (decode TLSCiphertext.read (header n ++ x)).isSome]]
    | _ => none),
  ("inner", fun
    | [.bytes x] => some ((TLSInnerPlaintext.scan x).elim [.fail] fun I =>
        [.bytes I.content, nat I.type.toNat, nat I.length_of_padding, .bytes I.encode])
    | _ => none),
  ("plaintext", fun
    | [.bytes x] => some ((decode TLSPlaintext.read x).elim [.fail] fun P => plaintext P ++ [bit (P.encode = x)])
    | [.int (.ofNat t), .bytes x] => do some [.bytes (TLSPlaintext.encode { type := .ofNat _ t, fragment := ← within _ _ x })]
    | _ => none),
  ("ciphertext", fun | [.bytes x] => some [out ((decode TLSCiphertext.read x).map (·.encode))] | _ => none),
  ("largest", fun | [.int (.ofNat i), .int (.ofNat n)] => do some [bit (← largest i n)] | _ => none),
  ("ticket-age", fun
    | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat t), .int (.ofNat rtt)] =>
      let (a, b) : uint32 × uint32 := (.ofNat _ a, .ofNat _ b)
      some [nat (obfuscated_ticket_age a b).toNat, nat (clients_ticket_age a b).toNat,
        nat (expected_arrival_time (adjusted_creation_time t rtt) a)]
    | _ => none),
  ("usable", fun | [.int (.ofNat l), .int (.ofNat a)] => some [bit (usable (.ofNat _ l) a)] | _ => none),
  ("successor", fun | [.int (.ofNat n)] => some [(successor (.ofNat _ n)).elim .fail (nat ·.toNat)] | _ => none),
  ("limits", fun | [.int (.ofNat n)] => some [.bits [mayUpdate n, withinLimitGCM n]] | _ => none),
  ("group", fun
    | [.int (.ofNat g)] => match group g with
      | some G => some [nat G.1.shareLength, nat G.1.secretLength]
      | none => some [.fail]
    | _ => none),
  ("key-share", fun
    | [.int (.ofNat g), .bytes key] => do
      let some ⟨G, read⟩ := group g | none
      some [.bytes (KeyShareEntry.encode ⟨G.value, ← within _ _ (G.key_exchange (← read key))⟩)]
    | _ => none),
  ("shared-secret", fun
    | [.int (.ofNat g), .bytes key, .bytes peer] => do
      let some ⟨G, read⟩ := group g | none
      some [out ((G.receive (← read key) peer).map (·.toList))]
    | _ => none),
  ("client-shares", fun | [.bytes M] => some ((clientShares M).elim [.fail] (·.flatMap entry)) | _ => none),
  ("server-share", fun | [.bytes M] => some ((serverShare M).elim [.fail] entry) | _ => none),
  ("sign", fun
    | .int (.ofNat s) :: random :: .bytes M :: key => do
      let some S := scheme s | none
      if h : _ then ends (S.A.sign (← S.privateKey key) (← S.random random) M h) ([.bytes ·]) else none
    | _ => none),
  ("verify", fun
    | .int (.ofNat s) :: .bytes M :: .bytes signature :: key => do
      let some S := scheme s | none
      if h : _ then some [.bits [S.A.handshake, S.A.verify (← S.publicKey key) M signature h]] else none
    | _ => none),
  -- A scheme whose signatures have n bytes.
  ("signature-length", fun
    | [.int (.ofNat n)] =>
      let A : SignatureScheme := ⟨0, true, Unit, Unit, Unit, fun _ _ _ _ => some (some (.replicate n 0)), fun _ _ _ _ => true⟩
      ends (CertificateVerify.sign Fips180.SHA256.bytes A .server [] [] () () ⟨by decide, rfl⟩) fun m =>
        [nat m.encode.length, bit (decode CertificateVerify.read m.encode).isSome]
    | _ => none),
  -- The schedule of a client, from its key and the share in the ServerHello.
  ("client", fun
    | .int (.ofNat s) :: .bits mask :: PSK :: .bytes key :: M => do
      let (S, M) := (← suite s, ← handshake M)
      let e ← serverShare (← M .ServerHello)
      let some ⟨G, read⟩ := group e.group.toNat | none
      schedule S.HASH mask (← optional PSK) (some (← G.receive (← read key) e.key_exchange)) M
    | _ => none),
  ("binder", fun
    | .int (.ofNat s) :: .int (.ofNat t) :: .bytes key :: .bytes hello :: earlier => do
      let (S, T, earlier) := (← suite s, ← suite t, ← strings earlier)
      let key ← vector? _ key
      let some truncated := Truncate hello | some [.fail]
      given fun h => [.bytes (PskBinderEntry S.HASH T.HASH key earlier truncated h)]
    | _ => none),
  ("valid-binder", fun
    | .int (.ofNat s) :: .bytes key :: .int (.ofNat i) :: .bytes hello :: earlier => do
      let (S, earlier) := (← suite s, ← strings earlier)
      let key ← vector? _ key
      given fun h => [bit (validBinder S.HASH key earlier hello (.ofNat _ i) h)]
    | _ => none)]

instance (a b c) : Decidable (PermittedResponses a b c) := by unfold PermittedResponses; infer_instance
instance (a b) : Decidable (PermittedIn a b) := by unfold PermittedIn; infer_instance
instance (a b) : Decidable (PermittedServerHello a b) := by unfold PermittedServerHello; infer_instance
instance (a b) : Decidable (PermittedAfterRetry a b) := by unfold PermittedAfterRetry; infer_instance
instance (a b) : Decidable (PermittedVersion a b) := by unfold PermittedVersion; infer_instance
instance (a b) : Decidable (PermittedCookie a b) := by unfold PermittedCookie; infer_instance
instance (a) : Decidable (PermittedSchemes a) := by unfold PermittedSchemes; infer_instance
instance (a) : Decidable (PermittedGroups a) := by unfold PermittedGroups; infer_instance
instance (a b c) : Decidable (PermittedClientShares a b c) := by unfold PermittedClientShares; infer_instance
instance (a b c) : Decidable (PermittedSelectedGroup a b c) := by unfold PermittedSelectedGroup; infer_instance
instance (a b c d) : Decidable (PermittedServerShare a b c d) := by unfold PermittedServerShare; infer_instance
instance (a) : Decidable (PermittedReuse a) := by unfold PermittedReuse; infer_instance
instance (a b) : Decidable (PermittedRequestContexts a b) := by unfold PermittedRequestContexts; infer_instance
instance (a b c d) : Decidable (PermittedAlgorithm a b c d) := by cases d <;> unfold PermittedAlgorithm <;> infer_instance
instance (a) : Decidable (PermittedTickets a) := by unfold PermittedTickets; infer_instance
instance (a b) : Decidable (PermittedEarlyData a b) := by unfold PermittedEarlyData; infer_instance
instance (a) : Decidable (PermittedRequestUpdate a) := by unfold PermittedRequestUpdate; infer_instance
instance (a b) : Decidable (PermittedMode a b) := by unfold PermittedMode; infer_instance
instance (a) : Decidable (PermittedPskExtensions a) := by unfold PermittedPskExtensions; infer_instance
instance (a b) : Decidable (RecommendedTicketAge a b) := by cases b <;> unfold RecommendedTicketAge <;> infer_instance
instance (a) : Decidable (PermittedBinders a) := by unfold PermittedBinders; infer_instance
instance (a b c) : Decidable (PermittedIdentity a b c) := by unfold PermittedIdentity; infer_instance
instance (a b) : Decidable (PermittedRecordVersion a b) := by unfold PermittedRecordVersion; infer_instance
instance (a b) : Decidable (RecommendedRecordVersion a b) := by unfold RecommendedRecordVersion; infer_instance
instance (a) : Decidable (PermittedFragment a) := by unfold PermittedFragment; infer_instance
instance (a) : Decidable (PermittedUnprotected a) := by unfold PermittedUnprotected; infer_instance
instance (a) : Decidable (PermittedClientHello a) := by unfold PermittedClientHello; infer_instance
instance (a) : Decidable (PermittedType a) := by unfold PermittedType; infer_instance
instance (a b) : Decidable (PermittedSelection a b) := by unfold PermittedSelection; infer_instance
instance (a b) : Decidable (PermittedAuthentication a b) := by unfold PermittedAuthentication; infer_instance
instance (a) : Decidable (PermittedOffer a) := by unfold PermittedOffer; infer_instance
instance (a) : Decidable (PermittedScheme a) := by unfold PermittedScheme; infer_instance
instance (a) : Decidable (RecommendedScheme a) := by unfold RecommendedScheme; infer_instance
instance (a b) : Decidable (RecommendedKeyShare a b) := by unfold RecommendedKeyShare; infer_instance
instance (a) (b : _ → Bool) : Decidable (RecommendedPskSuites a b) := by unfold RecommendedPskSuites; infer_instance
instance (a b) : Decidable (PermittedEarlyIdentity a b) := by unfold PermittedEarlyIdentity; infer_instance
instance (a) (b : _ → Bool) : Decidable (PermittedPskSuite a b) := by unfold PermittedPskSuite; infer_instance
instance (a) : Decidable (PermittedSequenceNumbers a) := by unfold PermittedSequenceNumbers; infer_instance
instance (a b c) : Decidable (PermittedSupport a b c) := by unfold PermittedSupport; infer_instance
instance (a b) : Decidable (RecommendedSupport a b) := by unfold RecommendedSupport; infer_instance
instance (a) : Decidable (PermittedExtensionSupport a) := by unfold PermittedExtensionSupport; infer_instance
instance (a b) : Decidable (RecommendedKeySizes a b) := by unfold RecommendedKeySizes; infer_instance
instance (a) : Decidable (RecommendedTicketUse a) := by unfold RecommendedTicketUse; infer_instance
instance (a b) : Decidable (PermittedEarlyVersion a b) := by unfold PermittedEarlyVersion; infer_instance
instance (a) : Decidable (RecommendedOutputLength a) := by unfold RecommendedOutputLength; infer_instance
instance (a b c d) : Decidable (PermittedCertificateVerify a b c d) := by
  cases d <;> unfold PermittedCertificateVerify <;> infer_instance

/-! For the requirements, lists are given as streams of encoded elements, and Hello messages by their bodies. -/
def block (x : Bytes) : Option (List Extension) := elements Extension.read x
def codes (x : Bytes) : Option (List uint16) := elements (number 2) x
def shares (x : Bytes) : Option (List KeyShareEntry) := elements KeyShareEntry.read x
def carrier (n : Nat) : Option Carrier := [.CH, .SH, .EE, .CT, .CR, .NST, .HRR][n]?

def requirements : List Op := [
  -- For a block, whether it is permitted in each message, in the order of the notation.
  ("Table1", fun
    | [.bytes x] => do
      let x ← block x
      some [.bits (((List.range 7).filterMap carrier).map (PermittedIn · x))]
    | _ => none),
  ("PermittedResponses", fun
    | [.int (.ofNat m), .bytes x, .bytes y] => do some [bit (PermittedResponses (← carrier m) (← block x) (← block y))]
    | _ => none),
  ("distinctTypes", fun | [.bytes x] => do some [bit (distinctTypes (← block x))] | _ => none),
  ("PermittedServerHello", fun
    | [.bytes x, .bytes y] => do
      some [bit (PermittedServerHello (← decode ServerHello.read x) (← decode ClientHello.read y))]
    | _ => none),
  ("PermittedAfterRetry", fun
    | [.bytes x, .bytes y] => do
      some [bit (PermittedAfterRetry (← decode ServerHello.read x) (← decode ServerHello.read y))]
    | _ => none),
  ("PermittedVersion", fun
    | [.int (.ofNat v), .bytes x] => do some [bit (PermittedVersion (.ofNat _ v) (← codes x))]
    | _ => none),
  ("PermittedCookie", fun | [.bytes x, .bytes y] => do some [bit (PermittedCookie (← block x) (← block y))] | _ => none),
  ("PermittedSchemes", fun | [.bytes x] => do some [bit (PermittedSchemes (← codes x))] | _ => none),
  -- Each value alone as a list of schemes and as a list of groups.
  ("reserved", fun
    | [.bytes x] => do
      let x ← codes x
      some [.bits (x.map (PermittedSchemes [·])), .bits (x.map (PermittedGroups [·]))]
    | _ => none),
  ("PermittedGroups", fun | [.bytes x] => do some [bit (PermittedGroups (← codes x))] | _ => none),
  ("PermittedClientShares", fun
    | [.bytes g, .bytes c, .bytes s] => do some [bit (PermittedClientShares (← codes g) (← shares c) (← codes s).head?)]
    | _ => none),
  ("PermittedSelectedGroup", fun
    | [.bytes g, .bytes c, .int (.ofNat s)] => do
      some [bit (PermittedSelectedGroup (← codes g) (← shares c) (.ofNat _ s))]
    | _ => none),
  ("PermittedServerShare", fun
    | [.bytes g, .bytes c, .bytes s, .bytes e] => do
      some [bit (PermittedServerShare (← codes g) (← shares c) (← codes s).head? (← decode KeyShareEntry.read e))]
    | _ => none),
  ("PermittedReuse", fun sent => do some [bit (PermittedReuse (← (← strings sent).mapM shares))]),
  ("PermittedRequestContexts", fun
    | main :: post => do
      some [bit (PermittedRequestContexts (← (← optional main).mapM (within _ _)) (← (← strings post).mapM (within _ _)))]
    | _ => none),
  ("PermittedAlgorithm", fun
    | [.bytes m, .bytes x, .bits [u], .int (.ofNat s)] => do
      some [bit (PermittedAlgorithm (← decode CertificateVerify.read m) (← codes x) u (← sender s))]
    | _ => none),
  ("PermittedTickets", fun
    | [.bytes x] => do some [bit (PermittedTickets (← elements NewSessionTicket.read x))]
    | _ => none),
  ("PermittedEarlyData", fun
    | [.int (.ofNat m), .int (.ofNat n)] => some [bit (PermittedEarlyData (.ofNat _ m) n)]
    | _ => none),
  ("PermittedRequestUpdate", fun | [.bytes x] => some [.bits (x.map (PermittedRequestUpdate ·))] | _ => none),
  ("PermittedMode", fun | [.bytes m, .bytes x] => do some [bit (PermittedMode (← decode ServerHello.read m) x)] | _ => none),
  ("PermittedClientHello", fun
    | [.bytes m] => do
      let m ← decode ClientHello.read m
      some [bit (PermittedPskExtensions m), bit (PermittedClientHello m)]
    | _ => none),
  ("RecommendedTicketAge", fun
    | [.bytes x] => do
      let i ← decode PskIdentity.read x
      some [bit (RecommendedTicketAge i .external), bit (RecommendedTicketAge i .resumption)]
    | _ => none),
  ("selected-identity", fun
    | [.bytes m] => do some [(selected_identity (← decode ServerHello.read m)).elim .fail (nat ·.toNat)]
    | _ => none),
  ("PermittedIdentity", fun
    | [.bytes x, .int (.ofNat i), .bytes e] => do
      let psks ← decode OfferedPsks.read x
      some [bit (PermittedBinders psks), bit (PermittedIdentity psks (.ofNat _ i) (← block e))]
    | _ => none),
  ("PermittedRecord", fun
    | [.bytes x, .bits [i]] => do
      let P ← decode TLSPlaintext.read x
      some [.bits [PermittedRecordVersion P i, RecommendedRecordVersion P i, PermittedFragment P, PermittedUnprotected P]]
    | _ => none)]

def further : List Op := [
  -- Each byte as the type of a message, then two types.
  ("PermittedType", fun
    | [.bytes x] => open HandshakeType in
      some [.bits (x.map fun t => PermittedType ⟨t, [], by decide⟩), nat end_of_early_data.toNat, nat key_update.toNat]
    | _ => none),
  ("PermittedSelection", fun
    | [.bytes m] => do
      let m ← decode ServerHello.read m
      some [.bits [PermittedSelection m false, PermittedSelection m true], (selected_version m).elim .fail (nat ·.toNat)]
    | _ => none),
  ("isTLS13", fun
    | [.bytes m] => do
      let m ← decode ClientHello.read m
      some [.bits [m.isTLS13, PermittedOffer m]]
    | _ => none),
  -- The data of an extension of this type in a ClientHello.
  ("extension-data", fun
    | [.int (.ofNat t), .bytes x] => do
      let numbers {n : Nat} (T : Reader (List (BitVec n))) := (decode T x).elim [.fail] (·.map (nat ·.toNat))
      match t with
      | 10 => some (numbers NamedGroupList.read)
      | 13 => some (numbers SignatureSchemeList.read)
      | 43 => some (numbers SupportedVersions.read)
      | 44 => some [out ((decode Cookie.read x).map (·.val))]
      | 45 => some (numbers PskKeyExchangeModes.read)
      | _ => none
    | _ => none),
  -- Whether each of these five is read with a vector of n bytes.
  ("extension-length", fun
    | [.int (.ofNat n)] =>
      let vec (k : Nat) : Bytes := (bytesBE (n := k) (.ofNat _ n)).toList ++ .replicate n 0
      some [.bits [(decode NamedGroupList.read (vec 2)).isSome, (decode SignatureSchemeList.read (vec 2)).isSome,
        (decode SupportedVersions.read (vec 1)).isSome, (decode Cookie.read (vec 2)).isSome,
        (decode PskKeyExchangeModes.read (vec 1)).isSome]]
    | _ => none),
  ("EarlyDataIndication", fun
    | [.int (.ofNat m), .bytes x] => do
      some ((decode (EarlyDataIndication.read (← carrier m)) x).elim [.fail] fun n => [.bytes []] ++ n.toList.map (nat ·.toNat))
    | _ => none),
  -- With a certificate, resumption or neither.
  ("hello-conditions", fun
    | [.bytes m, .bits [b]] => do
      let m ← decode ClientHello.read m
      some [bit (PermittedAuthentication m b), bit (RecommendedKeyShare m b)]
    | _ => none),
  ("PermittedScheme", fun | [.bytes x] => do some [.bits ((← codes x).map (PermittedScheme ·))] | _ => none),
  ("RecommendedScheme", fun | [.bytes x] => do some [.bits ((← codes x).map (RecommendedScheme ·))] | _ => none),
  ("PermittedCertificateVerify", fun
    | [c, v, .bits [e]] => do
      let (c, v) := (← optional c, ← optional v)
      some [.bits [PermittedCertificateVerify c v e .client, PermittedCertificateVerify c v e .server]]
    | _ => none),
  -- The last argument has the cipher suites that indicate the Hash.
  ("RecommendedPskSuites", fun
    | [.bytes m, .bytes x] => do
      let x ← elements (fixed 2) x
      some [bit (RecommendedPskSuites (← decode ClientHello.read m) (· ∈ x))]
    | _ => none),
  ("PermittedPskSuite", fun
    | [.bytes m, .bytes x] => do
      let x ← elements (fixed 2) x
      some [bit (PermittedPskSuite (← decode ServerHello.read m) (· ∈ x))]
    | _ => none),
  ("PermittedEarlyIdentity", fun
    | [.bytes x, .bytes i] => do some [bit (PermittedEarlyIdentity (← decode OfferedPsks.read x) (← within _ _ i))]
    | _ => none),
  ("PermittedSequenceNumbers", fun
    | [.bytes x] => do some [bit (PermittedSequenceNumbers (← elements (number 8) x))]
    | _ => none),
  ("support", fun
    | [.bytes s, .bytes a, .bytes g] => do
      let (s, a, g) := (← elements (fixed 2) s, ← codes a, ← codes g)
      some [bit (PermittedSupport s a g), bit (RecommendedSupport s g)]
    | _ => none),
  ("PermittedExtensionSupport", fun | [.bytes x] => do some [bit (PermittedExtensionSupport (← codes x))] | _ => none),
  ("RecommendedKeySizes", fun
    | [.bytes x, .bytes y] => do some [bit (RecommendedKeySizes ((← codes x).map (·.toNat)) ((← codes y).map (·.toNat)))]
    | _ => none),
  -- Each byte is a ticket.
  ("RecommendedTicketUse", fun offered => do
    some [bit (RecommendedTicketUse (← (← strings offered).mapM (·.mapM fun t => within _ _ [t])))]),
  ("PermittedEarlyVersion", fun
    | [.bytes m, .int (.ofNat v)] => do some [bit (PermittedEarlyVersion (← decode ClientHello.read m) (.ofNat _ v))]
    | _ => none),
  ("RecommendedOutputLength", fun | [.int (.ofNat n)] => some [bit (RecommendedOutputLength n)] | _ => none)]

deriving instance DecidableEq for Extension, ClientHello, EarlyParameters
instance (a b c) : Decidable (PermittedRetry a b c) := by unfold PermittedRetry; infer_instance
instance (a b) : Decidable (PermittedRenegotiation a b) := by unfold PermittedRenegotiation; infer_instance
instance (a b) : Decidable (RecommendedRandom a b) := by unfold RecommendedRandom; infer_instance
instance (a) : Decidable (RecommendedVersions a) := by unfold RecommendedVersions; infer_instance
instance (a b) : Decidable (PermittedIndication a b) := by unfold PermittedIndication; infer_instance
instance (a b c) : Decidable (PermittedOmissions a b c) := by unfold PermittedOmissions; infer_instance
instance (a b) : Decidable (PermittedSha1 a b) := by unfold PermittedSha1; infer_instance
instance (a) : Decidable (PermittedFilters a) := by unfold PermittedFilters; infer_instance
instance (a) : Decidable (PermittedPurposes a) := by unfold PermittedPurposes; infer_instance
instance (a b) : Decidable (PermittedPostHandshakeRequest a b) := by unfold PermittedPostHandshakeRequest; infer_instance
instance (a) : Decidable (PermittedGroup a) := by unfold PermittedGroup; infer_instance
instance (a b c d e) : Decidable (PermittedOverlap a b c d e) := by unfold PermittedOverlap; infer_instance
instance (a b c) : Decidable (PermittedRetryRequest a b c) := by unfold PermittedRetryRequest; infer_instance
instance (a b) : Decidable (PermittedEarlyOffer a b) := by unfold PermittedEarlyOffer; infer_instance
instance (a b) : Decidable (PermittedResend a b) := by unfold PermittedResend; infer_instance
instance (a b c d) : Decidable (PermittedAcceptance a b c d) := by unfold PermittedAcceptance; infer_instance
instance (a) : Decidable (PermittedPlaces a) := by unfold PermittedPlaces; infer_instance
instance (a) : Decidable (PermittedPresence a) := by unfold PermittedPresence; infer_instance
instance (a b c d) : Decidable (PermittedChoice a b c d) := by unfold PermittedChoice; infer_instance
instance (a) : Decidable (PermittedPskPlace a) := by unfold PermittedPskPlace; infer_instance
instance (a b c d) : Decidable (RecommendedFreshness a b c d) := by unfold RecommendedFreshness; infer_instance
instance (a b) : Decidable (PermittedNegotiation a b) := by cases b <;> unfold PermittedNegotiation <;> infer_instance
instance (a b) (c : _ → Bool) (d : _ → _ → Bool) : Decidable (PermittedMatch a b c d) := by
  unfold PermittedMatch; infer_instance
instance (a) (b : _ → Bytes) : Decidable (PermittedBinderValues a b) := by unfold PermittedBinderValues; infer_instance
instance (a b) (c : _ → Bool) : Decidable (PermittedRetryPsks a b c) := by unfold PermittedRetryPsks; infer_instance
instance (a) (b : _ → Bool) : Decidable (RecommendedRetryPsks a b) := by unfold RecommendedRetryPsks; infer_instance

/-- The arcs of an OID, one in each byte. -/
def arcs (args : List Value) : Option (List X690.OID) := (strings args).map (·.map (·.map (·.toNat)))
def filters (x : Bytes) : Option (List OIDFilter) := elements OIDFilter.read x
def identities (x : Bytes) : Option (List PskIdentity) := x.mapM fun i => do return ⟨← within _ _ [i], 0⟩
def parameters : List Value → Option EarlyParameters
  | [.int (.ofNat v), .bytes s, p] => do return ⟨.ofNat _ v, ← vector? 2 s, ← optional p⟩
  | _ => none

def earlier : List Op := [
  -- Elements of k bytes in n bytes, and what follows.
  ("fixedVector", fun
    | [.int (.ofNat k), .int (.ofNat n), .bytes x] =>
      some ((fixedVector (fixed k) n x).elim [.fail] fun (l, rest) => l.map (.bytes ·.toList) ++ [.bytes rest])
    | _ => none),
  ("selectedTypes", fun | [] => some [.bytes selectedTypes] | _ => none),
  -- The version of the first ClientHello is given apart.
  ("PermittedRetry", fun
    | [.bytes m, .bytes n, .int (.ofNat v), .bytes r] => do
      let n := { ← decode ClientHello.read n with legacy_version := .ofNat _ v }
      some [bit (PermittedRetry (← decode ClientHello.read m) n (← block r))]
    | _ => none),
  ("PermittedRenegotiation", fun
    | [.int (.ofNat v), .int (.ofNat p)] => some [bit (PermittedRenegotiation (.ofNat _ v) (.ofNat _ p))]
    | _ => none),
  ("serverRandom", fun
    | [.bytes r, .int (.ofNat v)] => do
      let r ← vector? 32 r
      some [.bytes (serverRandom r (.ofNat _ v)), bit (RecommendedRandom r (.ofNat _ v))]
    | _ => none),
  ("PermittedNegotiation", fun
    | [.int (.ofNat v), x] => do some [bit (PermittedNegotiation (.ofNat _ v) (← (← optional x).mapM codes))]
    | _ => none),
  ("RecommendedVersions", fun | [.bytes x] => do some [bit (RecommendedVersions (← codes x))] | _ => none),
  -- The legacy version, the extensions and the negotiated version.
  ("PermittedIndication", fun
    | [.int (.ofNat l), .bytes x, .int (.ofNat v)] => do
      let m : ServerHello := ⟨.ofNat _ l, .replicate _ 0, ⟨[], by decide⟩, #v[0x13, 1], 0, ← block x⟩
      some [bit (PermittedIndication m (.ofNat _ v))]
    | _ => none),
  -- The places that have a message. The results are for the four values of psk and empty.
  ("PermittedOmissions", fun
    | [.bits x] => do
      let M ← handshake (x.map fun b => if b then .bytes [] else .fail)
      some [.bits [PermittedOmissions M false false, PermittedOmissions M false true, PermittedOmissions M true false,
        PermittedOmissions M true true]]
    | _ => none),
  ("private-ranges", fun
    | [] => some ([private_use, ffdhe_private_use, ecdhe_private_use].flatMap fun r => [nat r.1.toNat, nat r.2.toNat])
    | _ => none),
  ("certificateSchemes", fun
    | [.bytes x] => do some ((certificateSchemes (← block x)).elim [.fail] (·.map (nat ·.toNat)))
    | _ => none),
  -- 0 is SHA-1 and 1 is SHA-256.
  ("PermittedSha1", fun
    | [.bytes x] => open Rfc8017 in do
      let x ← x.mapM ([id_sha1, id_sha256][·.toNat]?)
      some [.bits [PermittedSha1 x false, PermittedSha1 x true]]
    | _ => none),
  ("CertificateAuthorities", fun
    | [.bytes x] => some ((decode CertificateAuthoritiesExtension.read x).elim [.fail] (·.map (.bytes ·.val)))
    | _ => none),
  ("OIDFilterExtension", fun
    | [.bytes x] => some ((decode OIDFilterExtension.read x).elim [.fail] fun l => bit (PermittedFilters l) ::
        l.flatMap fun f => [.bytes f.certificate_extension_oid, .bytes f.certificate_extension_values])
    | _ => none),
  -- Whether a name, a list of names, an OID, values and a list of filters are read with n bytes. A list has one entry.
  ("certificate-length", fun
    | [.int (.ofNat n)] =>
      let vec (k : Nat) (x : Bytes) : Bytes := (bytesBE (n := k) (.ofNat _ x.length)).toList ++ x
      let zeros (n : Nat) : Bytes := .replicate n 0
      some [.bits [(decode (α := DistinguishedName) (Opaque.read _ _) (vec 2 (zeros n))).isSome,
        (decode CertificateAuthoritiesExtension.read (vec 2 (vec 2 (zeros (n - 2))))).isSome,
        (decode OIDFilter.read (vec 1 (zeros n) ++ vec 2 [])).isSome,
        (decode OIDFilter.read (vec 1 [0] ++ vec 2 (zeros n))).isSome,
        (decode OIDFilterExtension.read (vec 2 (vec 1 [0] ++ vec 2 (zeros (n - 4))))).isSome]]
    | _ => none),
  -- Extensions are given as filters, OIDs have one byte, and each byte is a value.
  ("PermittedMatch", fun
    | [.bytes f, .bytes c, .bytes r] => do
      let c := (← filters c).map fun e => (e.certificate_extension_oid.val, e.certificate_extension_values.val)
      some [bit (PermittedMatch (← filters f) c (· ∈ r.map ([·])) (·.certificate_extension_values.val ⊆ ·))]
    | _ => none),
  ("matchesKeyUsage", fun
    | [.bits r, .bits c] => do some [bit (matchesKeyUsage ⟨← vector? 9 r⟩ ⟨← vector? 9 c⟩)]
    | _ => none),
  -- n OIDs of the request, then those of the certificate.
  ("matchesExtendedKeyUsage", fun
    | .int (.ofNat n) :: x => do
      let x ← arcs x
      some [bit (matchesExtendedKeyUsage (x.take n) (x.drop n)), bit (PermittedPurposes (x.take n))]
    | _ => none),
  ("PostHandshakeAuth", fun | [.bytes x] => some [bit (decode PostHandshakeAuth.read x).isSome] | _ => none),
  ("hello-offers", fun
    | [.bytes m, .bits [b]] => do
      let m ← decode ClientHello.read m
      some [bit (PermittedPostHandshakeRequest m b), bit (PermittedEarlyOffer m b)]
    | _ => none),
  ("PermittedGroup", fun | [.bytes x] => do some [.bits ((← codes x).map (PermittedGroup ·))] | _ => none),
  ("PermittedOverlap", fun
    | [.bytes a, .bytes b, .bytes c, .bytes d] => do
      let (a, b, c, d) := (← elements (fixed 2) a, ← elements (fixed 2) b, ← codes c, ← codes d)
      some [.bits [PermittedOverlap a b c d false, PermittedOverlap a b c d true]]
    | _ => none),
  ("KeyShareHelloRetryRequest", fun
    | [.bytes x] => some [(decode KeyShareHelloRetryRequest.read x).elim .fail (nat ·.toNat)]
    | _ => none),
  ("PermittedRetryRequest", fun
    | [.bytes c, .int (.ofNat g)] => do
      let c ← shares c
      some [.bits [PermittedRetryRequest c (.ofNat _ g) false, PermittedRetryRequest c (.ofNat _ g) true]]
    | _ => none),
  ("entry", fun
    | [.int (.ofNat g), .bytes key, .bytes peer] => do
      let some ⟨G, read⟩ := group g | none
      let (key, peer) := (← read key, ← decode KeyShareEntry.read peer)
      given fun h => [.bytes (G.entry key h).encode, out ((G.receiveEntry key peer).map (·.toList))]
    | _ => none),
  -- A group whose shares have n bytes.
  ("entry-length", fun
    | [.int (.ofNat n)] =>
      let G : Group := ⟨0, Unit, n, 0, fun _ => .replicate n 0, fun _ _ => none⟩
      given fun h => [nat (G.entry () h).encode.length]
    | _ => none),
  -- None, early data, or the handshake keys of the client or the server.
  ("protection", fun
    | [] => some (sequence.map fun place => match place.protection with
      | none => nat 0
      | some .early => nat 1
      | some (.initialHandshake .client) => nat 2
      | some (.initialHandshake .server) => nat 3
      | some _ => .fail)
    | _ => none),
  ("PermittedResend", fun | [a, b] => do some [bit (PermittedResend (← optional a) (← optional b))] | _ => none),
  -- The entry for an identity repeats its first byte.
  ("PermittedBinderValues", fun
    | [.bytes x] => do
      some [bit (PermittedBinderValues (← decode OfferedPsks.read x) fun i => (i.take 1).flatMap (.replicate 32))]
    | _ => none),
  -- Each byte is an identity.
  ("retry-psks", fun
    | [.bytes a, .bytes b, .bytes c] => do
      let (a, b) := (← identities a, ← identities b)
      some [bit (PermittedRetryPsks a b (· ∈ c.map ([·]))), bit (RecommendedRetryPsks a (· ∈ c.map ([·])))]
    | _ => none),
  ("PermittedAcceptance", fun
    | .bytes m :: .bytes e :: rest => do
      some [bit (PermittedAcceptance (← decode ServerHello.read m) (← block e) (← parameters (rest.take 3))
        (← parameters (rest.drop 3)))]
    | _ => none)]

def messages : List Op := [
  ("encodeVector", fun
    | [.int (.ofNat a), .int (.ofNat b), .bytes x] => do
      let x ← block x
      given fun h => [.bytes (encodeVector Extension.encode a b x h)]
    | _ => none),
  ("PermittedPlaces", fun M => do
    let M ← handshake M
    some [bit (PermittedPlaces M), bit (PermittedPresence M)]),
  ("enumerations", fun
    | [] => some ((signatureSchemes .multiplied Sp800186.P256).map (nat ·.value.toNat) ++
        namedGroups.map (nat ·.value.toNat))
    | _ => none),
  ("PermittedChoice", fun
    | [.bytes a, .bytes b, .bytes c, .bytes d] => do
      some [bit (PermittedChoice (← vector? 2 a) (← elements (fixed 2) b) (← codes c).head? (← codes d))]
    | _ => none),
  ("ServerHello-suite", fun
    | [.bytes m] => do some [out ((← decode ServerHello.read m).suite.map (·.VALUE.toList))]
    | _ => none),
  ("PermittedPskPlace", fun | [.bytes m] => do some [bit (PermittedPskPlace (← decode ClientHello.read m))] | _ => none),
  ("RecommendedFreshness", fun
    | [.bytes e, .int (.ofNat a), .int (.ofNat t), .int (.ofNat d)] => do
      some [bit (RecommendedFreshness (← block e) (.ofNat _ a) t d)]
    | _ => none),
  ("ticket-identity", fun
    | [.bytes m, .int (.ofNat a)] => do
      let i := (← decode NewSessionTicket.read m).identity (.ofNat _ a)
      some [.bytes i.identity, nat i.obfuscated_ticket_age.toNat]
    | _ => none)]

instance (a b c) : Decidable (PermittedSuite a b c) := by unfold PermittedSuite; infer_instance
instance (a b) : Decidable (PermittedCertificates a b) := by unfold PermittedCertificates; infer_instance
instance (a) : Decidable (PermittedRequestExtensions a) := by unfold PermittedRequestExtensions; infer_instance
instance (a b) : Decidable (PermittedCertificateType a b) := by unfold PermittedCertificateType; infer_instance
instance (a b) : Decidable (RecommendedChainExtension a b) := by unfold RecommendedChainExtension; infer_instance
instance (a b) : Decidable (RecommendedIssuers a b) := by unfold RecommendedIssuers; infer_instance
instance (a b c) : Decidable (PermittedChain a b c) := by unfold PermittedChain; infer_instance
instance (a) : Decidable (PermittedChainHashes a) := by unfold PermittedChainHashes; infer_instance
instance (a) : Decidable (RecommendedChainHashes a) := by unfold RecommendedChainHashes; infer_instance
instance (a b) : Decidable (PermittedEndOfEarlyData a b) := by unfold PermittedEndOfEarlyData; infer_instance
instance (a) : Decidable (PermittedTicketHello a) := by unfold PermittedTicketHello; infer_instance
instance (a b) : Decidable (RecommendedServerName a b) := by unfold RecommendedServerName; infer_instance
instance (a b c) : Decidable (PermittedResponse a b c) := by unfold PermittedResponse; infer_instance
instance (a b c) : Decidable (PermittedUpdateReply a b c) := by unfold PermittedUpdateReply; infer_instance
instance (a) : Decidable (PermittedUpdateRequests a) := by unfold PermittedUpdateRequests; infer_instance
instance (a b) : Decidable (PermittedContentType a b) := by unfold PermittedContentType; infer_instance
instance (a) : Decidable (PermittedLevel a) := by unfold PermittedLevel; infer_instance
instance (a) : Decidable (PermittedClosure a) := by unfold PermittedClosure; infer_instance
instance (a) : Decidable (PermittedAlert a) := by unfold PermittedAlert; infer_instance
instance (a) : Decidable (PermittedReplays a) := by unfold PermittedReplays; infer_instance
instance (a b) : Decidable (RecommendedWindow a b) := by unfold RecommendedWindow; infer_instance
instance (a b) : Decidable (PermittedFallback a b) := by unfold PermittedFallback; infer_instance
instance (a b c) : Decidable (RecommendedTicketIssue a b c) := by unfold RecommendedTicketIssue; infer_instance
instance (a b) : Decidable (RecommendedEarlierVersion a b) := by unfold RecommendedEarlierVersion; infer_instance
instance (a b) : Decidable (PermittedCompatibility a b) := by unfold PermittedCompatibility; infer_instance
instance (a) : Decidable (PermittedStrength a) := by unfold PermittedStrength; infer_instance
instance (a) : Decidable (PermittedNegotiatedVersion a) := by unfold PermittedNegotiatedVersion; infer_instance
instance (a) : Decidable (PermittedLeastVersion a) := by unfold PermittedLeastVersion; infer_instance
instance (a) : Decidable (PermittedInterleaving a) := by unfold PermittedInterleaving; infer_instance
instance (a b) : Decidable (PermittedAlignment a b) := by unfold PermittedAlignment; infer_instance
instance (a) : Decidable (RecommendedReplays a) := by unfold RecommendedReplays; infer_instance
instance (a) : Decidable (RecommendedLeastVersion a) := by unfold RecommendedLeastVersion; infer_instance
instance (a b) (c : _ → Bool) : Decidable (PermittedEndEntity a b c) := by unfold PermittedEndEntity; infer_instance
instance (a b c : List uint16) : Decidable (PermittedAdvertisement a b c) := by
  unfold PermittedAdvertisement; infer_instance
instance (a b) : Decidable (PermittedCertificate a b) := by cases b <;> unfold PermittedCertificate <;> infer_instance
instance (a b) : Decidable (PermittedRequest a b) := by
  rcases b with _ | _ | _ <;> unfold PermittedRequest <;> infer_instance

/-- The messages at the places whose bits are set. -/
def present (x : Bits) : Option MainHandshake := handshake (x.map fun b => if b then .bytes [] else .fail)
def singles (x : Bytes) : List Bytes := x.map ([·])
def vec (k : Nat) (x : Bytes) : Bytes := (bytesBE (n := k) (.ofNat _ x.length)).toList ++ x

example (e : CertificateEntry) : Opaque 1 16777215 := e.data
example (m : NewSessionTicket) := useTicket [m.ticket] m.ticket
example (A : SignatureScheme) (k r K) (M : Bytes) (h : M.length < 2305843009213693952) := A.signVerified k K r M h

def later : List Op := [
  ("PermittedSuite", fun
    | [.bytes s, .int (.ofNat v), .bytes x] => do
      some [bit (PermittedSuite (← vector? 2 s) (.ofNat _ v) (← elements (fixed 2) x))]
    | _ => none),
  ("EncryptedExtensions", fun
    | [.bytes x] => some ((decode EncryptedExtensions.read x).elim [.fail] ([.bytes []] ++ extensions ·))
    | _ => none),
  ("PermittedCertificates", fun
    | [.bits x, .bits [c]] => do some [bit (PermittedCertificates (← present x) c)]
    | _ => none),
  ("CertificateRequest", fun
    | [.bytes x] => some ((decode CertificateRequest.read x).elim [.fail] fun m =>
        [.bytes m.certificate_request_context, bit (PermittedRequestExtensions m)] ++ extensions m.extensions)
    | _ => none),
  ("PermittedRequest", fun
    | [.bits [p]] => some [.bits ([none, some .resumption, some .external].map (PermittedRequest p ·))]
    | _ => none),
  -- The type is the default for `fail`.
  ("Certificate", fun
    | [t, .bytes x] => do
      let m ← match t with
        | .int (.ofNat t) => some (decode (Certificate.read (.ofNat _ t)) x)
        | .fail => some (decode Certificate.read x)
        | _ => none
      some (m.elim [.fail] fun m => [.bytes m.certificate_request_context] ++
        m.certificate_list.flatMap fun e => [.bytes e.data] ++ extensions e.extensions)
    | _ => none),
  -- Whether these are read with n bytes: the three blocks of extensions, the two contexts, the data and the list.
  ("authentication-length", fun
    | [.bits mask, .int (.ofNat n)] =>
      let zeros (n : Nat) : Bytes := .replicate n 0
      let one (_ : Unit) := vec 2 (zeros 2 ++ vec 2 (zeros (n - 4)))
      let all : List (Unit → Bool) := [fun _ => (decode EncryptedExtensions.read (one ())).isSome,
        fun _ => (decode CertificateRequest.read ([0] ++ one ())).isSome,
        fun _ => (decode (CertificateEntry.read .X509) (vec 3 [0] ++ one ())).isSome,
        fun _ => (decode CertificateRequest.read (vec 1 (zeros n) ++ [0, 0])).isSome,
        fun _ => (decode Certificate.read (vec 1 (zeros n) ++ [0, 0, 0])).isSome,
        fun _ => (decode (CertificateEntry.read .X509) (vec 3 (zeros n) ++ [0, 0])).isSome,
        fun _ => (decode Certificate.read ([0] ++ vec 3 (vec 3 (zeros (n - 5)) ++ [0, 0]))).isSome]
      some [.bits (((all.zip mask).filter (·.2)).map (·.1 ()))]
    | _ => none),
  ("PermittedCertificate", fun
    | [.bytes x, r] => do
      let r ← (← optional r).mapM (decode CertificateRequest.read)
      some [bit (PermittedCertificate (← decode Certificate.read x) r)]
    | _ => none),
  ("PermittedCertificateType", fun
    | [.bytes x, .bytes types] => do
      let m ← decode Certificate.read x
      some [.bits (types.map (PermittedCertificateType m ·))]
    | _ => none),
  ("RecommendedChainExtension", fun
    | [.bytes x, .int (.ofNat t)] => do some [bit (RecommendedChainExtension (← decode Certificate.read x) (.ofNat _ t))]
    | _ => none),
  ("PermittedEndEntity", fun
    | [u, .bytes x, .bytes y] => do
      let u : Option Pkix.KeyUsage ← match u with
        | .bits u => (some ⟨·⟩) <$> vector? 9 u
        | .fail => some none
        | _ => none
      let y ← codes y
      some [bit (PermittedEndEntity u (← codes x) (· ∈ y))]
    | _ => none),
  -- Each byte is a name.
  ("RecommendedIssuers", fun
    | [.bytes x, y] => do some [bit (RecommendedIssuers (singles x) ((← optional y).map singles))]
    | _ => none),
  ("PermittedChain", fun
    | [.bytes x, .bytes y] => do
      let (x, y) := (← codes x, ← codes y)
      some [.bits [PermittedChain x y false, PermittedChain x y true]]
    | _ => none),
  -- 0 is MD5, 1 is SHA-1 and 2 is SHA-256.
  ("chain-hashes", fun
    | [.bytes x, .bytes y] => open Rfc8017 in do
      let (x, y) := (← x.mapM ([id_md5, id_sha1, id_sha256][·.toNat]?), ← codes y)
      some [.bits [PermittedChainHashes x, RecommendedChainHashes x, PermittedFallback x y]]
    | _ => none),
  ("EndOfEarlyData", fun | [.bytes x] => some [bit (decode EndOfEarlyData.read x).isSome] | _ => none),
  ("PermittedEndOfEarlyData", fun
    | [.bits x, .bytes e] => do some [bit (PermittedEndOfEarlyData (← present x) (← block e))]
    | _ => none),
  ("resumption-hello", fun
    | [.bytes x, .bytes y] => do
      let (x, y) := (← decode ClientHello.read x, ← decode ClientHello.read y)
      some [.bits [PermittedTicketHello x, RecommendedServerName x y]]
    | _ => none),
  ("earlyDataBytes", fun records => do some [nat (earlyDataBytes (← (← strings records).mapM TLSInnerPlaintext.scan))]),
  ("PermittedResponse", fun
    | [c, v, f] => do
      some [bit (PermittedResponse (← (← optional c).mapM (decode Certificate.read)) (← optional v) (← optional f))]
    | _ => none),
  ("KeyUpdate", fun | [.bytes x] => some [(decode KeyUpdate.read x).elim .fail (nat ·.toNat)] | _ => none),
  ("PermittedUpdateReply", fun
    | [.int (.ofNat r), .int (.ofNat N), .bytes x] => some [bit (PermittedUpdateReply (.ofNat _ r) N x)]
    | _ => none),
  ("PermittedUpdateRequests", fun | [.bytes x] => some [bit (PermittedUpdateRequests x)] | _ => none)]

def records : List Op := [
  ("PermittedInterleaving", fun
    | [.bytes x] => do some [bit (PermittedInterleaving (← elements TLSPlaintext.read x))]
    | _ => none),
  ("PermittedAlignment", fun fragments => do
    let fragments ← strings fragments
    some [bit (PermittedAlignment (← elements Handshake.read fragments.flatten) fragments)]),
  ("responseMessages", fun
    | [] => some [.bits (((List.range 7).filterMap carrier).map (· ∈ responseMessages))]
    | _ => none),
  ("selectedPSK", fun
    | .bytes i :: offered => do some [out (selectedPSK Fips180.SHA256.bytes (← strings offered) (← codes i).head?)]
    | _ => none),
  ("RecommendedReplays", fun accepted => do some [bit (RecommendedReplays ((← strings accepted).map singles))]),
  ("PermittedContentType", fun | [.bytes x, .bytes y] => some [.bits (x.map (PermittedContentType · y))] | _ => none),
  ("alert-constants", fun
    | [] => open AlertLevel AlertDescription in some [.bytes [warning, fatal], .bytes [
        close_notify, unexpected_message, bad_record_mac, record_overflow, handshake_failure,
        bad_certificate, unsupported_certificate, certificate_revoked, certificate_expired,
        certificate_unknown, illegal_parameter, unknown_ca, access_denied, decode_error, decrypt_error,
        protocol_version, insufficient_security, internal_error, inappropriate_fallback, user_canceled,
        missing_extension, unsupported_extension, unrecognized_name, bad_certificate_status_response,
        unknown_psk_identity, certificate_required, general_error, no_application_protocol]]
    | _ => none),
  ("Alert", fun
    | [.bytes x] => some ((decode Alert.read x).elim [.fail] fun a =>
        [.bytes a.encode, nat a.level.toNat, .bits [a.isError, PermittedLevel a, PermittedAlert a]])
    | _ => none),
  ("PermittedAlert", fun | [.bytes x] => some [.bits (x.map fun d => PermittedAlert ⟨.fatal, d⟩)] | _ => none),
  ("PermittedClosure", fun | [.bytes x] => do some [bit (PermittedClosure (← elements Alert.read x))] | _ => none),
  ("PermittedReplays", fun accepted => do some [bit (PermittedReplays (← strings accepted))]),
  ("useTicket", fun
    | [.bytes x, .bytes t] => do
      some [out ((useTicket (← (singles x).mapM (within _ _)) (← within _ _ t)).map (·.flatMap (·.val)))]
    | _ => none),
  ("recordClientHello", fun
    | [.bits [b, a], .int (.ofNat t), .int (.ofNat s), .int (.ofNat e), .bytes x, .bytes k] =>
      some ((recordClientHello b t (s, e) (singles x) k a).elim [.fail] fun (y, l) => [bit y, .bytes l.flatten])
    | _ => none),
  ("validatedSections", fun
    | [.bytes M, .int (.ofNat i)] => some ((validatedSections M (.ofNat _ i)).elim [.fail] fun (x, y) => [.bytes x, .bytes y])
    | _ => none),
  ("RecommendedWindow", fun
    | [.int (.ofNat s), .int (.ofNat e), .int (.ofNat t)] => some [bit (RecommendedWindow (s, e) t)]
    | _ => none),
  ("timely", fun
    | [.int (.ofNat t), .int (.ofNat c), .int (.ofNat e), .int (.ofNat l)] => some [bit (timely t c e l)]
    | _ => none),
  ("PermittedAdvertisement", fun
    | [.bytes x, .bytes y, .bytes z] => do some [bit (PermittedAdvertisement (← codes x) (← codes y) (← codes z))]
    | _ => none),
  -- Each value as a cipher suite, an extension type and a signature scheme.
  ("private-use", fun
    | [.bytes x] => do
      let y ← codes x
      some [.bits ((← elements (fixed 2) x).map privateSuite), .bits (y.map privateExtension), .bits (y.map privateScheme)]
    | _ => none),
  ("privateMode", fun | [.bytes x] => some [.bits (x.map privateMode)] | _ => none),
  ("reservedForCompatibility", fun
    | [.bytes x, .bytes y] => do some [.bits ((← codes y).map (reservedForCompatibility (← codes x)))]
    | _ => none),
  ("marked", fun
    | [] => some ([markedExtensions, markedSchemes].map fun l => .bytes (l.flatMap (bytesBE (n := 2) ·)))
    | _ => none),
  -- A scheme that gives the signature s, or refuses, and accepts the signature that is the key and the message.
  ("signVerified", fun
    | [s, .bytes K, .bytes M] => do
      let s ← optional s
      let A : SignatureScheme := ⟨0, true, Unit, Bytes, Unit, fun _ _ _ _ => some s, fun K M S _ => S = K ++ M⟩
      if h : _ then ends (A.signVerified () K () M h) ([.bytes ·]) else none
    | _ => none),
  ("RecommendedTicketIssue", fun
    | [.bytes x, .int (.ofNat n), .bytes y] => do
      some [bit (RecommendedTicketIssue (← elements NewSessionTicket.read x) n (← elements NewSessionTicket.read y))]
    | _ => none),
  ("fixedVersion", fun | [.bytes x] => do some [bit (← decode TLSCiphertext.read x).fixedVersion] | _ => none),
  ("RecommendedEarlierVersion", fun
    | [.bytes x, .bytes v] => do
      let P ← decode TLSPlaintext.read x
      some [.bits ((← codes v).map (RecommendedEarlierVersion P ·))]
    | _ => none),
  ("earlierVersion", fun
    | [.int (.ofNat v)] => some [(earlierVersion (.ofNat _ v)).elim .fail (nat ·.toNat)]
    | _ => none),
  ("PermittedCompatibility", fun
    | [.bytes m] => do
      let m ← decode ClientHello.read m
      some [.bits [PermittedCompatibility m false, PermittedCompatibility m true]]
    | _ => none),
  ("PermittedStrength", fun | [.int (.ofNat n)] => some [bit (PermittedStrength n)] | _ => none),
  ("least-versions", fun
    | [.bytes x] => do
      let x ← codes x
      some [.bits (x.map (PermittedNegotiatedVersion ·)), .bits (x.map (PermittedLeastVersion ·)),
        .bits (x.map (RecommendedLeastVersion ·))]
    | _ => none)]

def ops : List Op := general ++ requirements ++ further ++ earlier ++ messages ++ later ++ records ++
  family "schedule" (fun H _ => fun
    | .bits mask :: PSK :: shared :: M => do
      some ((schedule H mask (← optional PSK) (← optional shared) (← handshake M)).getD [.fail])
    | _ => none) ++
  family "Transcript-Hash" (fun H _ M => do
    let M ← strings M
    given fun h => [.bytes (transcript H M h), .bytes (Transcript_Hash H M h)]) ++
  family "HKDF-Expand-Label" (fun H _ => fun
    | [.bytes s, .bytes l, .bytes c, .int (.ofNat n)] => do
      let s ← vector? _ s
      let (some l, some c) := (within _ _ l, within _ _ c) | some [.fail]
      given fun h => [.bytes (HKDF_Expand_Label H s l c n h)]
    | _ => none) ++
  family "TLS-Exporter" (fun H _ => fun
    | [.bytes s, .bytes l, c, .int (.ofNat n)] => do
      let (s, l) := (← vector? _ s, ← within _ _ l)
      match ← optional c with
      | some c => given fun h => [.bytes (TLS_Exporter H s l c n h)]
      | none => given fun h => [.bytes (TLS_Exporter H s l (key_length := n) (h := h))]
    | _ => none) ++
  family "ticket-PSK" (fun H _ => fun
    | [.bytes s, .bytes nonce] => do some [.bytes (ticketPSK H (← vector? _ s) (← within _ _ nonce))]
    | _ => none) ++
  family "finished-key" (fun H _ => fun
    | [.bytes s] => do some [.bytes (finished_key H (← vector? _ s))]
    | _ => none) ++
  -- The rows of Table 3 for the client and the server, then the last of Table 2.
  family "traffic-secrets" (fun H _ => fun
    | .int (.ofNat N) :: T => do
      let T ← secrets H T
      some ([.early, .initialHandshake .client, .initialHandshake .server, .application .client N,
        .application .server N].map (.bytes <| T.secret H ·) ++ [.bytes (Base_Key H T (.Post_Handshake [] N))])
    | _ => none) ++
  family "post-handshake-Finished" (fun H _ => fun
    | .int (.ofNat N) :: .bytes s :: .bytes request :: c :: v :: M => do
      let (s, c, v, M) := (← vector? H.L s, ← optional c, ← optional v, ← handshake M)
      let (T, mode) : TrafficSecrets H × Mode := (⟨zero H, fun _ => zero H, fun _ => s⟩, .Post_Handshake request N)
      given fun h => [.bytes (Finished H (verify_data H (Base_Key H T mode) (Handshake_Context M mode) c v h)).encode]
    | _ => none) ++
  family "Finished-verify" (fun H _ => fun
    | .bytes key :: .bytes m :: c :: v :: M => do
      let (key, c, v, M) := (← vector? _ key, ← optional c, ← optional v, ← strings M)
      given fun h => [bit (Finished.verify H key M c v m h)]
    | _ => none) ++
  family "covered" (fun H _ => fun
    | [.int (.ofNat s), .bytes x] => do some [.bytes (covered H (← sender s) (← vector? _ x))]
    | _ => none) ++
  -- n messages, of which the last is the Certificate, and then the key.
  family "CertificateVerify-sign" (fun H _ => fun
    | .int (.ofNat a) :: .int (.ofNat s) :: random :: .int (.ofNat n) :: rest => do
      let some S := scheme a | none
      let M ← strings (rest.take n)
      let (s, c, key, random) := (← sender s, ← M.getLast?, ← S.privateKey (rest.drop n), ← S.random random)
      if h : _ then
        ends (CertificateVerify.sign H S.A s M.dropLast c key random h) fun m =>
          [out do return Handshake.encode ⟨.certificate_verify, ← within _ _ m.encode⟩]
      else some [.fail]
    | _ => none) ++
  family "CertificateVerify-verify" (fun H _ => fun
    | .int (.ofNat a) :: .int (.ofNat s) :: .bytes m :: .int (.ofNat n) :: rest => do
      let some S := scheme a | none
      let M ← strings (rest.take n)
      let (s, c, key) := (← sender s, ← M.getLast?, ← S.publicKey (rest.drop n))
      let some m := Handshake.select .certificate_verify CertificateVerify.read m | some [.fail]
      given fun h => [bit (CertificateVerify.verify H S.A s M.dropLast c key m h)]
    | _ => none)

end Run.Rfc9846
