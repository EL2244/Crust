import Run.Modes
import Run.Rfc2104
import Standards.Sec1
import Standards.Sp800135

/-! Strings of bits may be given as bits or as bytes, and come out as bytes, the last one filled with zeros. MD5
is given by pairs of a message and its digest, after the other arguments. -/
namespace Run.Sp800135
open Standards Standards.Sp800135 Modes Fips180 Rfc2104

instance (N) : Decidable (IKEv1.PermittedNonce N) := by unfold IKEv1.PermittedNonce; infer_instance
instance (H x) : Decidable (IKEv2.PermittedNonces H x) := by unfold IKEv2.PermittedNonces; infer_instance
instance (x) : Decidable (Rfc2631.PermittedPartyAInfo x) := by unfold Rfc2631.PermittedPartyAInfo; infer_instance
instance (h x) : Decidable (PermittedStrength h x) := by unfold PermittedStrength; infer_instance
instance (x) : Decidable (SNMP.Rfc3414.PermittedPassword x) := by unfold SNMP.Rfc3414.PermittedPassword; infer_instance
instance (H N) : Decidable (IKEv2.PermittedProposal H N) := by unfold IKEv2.PermittedProposal; infer_instance
instance (H a) : Decidable (IKEv2.PermittedIntegrityKey H a) := by unfold IKEv2.PermittedIntegrityKey; infer_instance
instance (x) : Decidable (IKEv2.PermittedSPI x) := by unfold IKEv2.PermittedSPI; infer_instance
instance (x) : Decidable (IKEv2.PermittedRekey x) := by unfold IKEv2.PermittedRekey; infer_instance
instance (x) : Decidable (SSH.PermittedSessions x) := by unfold SSH.PermittedSessions; infer_instance

section
open SSH.Rfc4253 SRTP.Rfc3711 SRTP.Rfc6188 SNMP SNMP.Rfc3414
instance (x n) : Decidable (RecommendedResidue x n) := by unfold RecommendedResidue; infer_instance
instance (n) : Decidable (PermittedSRTCP n) := by unfold PermittedSRTCP; infer_instance
instance (n) : Decidable (RecommendedSRTP n) := by unfold RecommendedSRTP; infer_instance
instance (a b) : Decidable (PermittedUse a b) := by unfold PermittedUse; infer_instance
instance (x) : Decidable (RecommendedSalt x) := by unfold RecommendedSalt; infer_instance
instance (x) : Decidable (PermittedMasterKeys x) := by unfold PermittedMasterKeys; infer_instance
instance (a b) : Decidable (PermittedPRF a b) := by unfold PermittedPRF; infer_instance
instance (a b) : Decidable (RecommendedPRF a b) := by unfold RecommendedPRF; infer_instance
instance (x) : Decidable (PermittedEngineIDs x) := by unfold PermittedEngineIDs; infer_instance
instance (a b) : Decidable (RecommendedPasswords a b) := by unfold RecommendedPasswords; infer_instance
end

def nat : Value → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

def vec (n : Nat) (x : Value) : Option (Vector Bool n) := do vector? n (← bits x)

def octets (n : Nat) : Value → Option (Vector Byte n)
  | .bytes x => vector? n x
  | _ => none

/-- A function small enough for the limits on lengths to be reached: the message as a number, reduced. -/
def small (B L : Nat) (h : 0 < L ∧ L ≤ B ∧ 8 * B + 8 * L < 2 ^ B := by decide) : ApprovedHash :=
  ⟨B, L, fun M _ => bitsMsb (.ofNat _ (natOfBitsMsb (1 :: M) % (2 ^ 24 - 5))), h⟩

def approved (name : String) (f : ApprovedHash → List Value → Option (List Value)) : List Op :=
  [("SHA-1", SHA1), ("SHA-224", SHA224), ("SHA-256", SHA256), ("SHA-384", SHA384), ("SHA-512", SHA512),
    ("small", small 8 3), ("small-6-1", small 6 1), ("small-7-7", small 7 7)].map fun (s, H) => (name ++ "-" ++ s, f H)

def refused {α : Type} (x : Option α) (f : α → List Value) : Option (List Value) := some (x.elim [.fail] f)

def ike : List Op :=
  approved "HMAC" (fun H => fun
    | [K, text] => do
      let (K, text) := (← bits K, ← bits text)
      if h : _ then some [output (Sp800135.HMAC H K text h)] else some [.fail]
    | _ => none) ++
  approved "IKEv1-signature" (fun H => fun
    | [i, r, g] => do
      let (i, r, g) := (← bits i, ← bits r, ← bits g)
      if h : _ then some [output (IKEv1.SKEYID_signature H i r g h)] else some [.fail]
    | _ => none) ++
  approved "IKEv1-encryption" (fun H => fun
    | [i, r, I, R] => do
      let (i, r, I, R) := (← bits i, ← bits r, ← bits I, ← bits R)
      if h : _ then some [output (IKEv1.SKEYID_encryption H i r I R h)] else some [.fail]
    | _ => none) ++
  approved "IKEv1-preshared" (fun H => fun
    | [k, i, r] => do
      let (k, i, r) := (← bits k, ← bits i, ← bits r)
      if h : _ then some [output (IKEv1.SKEYID_preshared H k i r h)] else some [.fail]
    | _ => none) ++
  approved "IKEv1-dae" (fun H => fun
    | [k, g, I, R] => do
      let (k, g, I, R) := (← vec _ k, ← bits g, ← bits I, ← bits R)
      if h : _ then let (d, a, e) := IKEv1.SKEYID_dae H k g I R h; some [output d, output a, output e]
      else some [.fail]
    | _ => none) ++
  approved "IKEv1-KEYMAT" (fun H => fun
    | [k, g, .bytes [p], SPI, i, r, .int (.ofNat n)] => do
      let (k, g, SPI, i, r) := (← vec _ k, ← bits g, ← bits SPI, ← bits i, ← bits r)
      if h : _ then some [output (IKEv1.KEYMAT H k g p SPI i r n h)] else some [.fail]
    | _ => none) ++
  approved "IKEv1-Ka" (fun H => fun
    | [k, .int (.ofNat n)] => do some [output (IKEv1.Ka H (← vec _ k) n)]
    | _ => none) ++
  approved "IKEv1-key" (fun H => fun
    | [k, .int (.ofNat n)] => do some [output (IKEv1.encryption_key H (← vec _ k) n)]
    | _ => none) ++
  approved "IKEv1-Ke" (fun H => fun
    | [N, CKY, .int (.ofNat n)] => do
      let (N, CKY) := (← bits N, ← bits CKY)
      if h : _ then some [output (IKEv1.Ke H N CKY n h)] else some [.fail]
    | _ => none) ++
  approved "IKEv2-nonces" (fun H x => do some [.bits [IKEv2.PermittedNonces H (← x.mapM bits)]]) ++
  approved "IKEv2-proposal" (fun H => fun
    | [N] => do let N ← bits N; some [.bits [IKEv2.PermittedProposal [SHA1, H] N, IKEv2.PermittedProposal [H, SHA1] N]]
    | _ => none) ++
  approved "IKEv2-integrity" (fun H => fun | [a] => do some [.bits [IKEv2.PermittedIntegrityKey H (← nat a)]] | _ => none) ++
  approved "IKEv2-SKEYSEED" (fun H => fun
    | [i, r, g] => do
      let (i, r, g) := (← bits i, ← bits r, ← bits g)
      if h : _ then some [output (IKEv2.SKEYSEED H i r g h)] else some [.fail]
    | _ => none) ++
  approved "IKEv2-prf+" (fun H => fun
    | [K, S, .int (.ofNat n)] => do
      let (K, S) := (← bits K, ← bits S)
      if h : _ ∧ _ then some [output (IKEv2.prf_plus H K S n h.1 h.2)] else some [.fail]
    | _ => none) ++
  approved "IKEv2-keys" (fun H => fun
    | [k, i, r, I, R, .int (.ofNat a), .int (.ofNat e)] => do
      let (k, i, r, I, R) := (← bits k, ← bits i, ← bits r, ← vec _ I, ← vec _ R)
      if h : _ ∧ _ then
        let K := IKEv2.keys H k i r I R a e h.1 h.2
        some [output K.SK_d, output K.SK_ai, output K.SK_ar, output K.SK_ei, output K.SK_er, output K.SK_pi,
          output K.SK_pr]
      else some [.fail]
    | _ => none) ++
  approved "IKEv2-KEYMAT" (fun H => fun
    | [k, g, i, r, .int (.ofNat n)] => do
      let (k, g, i, r) := (← vec _ k, ← bits g, ← bits i, ← bits r)
      if h : _ ∧ _ then some [output (IKEv2.KEYMAT H k g i r n h.1 h.2)] else some [.fail]
    | _ => none) ++
  approved "IKEv2-rekey" (fun H => fun
    | [k, g, i, r] => do
      let (k, g, i, r) := (← vec _ k, ← bits g, ← bits i, ← bits r)
      if h : _ then some [output (IKEv2.SKEYSEED_rekey H k g i r h)] else some [.fail]
    | _ => none)

def ikeParts : List Op := [
  ("IKEv1-nonce", fun | [N] => do some [.bits [IKEv1.PermittedNonce (← bits N)]] | _ => none),
  ("IKEv2-SPI", fun | [x] => do some [.bits [IKEv2.PermittedSPI (← vec _ x)]] | _ => none),
  ("IKEv2-new-secret", fun | [g] => do some [.bits [IKEv2.PermittedRekey (← bits g)]] | _ => none),
  ("IKEv2-secret", fun
    | [.int (.ofNat p), .int (.ofNat x)] => if h : _ then some [.bytes (IKEv2.shared_secret p x h)] else some [.fail]
    | _ => none),
  ("IKEv2-child", fun
    | [.int (.ofNat e), .int (.ofNat a), x] => do
      let x ← bits x
      if h : _ then
        let K := IKEv2.childKeys e a x h
        some [output K.encryption_i, output K.integrity_i, output K.encryption_r, output K.integrity_r]
      else some [.fail]
    | _ => none)]

def md5 (pairs : List Value) : Option (Bytes → Vector Byte 16) := do
  let H ← table 64 16 (2 ^ 64) pairs
  if h : H.L = 16 then some fun M => if hM : _ then (H M hM).cast h else .replicate 16 0 else none

/-- The operations that take a PRF, with their numbers of arguments. -/
def withPRF : List (String × Nat × ({s t : Nat} → TLS.PRF s t → List Value → Option (List Value))) := [
  ("PRF", 4, fun PRF => fun
    | [.bytes secret, .bytes label, .bytes seed, .int (.ofNat n)] =>
      if h : _ then some [.bytes (PRF secret label seed n h)] else some [.fail]
    | _ => none),
  ("master", 3, fun PRF => fun
    | [.bytes pre, c, s] => do
      let (c, s) := (← octets 32 c, ← octets 32 s)
      if h : _ then some [.bytes (TLS.master_secret (@PRF) pre c s h)] else some [.fail]
    | _ => none),
  ("key-block", 4, fun PRF => fun
    | [m, s, c, .int (.ofNat n)] => do
      let (m, s, c) := (← octets 48 m, ← octets 32 s, ← octets 32 c)
      if h : _ then some [.bytes (TLS.key_block (@PRF) m s c n h)] else some [.fail]
    | _ => none),
  ("extended", 2, fun PRF => fun
    | [.bytes pre, .bytes x] =>
      if h : _ then some [.bytes (TLS.extended_master_secret (@PRF) pre x h)] else some [.fail]
    | _ => none)]

def tls : List Op :=
  (withPRF.flatMap fun (name, n, f) =>
    ("TLS10-" ++ name, fun args => do f (@TLS.PRF_10 (← md5 (args.drop n))) (args.take n)) ::
      ("SHA256-" ++ name, f @TLS.PRF_SHA256) :: ("SHA384-" ++ name, f @TLS.PRF_SHA384) ::
      ("SHA512-" ++ name, f @TLS.PRF_SHA512) ::
      family ("TLS12-" ++ name) fun H => f (@TLS.PRF_12 H)) ++
  family "TLS-A" (fun H => fun
    | [.bytes secret, .bytes seed, .int (.ofNat n)] =>
      if h : _ then some ((TLS.A H secret seed n h).toList.map fun (x : Vector Byte _) => .bytes x) else some [.fail]
    | _ => none) ++
  family "TLS-P" (fun H => fun
    | [.bytes secret, .bytes seed, .int (.ofNat n)] =>
      if h : _ then some [.bytes (TLS.P_hash H secret seed n h)] else some [.fail]
    | _ => none) ++
  family "TLS12-session-hash" (fun H => fun
    | [.bytes M] => if h : _ then some [.bytes (TLS.session_hash_12 H M h)] else some [.fail]
    | _ => none) ++ [
  ("TLS10-session-hash", fun
    | .bytes M :: pairs => do if h : _ then some [.bytes (TLS.session_hash_10 (← md5 pairs) M h)] else none
    | _ => none),
  ("TLS-pre-master", fun | [.bytes Z] => some [.bytes (TLS.pre_master_secret Z)] | _ => none),
  ("TLS-pre-master-RSA", fun
    | [v, r] => do some [.bytes (TLS.PreMasterSecret (← octets 2 v) (← octets 46 r))]
    | _ => none),
  ("TLS-halves", fun | [.bytes x] => some [.bytes (TLS.S1 x), .bytes (TLS.S2 x)] | _ => none),
  ("TLS-label", fun
    | [.bytes x] =>
      let label := String.ofList (x.map fun b => .ofNat b.toNat)
      if h : _ then some [.bytes (TLS.ascii label h)] else some [.fail]
    | _ => none),
  ("TLS-partition", fun
    | [.int (.ofNat m), .int (.ofNat e), .int (.ofNat v), .bytes x] =>
      if h : _ then
        let K := TLS.partition m e v x h
        some [.bytes K.client_write_MAC_key, .bytes K.server_write_MAC_key, .bytes K.client_write_key,
          .bytes K.server_write_key, .bytes K.client_write_IV, .bytes K.server_write_IV]
      else some [.fail]
    | _ => none)]

/-- An object identifier is given by its contents octets. -/
def ans : List Op :=
  family "X963" (fun H => fun
    | [.bytes Z, .int (.ofNat n), .bytes info] => refused (Sec1.ANSI_X9_63_KDF H Z n info) fun K => [.bytes K]
    | _ => none) ++
  family "KEK" (fun H => fun
    | .bytes ZZ :: .bytes oid :: .int (.ofNat n) :: A => do
      let A ← match A with | [] => some none | [A] => some <$> octets 64 A | _ => none
      let oid ← X690.readOID oid
      if h : _ then refused (Rfc2631.KEK H ZZ oid A n h) fun K => [.bytes K] else some [.fail]
    | _ => none) ++
  -- The components of OtherInfo after the first are given as their encoding.
  family "KM" (fun H => fun
    | [.bytes ZZ, .bytes oid, .int (.ofNat n), .bytes rest] => do
      let oid ← X690.readOID oid
      let OtherInfo c := do X690.encoding 0x30 ((← (Rfc2631.KeySpecificInfo oid c).encode) ++ rest)
      if h : _ then refused (Rfc2631.KM H ZZ OtherInfo n h) fun K => [.bytes K] else some [.fail]
    | _ => none)

open SSH.Rfc4253 in
def ssh : List Op :=
  family "SSH" (fun F => fun
    | [.bytes K, .bytes H, .bytes [X], .bytes id, .int (.ofNat L)] =>
      if h : _ then some [output (SSH.KEY F K H X id L h)] else some [.fail]
    | _ => none) ++
  family "SSH-key" (fun F => fun
    | [.int K, .bytes H, .bytes [X], .bytes id, .int (.ofNat n)] =>
      if hK : _ then if h : _ then some [.bytes (key F K H X id n hK h)] else some [.fail] else none
    | _ => none) ++
  family "SSH-extend" (fun F => fun
    | [.bytes K, .bytes H, .bytes k, .int (.ofNat n)] =>
      if h : _ then some [.bytes (extend F K H k n h)] else some [.fail]
    | _ => none) ++ [
  ("SSH-letters", fun
    | [] => some [.bytes [IV_client_to_server, IV_server_to_client, encryption_client_to_server,
      encryption_server_to_client, integrity_client_to_server, integrity_server_to_client]]
    | _ => none),
  ("SSH-session-id", fun x =>
    let H := x.filterMap fun | .bytes H => some H | _ => none
    if h : _ then some [.bytes (SSH.session_id H h)] else some [.fail]),
  ("SSH-sessions", fun x => some [.bits [SSH.PermittedSessions (x.filterMap fun | .bytes id => some id | _ => none)]]),
  ("residue", fun | [.int x, .int (.ofNat n)] => some [.bits [RecommendedResidue x n]] | _ => none),
  ("string", fun | [.bytes x] => if h : _ then some [.bytes (string x h)] else none | _ => none),
  ("mpint", fun | [.int x] => if h : _ then some [.bytes (mpint x h)] else none | _ => none)]

/-- An operation for the three lengths of key. -/
def keyed (name : String) (f : (Nk : Nat) → {Nr : Nat} → [Fips197.Combination Nk Nr] → Vector Byte (4 * Nk) →
    List Value → Option (List Value)) : Op := (name, fun
  | .bytes k :: args => (do f 4 (← vector? _ k) args) <|> (do f 6 (← vector? _ k) args) <|> do f 8 (← vector? _ k) args
  | _ => none)

def rate (kdr : Nat) : Option SRTP.Rate := if h : _ then some ⟨kdr, h⟩ else none

def number (w : Nat) (x : Bytes) : BitVec w := .ofNat w (natOfBytesBE x)

def three {a b c : Nat} (k : Vector Bool a × Vector Bool b × Vector Bool c) : List Value :=
  [output k.1, output k.2.1, output k.2.2]

open SRTP Rfc3711 in
def srtp : List Op := [
  keyed "AES" fun Nk _ _ k => fun | [.bytes x] => some [output (AES Nk k (number 128 x))] | _ => none,
  ("DIV", fun
    | [.bytes a, .int (.ofNat x)] => some [.bytes (bytesBE (DIV (number (8 * a.length) a) x))]
    | _ => none),
  ("SRTP-labels", fun _ => some [.bytes labels]),
  ("SRTP-index", fun
    | [.bytes ROC, .bytes SEQ] => some [.bytes (bytesBE (n := 6) (Context.index (number 32 ROC) (number 16 SEQ)))]
    | _ => none),
  ("SRTP-salt", fun
    | [] => some [.bytes (bytesBE (n := 14) (Context.salt none)), .bits [RecommendedSalt none]]
    | [.bytes x] =>
      let x := some (number 112 x); some [.bytes (bytesBE (n := 14) (Context.salt x)), .bits [RecommendedSalt x]]
    | _ => none),
  ("SRTP-rate", fun
    | [] => some [.int (Context.rate none).1]
    | [.int (.ofNat kdr)] => do some [.int (Context.rate (some (← rate kdr))).1]
    | _ => none),
  ("SRTP-defaults", fun _ => some ([Default.key_length, Default.salt_length, Default.n_e, Default.n_a, Default.n_s,
    Default.rate.1].map fun n : Nat => .int n)),
  ("SRTP-authentication", fun | [.int (.ofNat n)] => some [.bits [PermittedSRTCP n, RecommendedSRTP n]] | _ => none),
  ("SRTP-use", fun | [.int (.ofNat a), .int (.ofNat b)] => some [.bits [PermittedUse a b]] | _ => none),
  ("SRTP-master-keys", fun x => some [.bits [PermittedMasterKeys (x.filterMap fun | .bytes k => some k | _ => none)]]),
  ("SRTP-PRF-choice", fun
    | [.int (.ofNat a), .int (.ofNat b)] => some [.bits [Rfc6188.PermittedPRF a b, Rfc6188.RecommendedPRF a b]]
    | _ => none),
  ("SRTP-input", fun
    | [.bytes salt, .int (.ofNat kdr), .bytes index, .bytes [label]] =>
      refused (rate kdr) fun kdr =>
        if h : _ then [.bytes (bytesBE (n := 16) (input (number 112 salt) kdr (number (8 * index.length) index) label h))]
        else [.fail]
    | _ => none),
  keyed "SRTP" fun Nk _ _ k => fun
    | [.bytes salt, .int (.ofNat kdr), .bytes index, .bytes [label], .int (.ofNat L)] =>
      refused (rate kdr) fun kdr =>
        if h : _ then [output (K Nk k (number 112 salt) kdr (number (8 * index.length) index) label L h)] else [.fail]
    | _ => none,
  keyed "SRTP-derive" fun Nk _ _ k => fun
    | [.bytes salt, .int (.ofNat kdr), .bytes index, .bytes [label], .int (.ofNat n)] =>
      refused (rate kdr) fun kdr =>
        if h : _ then [output (derive Nk k (number 112 salt) kdr (number (8 * index.length) index) label n h)]
        else [.fail]
    | _ => none,
  keyed "SRTP-keystream" fun Nk _ _ k => fun
    | [.bytes IV, .int (.ofNat n)] => if h : _ then some [output (keystream Nk k (number 128 IV) n h)] else some [.fail]
    | _ => none,
  keyed "SRTP-PRF" fun Nk _ _ k => fun
    | [.int (.ofNat n), .bytes x] => if h : _ then some [output (PRF Nk k n (number 112 x) h)] else some [.fail]
    | _ => none,
  keyed "SRTP-keys" fun Nk _ _ k => fun
    | [.bytes salt, .int (.ofNat kdr), .bytes index, .int (.ofNat e), .int (.ofNat a), .int (.ofNat s)] => do
      let kdr ← rate kdr
      if h : _ then some (three (SRTP_keys Nk k (number 112 salt) kdr (number 48 index) e a s h)) else some [.fail]
    | _ => none,
  keyed "SRTCP-keys" fun Nk _ _ k => fun
    | [.bytes salt, .int (.ofNat w), .int (.ofNat kdr), .bytes index, .int (.ofNat e), .int (.ofNat a),
        .int (.ofNat s)] => do
      let kdr ← rate kdr
      if h : _ then some (three (SRTCP_keys Nk k (number 112 salt) w kdr (number 31 index) e a s h)) else some [.fail]
    | _ => none]

open SNMP Rfc3414 in
def snmp : List Op :=
  family "SNMP-Ku" (fun H => fun
    | [.bytes p] => if h : _ then some [.bytes (Ku H p h)] else some [.fail]
    | _ => none) ++
  family "SNMP-Kul" (fun H => fun
    | [Ku, .bytes id] => do if h : _ then some [.bytes (Kul H (← octets _ Ku) id h)] else some [.fail]
    | _ => none) ++ [
  ("SNMP-password", fun | [.bytes p] => some [.bits [PermittedPassword p]] | _ => none),
  ("SNMP-passwords", fun | [.bytes a, .bytes p] => some [.bits [RecommendedPasswords a p]] | _ => none),
  ("SNMP-engines", fun x => some [.bits [PermittedEngineIDs (x.filterMap fun | .bytes id => some id | _ => none)]]),
  ("SNMP-derived", fun
    | [.bytes p] => if h : _ then some [.bytes (Derived_password p h)] else some [.fail]
    | _ => none),
  ("SNMP", fun
    | [.bytes p, .bytes id] => if h : _ then some [.bytes (Shared_key p id h)] else some [.fail]
    | _ => none),
  ("TPM", fun
    | [a, e, o] => do
      let (a, e, o) := (← bits a, ← bits e, ← bits o)
      if h : _ then some [output (TPM.SKEY a e o h)] else none
    | _ => none)]

/-- The last three blocks of each output, for outputs too long to print. -/
def ending : Op → Op := fun (name, f) => (name ++ "-end", fun args => (f args).map (·.map fun
  | .bytes x => .bytes (x.drop (x.length - 48))
  | x => x))

def staticStatic : Op := ("static-static", fun x => do
  some [.bits [Rfc2631.PermittedPartyAInfo (← x.mapM fun | .fail => some none | y => some <$> octets 64 y)]])

/-- The permitted hash functions, by the lengths of their outputs. Equality of functions cannot be computed, so each
comes with its proof, and a function of other sizes is shown to be refused. -/
def permitted : List Op := [
  ("IKE-hashes", fun _ => some (([⟨SHA1, by simp [IKE.PermittedHash]⟩, ⟨SHA224, by simp [IKE.PermittedHash]⟩,
    ⟨SHA256, by simp [IKE.PermittedHash]⟩, ⟨SHA384, by simp [IKE.PermittedHash]⟩,
    ⟨SHA512, by simp [IKE.PermittedHash]⟩] : List {H // IKE.PermittedHash H}).map (.int ·.1.L))),
  ("hashes", fun _ => some (([⟨SHA1.bytes, by simp [PermittedHash]⟩, ⟨SHA224.bytes, by simp [PermittedHash]⟩,
    ⟨SHA256.bytes, by simp [PermittedHash]⟩, ⟨SHA384.bytes, by simp [PermittedHash]⟩,
    ⟨SHA512.bytes, by simp [PermittedHash]⟩] : List {H // PermittedHash H}).map (.int ·.1.L))),
  ("TLS-hashes", fun _ => some (([⟨SHA256.bytes, by simp [TLS.PermittedHash]⟩,
    ⟨SHA384.bytes, by simp [TLS.PermittedHash]⟩,
    ⟨SHA512.bytes, by simp [TLS.PermittedHash]⟩] : List {H // TLS.PermittedHash H}).map (.int ·.1.L))),
  ("SNMP-hashes", fun _ => some (([⟨SHA1.bytes, rfl⟩] : List {H // SNMP.PermittedHash H}).map (.int ·.1.L))),
  ("strength", fun | h :: x => do some [.bits [PermittedStrength (← nat h) (← x.mapM nat)]] | _ => none)]

example : ¬IKE.PermittedHash (small 8 3) := fun h =>
  absurd (List.mem_map_of_mem (f := fun H => (H.B, H.L)) h) (by decide)
example : ¬PermittedHash SHA512_256.bytes := fun h =>
  absurd (List.mem_map_of_mem (f := fun H => (H.B, H.L)) h) (by decide)
example : ¬TLS.PermittedHash SHA224.bytes := fun h => absurd (List.mem_map_of_mem (f := (·.L)) h) (by decide)
example : ¬SNMP.PermittedHash SHA256.bytes := fun h => absurd (congrArg (·.L) h) (by decide)

def ops : List Op := staticStatic :: permitted ++ ike ++ ikeParts ++ tls ++ ans ++ ssh ++ srtp ++ srtp.map ending ++ snmp

end Run.Sp800135
