import Run.Rfc9846
import Standards.Rfc9001

namespace Run.Rfc9001
open Standards Standards.Rfc9846 Standards.Rfc9001 Run.Rfc9846

def suite (value : Nat) : Option Suite := if value = 0 then initialSuite else suites.find? (natOfBytesBE ·.VALUE = value)

/-- The largest key for header protection and the smallest limits on lengths that a suite may have. -/
def smallAEAD : Rfc5116.AEAD :=
  { short with P_MAX := 2 ^ 16, A_MAX := 2 ^ 16, C_MAX := 2 ^ 16, sizes := by decide, le_C_MAX := fun _ => id,
               C_LEN p := p, le_C_LEN := by omega,
               encrypt _ _ P _ _ := first _ P, decrypt _ _ _ C _ := some C, eq_C_MAX := ⟨_, Nat.le_refl _, rfl⟩ }
instance : SuiteAEAD smallAEAD := ⟨by decide, by simp [smallAEAD, short], by decide⟩
def extreme : Suite := ⟨⟨smallAEAD, Fips180.SHA256.bytes, #v[0, 0]⟩, ⟨255, 0, fun _ _ => .replicate 5 0, by decide⟩, by decide⟩

instance (a) : Decidable (PermittedVersions a) := by unfold PermittedVersions; infer_instance
instance (a) : Decidable (PermittedMaxEarlyDataSize a) := by unfold PermittedMaxEarlyDataSize; infer_instance
instance (a) : Decidable (PermittedKeyOrder a) := by unfold PermittedKeyOrder; infer_instance
instance (a b) : Decidable (PermittedTransportParameters a b) := by unfold PermittedTransportParameters; infer_instance
instance (a) : Decidable (PermittedSessionId a) := by unfold PermittedSessionId; infer_instance
instance (a) : Decidable (PermittedMessage a) := by unfold PermittedMessage; infer_instance
instance (a) : Decidable (PermittedApplicationData a) := by unfold PermittedApplicationData; infer_instance
instance (a b) : Decidable (PermittedCrypto a b) := by unfold PermittedCrypto; infer_instance
instance (a b c) : Decidable (PermittedPreviousLevel a b c) := by unfold PermittedPreviousLevel; infer_instance
instance (a) : Decidable (PermittedPostHandshake a) := by unfold PermittedPostHandshake; infer_instance
instance (a b) : Decidable (Permitted0RTT a b) := by unfold Permitted0RTT; infer_instance
instance (a) : Decidable (PermittedCipherSuite a) := by unfold PermittedCipherSuite; infer_instance
instance (a b c d e) : Decidable (PermittedUpdate a b c d e) := by unfold PermittedUpdate; infer_instance
instance (a b) : Decidable (PermittedAcknowledgment a b) := by unfold PermittedAcknowledgment; infer_instance
instance (a b) : Decidable (PermittedALPN a b) := by unfold PermittedALPN; infer_instance
instance (a) (b : Bytes → Bool) : Decidable (PermittedProtocol a b) := by unfold PermittedProtocol; infer_instance
instance (a b) : Decidable (PermittedKeyPhase a b) := by unfold PermittedKeyPhase; infer_instance
instance (a b) : Decidable (RecommendedSending a b) := by unfold RecommendedSending; infer_instance
instance (a b) : (s : Sender) → Decidable (PermittedSending a b s)
  | .client | .server => by unfold PermittedSending; infer_instance
instance (a b c) : (s : Sender) → Decidable (PermittedReceiving a b c s)
  | .client | .server => by unfold PermittedReceiving; infer_instance

/-- The keys in the order of their definition. An operation on keys gives one bit for each. -/
def allKeys : List Keys := [.Initial, .zeroRTT, .Handshake, .oneRTT, .Retry]
def each (p : Keys → Bool) : List Value := [.bits (allKeys.map p)]
def numbers (x : Bytes) : List PacketNumber := x.map (·.setWidth 62)

def usage : List Op := [
  ("PermittedApplicationData", fun | [] => some (each (PermittedApplicationData ·)) | _ => none),
  -- For each type of packet, the places of its keys and of its space.
  ("table1", fun
    | [] => some ([.Initial, .zeroRTT, .Handshake, .Retry, .VersionNegotiation, .ShortHeader].flatMap fun t =>
        [(table1 t).1.elim .fail (nat <| allKeys.idxOf ·),
          (table1 t).2.elim .fail fun | .Initial => nat 0 | .Handshake => nat 1 | .ApplicationData => nat 2])
    | _ => none),
  ("PermittedCrypto", fun | [.int (.ofNat t)] => some (each (PermittedCrypto · (.ofNat _ t))) | _ => none),
  ("PermittedPreviousLevel", fun
    | [.int (.ofNat r), .int (.ofNat o), .int (.ofNat l)] => some [bit (PermittedPreviousLevel r o l)]
    | _ => none),
  ("PermittedPostHandshake", fun
    | [.bytes x] => some [.bits (x.map fun t => PermittedPostHandshake ⟨t, [], by decide⟩)]
    | _ => none),
  ("Permitted0RTT", fun
    | [.bytes x, .bits [r]] => do some [bit (indicates0RTT (← block x)), bit (Permitted0RTT (← block x) r)]
    | _ => none),
  ("alert-codes", fun
    | [] => some ([CONNECTION_CLOSE, handshake_failure, unexpected_message, no_application_protocol,
        missing_extension].map nat)
    | _ => none),
  ("PermittedCipherSuite", fun | [.bytes x] => do some [bit (PermittedCipherSuite (← vector? _ x))] | _ => none),
  ("trafficSecret", fun
    | .int (.ofNat s) :: args => do
      let (s, T) := (← sender s, ← secrets Fips180.SHA256.bytes args)
      some (allKeys.map fun k => out ((trafficSecret T k s).map (·.toList)))
    | _ => none),
  ("PermittedKeyPhase", fun | [.bytes x, .int (.ofNat n)] => some [.bits (x.map (PermittedKeyPhase · n))] | _ => none),
  ("PermittedSending", fun
    | [.int (.ofNat s), .bits [i]] => do let s ← sender s; some (each (PermittedSending · i s))
    | _ => none),
  ("RecommendedSending", fun | [.bits [r]] => some (each (RecommendedSending · r)) | _ => none),
  ("PermittedReceiving", fun
    | [.int (.ofNat s), .bits [r, c]] => do let s ← sender s; some (each (PermittedReceiving · r c s))
    | _ => none),
  ("PermittedUpdate", fun
    | [.bits [c], .int (.ofNat n), .bytes x, .bytes y] => some (each (PermittedUpdate · c n (numbers x) (numbers y)))
    | _ => none),
  ("reached", fun | [.int (.ofNat n), .bytes x] => some [bit (reached (.ofNat _ n) (numbers x))] | _ => none),
  ("PermittedAcknowledgment", fun
    | [.int (.ofNat n), .bytes x] => some [bit (PermittedAcknowledgment n (x.map (·.toNat)))]
    | _ => none),
  -- 0, 1 or 2 for the previous, the current or the next keys, 3 for none.
  ("readKeys", fun
    | [.int (.ofNat n), .bits [k], .int (.ofNat pn), .bytes x] =>
      given fun h => [(readKeys n k (.ofNat _ pn) (numbers x) h).elim (nat 3) fun
        | .previous => nat 0 | .current => nat 1 | .next => nat 2]
    | _ => none),
  ("PermittedALPN", fun | [.bytes x, .bits [o]] => do some [bit (PermittedALPN (← block x) o)] | _ => none),
  -- One protocol is compatible.
  ("PermittedProtocol", fun
    | [selected, .bytes x] => do some [bit (PermittedProtocol (← optional selected) (· = x))]
    | _ => none)]

def ops : List Op := usage ++ [
  ("PermittedVersions", fun | [.bytes x] => do some [bit (PermittedVersions (← codes x))] | _ => none),
  ("PermittedMaxEarlyDataSize", fun | [.int (.ofNat n)] => some [bit (PermittedMaxEarlyDataSize (.ofNat _ n))] | _ => none),
  ("error-codes", fun | [.bytes x] => some (x.map (nat <| cryptoError ·) ++ [nat KEY_UPDATE_ERROR]) | _ => none),
  -- The packet numbers, and the numbers of key updates.
  ("PermittedKeyOrder", fun
    | [.bytes x, .bytes y] => some [bit (PermittedKeyOrder ((x.map (·.setWidth 62)).zip (y.map (·.toNat))))]
    | _ => none),
  ("PermittedTransportParameters", fun
    | [.bytes x, .bits [q]] => do some [bit (PermittedTransportParameters (← block x) q)]
    | _ => none),
  ("PermittedSessionId", fun | [.bytes m] => do some [bit (PermittedSessionId (← decode ClientHello.read m))] | _ => none),
  -- Each byte as the type of a message.
  ("PermittedMessage", fun | [.bytes x] => some [.bits (x.map fun t => PermittedMessage ⟨t, [], by decide⟩)] | _ => none),
  ("initialConnectionID", fun
    | [.bytes first, retry] => do
      some [.bytes (initialConnectionID (← within _ _ first) (← (← optional retry).mapM (within _ _)))]
    | _ => none),
  ("higher-limits", fun
    | [.int (.ofNat s), .int (.ofNat n)] =>
      some [.bits [higherConfidentialityGCM s n, higherIntegrityGCM s n, higherLimitCCM s n]]
    | _ => none),
  ("keys", fun
    | [.int (.ofNat s), .bytes x] => do
      let some S := suite s | some [.fail]
      let x ← vector? _ x
      some [.bytes (key S x), .bytes (iv S x), .bytes (hp S x)]
    | _ => none),
  ("initial", fun
    | [.bytes cid] => some ((within _ _ cid).elim [.fail] fun cid =>
        let s := initial_secret cid
        [.bytes s, .bytes (client_initial_secret s), .bytes (server_initial_secret s)])
    | _ => none),
  ("initial-secrets", fun
    | [.bytes cid] => do
      let s := initial_secret (← within _ _ cid)
      some [.bytes (client_initial_secret s), .bytes (server_initial_secret s)]
    | _ => none),
  ("update", fun
    | [.int (.ofNat s), .bytes x, .int (.ofNat n)] => do
      let S ← suite s
      some [.bytes (secret S.HASH (← vector? _ x) n), bit (keyPhase n)]
    | _ => none),
  ("updated-protect", fun
    | [.int (.ofNat s), .bytes x, .int (.ofNat n), .int (.ofNat pn), .bytes header, .bytes payload,
        .int (.ofNat offset)] => do
      let S ← suite s
      let (k, iv, hp) := keys S (← vector? _ x) n
      given fun h => [.bytes (Standards.Rfc9001.protect S k iv hp (.ofNat _ pn) header payload offset h)]
    | _ => none),
  ("nonce", fun
    | [.int (.ofNat s), .bytes iv, .int (.ofNat pn)] => do
      let S ← suite s
      if h : _ then some [.bytes (Standards.Rfc9001.nonce S (← vector? _ iv) (.ofNatLT pn h))] else some [.fail]
    | _ => none),
  ("mask", fun
    | [.int (.ofNat s), .bytes k, .bytes x] => do
      let S ← suite s
      some [.bytes (S.HP.header_protection (← vector? _ k) (← vector? _ x))]
    | _ => none),
  ("sample", fun
    | [.bytes packet, .int (.ofNat offset), .int (.ofNat n)] => do
      let packet ← vector? packet.length packet
      given fun h => [.bytes (sample packet offset n h)]
    | _ => none),
  ("pn-offset", fun
    | [.bytes cid] => some [nat (pn_offset.short cid)]
    | [.bytes d, .bytes s, .bytes l] => some [nat (pn_offset.long d s l none)]
    | [.bytes d, .bytes s, .bytes l, .bytes tl, .bytes t] => some [nat (pn_offset.long d s l (some (tl, t)))]
    | _ => none),
  ("DecodePacketNumber", fun
    | [.int (.ofNat e), .int (.ofNat t), .int (.ofNat n)] => some [nat (DecodePacketNumber e t n)]
    | _ => none),
  ("protect", fun
    | [.int (.ofNat s), .bytes k, .bytes iv, .bytes hp, .int (.ofNat pn), .bytes header, .bytes payload,
        .int (.ofNat offset)] => do
      let S ← suite s
      let (k, iv, hp) := (← vector? _ k, ← vector? _ iv, ← vector? _ hp)
      given fun h => [.bytes (Standards.Rfc9001.protect S k iv hp (.ofNat _ pn) header payload offset h)]
    | _ => none),
  ("unprotect", fun
    | [.int (.ofNat s), .bytes k, .bytes iv, .bytes hp, .int (.ofNat e), .bytes packet, .int (.ofNat offset)] => do
      let S ← suite s
      some ((unprotect S (← vector? _ k) (← vector? _ iv) (← vector? _ hp) e packet offset).elim [.fail]
        fun (pn, header, payload) => [nat pn.toNat, .bytes header, .bytes payload])
    | _ => none),
  ("retry-constants", fun
    | [] => some [.bytes retryKey, .bytes retryNonce, .bytes (key initialSuite retrySecret),
        .bytes (iv initialSuite retrySecret)]
    | _ => none),
  ("retry-tag", fun
    | [.bytes cid, .bytes x] => do
      let cid ← within _ _ cid
      given fun h => [.bytes (retryPseudoPacket cid x), .bytes (retryIntegrityTag cid x h)]
    | _ => none),
  ("retry-valid", fun
    | [.bytes cid, .bytes x] => do
      let cid ← within _ _ cid
      given fun h => [bit (validRetry cid x h)]
    | _ => none),
  -- Whether a short header of one byte and a packet number, a payload and a Retry packet of n bytes are admitted.
  ("lengths", fun
    | [.int (.ofNat n)] =>
      let (S, x, cid) : Suite × Bytes × ConnectionID := (CHACHA20_POLY1305, .replicate n 0, ⟨[], by decide⟩)
      let (k, iv, hp) := (Vector.replicate _ (0 : Byte), Vector.replicate _ (0 : Byte), Vector.replicate _ (0 : Byte))
      some [if h : _ then nat (Standards.Rfc9001.protect S k iv hp 0 [0, 0] x 1 h).size else .fail,
        if h : _ then nat (encrypt S k iv 0 [0, 0] x h).size else .fail,
        if h : _ then nat (retryIntegrityTag cid x h).size else .fail,
        if h : _ then bit (validRetry cid x h) else .fail]
    | _ => none),
  ("limits", fun
    | [.int (.ofNat n)] =>
      some [.bits [confidentialityGCM n, confidentialityCCM n, integrityGCM n, integrityChaCha20 n, integrityCCM n]]
    | _ => none)]

end Run.Rfc9001
