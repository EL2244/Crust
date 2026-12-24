import Run.Domain
import Run.Rfc5869
import Run.Rfc9420
import Standards.Rfc9605

/-! A cipher suite is given by its value in the registry. -/
namespace Run.Rfc9605
open Standards Standards.Rfc9605 Run.Domain

def vector (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def word (n : Nat) : Reader (BitVec n) := do
  let x ← nat
  if h : _ then pure (.ofNatLT x h) else failure
def baseKey (suite : CipherSuite) : Reader (BaseKey suite) := do
  let x ← bytes
  if h : _ then pure ⟨x, h⟩ else failure

def result {α : Type} (x : Option α) (f : α → List Value) : List Value := x.elim [.fail] f
def one (x : Option Bytes) : List Value := result x fun x => [.bytes x]
def numbers (x : List Nat) : List Value := x.map fun n : Nat => .int n

/-- The suites that RFC 10079 adds. -/
def added : List CipherSuite :=
  open Fips180 Fips197 in [
  { cipher_suite := 0x0006, Hash := SHA512.bytes, AEAD := Compound.toAEAD AES_256 SHA512.bytes 10 },
  { cipher_suite := 0x0007, Hash := SHA512.bytes, AEAD := Compound.toAEAD AES_256 SHA512.bytes 8 },
  { cipher_suite := 0x0008, Hash := SHA512.bytes, AEAD := Compound.toAEAD AES_256 SHA512.bytes 4 }]

def withSuite (name : String) (f : CipherSuite → Reader (List Value)) : Op := op name do
  let id ← word 16
  let some suite := registry id <|> added.find? (·.cipher_suite = id) | failure
  f suite

/-- A store with one KID, its key and its salt. -/
def keyStore (suite : CipherSuite) : Reader (KeyStore suite) := do
  let (KID, key, salt) := (← word 64, ← vector _, ← vector _)
  pure fun k => if k = KID then some (key, salt) else none

/-- The number of keys, and for each its KID, base_key and next CTR. For decryption this is `fail`, and a key
for encryption in its initial state has the empty string. -/
def client (suite : CipherSuite) : Reader (Client suite) := do
  let keys ← (List.range (← nat)).mapM fun _ => do
    let (KID, base_key) := (← word 64, ← baseKey suite)
    match ← value with
    | .int (.ofNat next) => pure (KID, Stored.encryption base_key next)
    | .fail => pure (KID, .decryption base_key)
    | _ => pure (KID, .encryption base_key)
  pure (keys.lookup ·)

/-- Messages in turn, each a KID, metadata and a plaintext. A failure leaves the client as it was. -/
def inTurn {suite : CipherSuite} (c : Client suite) : List Value → List Value
  | .int KID :: .bytes metadata :: .bytes pt :: rest =>
    match c.encrypt (.ofInt 64 KID) metadata pt with
    | some (ct, c) => .bytes ct :: inTurn c rest
    | none => .fail :: inTurn c rest
  | _ => []

/-- SHA-512 as if it admitted only short messages. -/
def short (max : Nat) (h : 128 + 64 < max ∧ max ≤ 2 ^ 125) : Hash :=
  ⟨128, 64, max, fun M _ => Fips180.SHA512.bytes M (by simp only; omega), by omega⟩

/-- The sizes of a hash function, which is not evaluated. -/
def sized : Reader Hash := do
  let (B, L, max) := (← nat, ← nat, ← nat)
  if h : _ then pure ⟨B, L, max, fun _ _ => .replicate L 0, h⟩ else failure

def ops : List Op := Rfc5869.ops ++ [
  op "encode_big_endian" do
    let (x, n) := (← nat, ← nat)
    pure (if h : _ then [.bytes (encode_big_endian x n h)] else [.fail]),
  op "minimum" do pure [.int (minimum (← word 64))],
  op "encode_sframe_header" do pure [.bytes (encode_sframe_header (← word 64) (← word 64))],
  op "parse_ciphertext" do
    pure (result (parse_ciphertext (← bytes)) fun (KID, CTR, header, ct) =>
      [.int KID.toNat, .int CTR.toNat, .bytes header, .bytes ct]),
  op "PermittedHeaders" do pure [truth (PermittedHeaders (← Rfc9420.times do pure (← word 64, ← word 64)))],
  withSuite "PermittedSenders" fun suite => do
    pure [truth (PermittedSenders (← Rfc9420.times do pure (← baseKey suite, ← nat)))],
  withSuite "PermittedMarks" fun suite => do
    pure [truth (PermittedMarks (← Rfc9420.times (baseKey suite)) (← Rfc9420.times (baseKey suite)))],
  withSuite "PermittedCombinations" fun suite => do
    pure [truth (PermittedCombinations (← Rfc9420.times do pure (← baseKey suite, ← word 64, ← word 64)))],
  op "registry" do
    pure (result ((registry (← word 16)).map fun s => [s.cipher_suite.toNat, s.Nh, s.AEAD.Nk, s.AEAD.Nn, s.AEAD.Nt]) numbers),
  withSuite "derive_key_salt" fun suite => do
    let (key, salt) := derive_key_salt suite (← word 64) (← baseKey suite)
    pure [.bytes key, .bytes salt],
  withSuite "encrypt" fun suite => do
    pure (one (encrypt (← keyStore suite) (← word 64) (← word 64) (← bytes) (← bytes))),
  withSuite "decrypt" fun suite => do pure (one (decrypt (← keyStore suite) (← bytes) (← bytes))),
  withSuite "Client.encrypt" fun suite => do
    let c ← client suite
    fun rest => some (inTurn c rest, []),
  withSuite "Client.decrypt" fun suite => do pure (one ((← client suite).decrypt (← bytes) (← bytes))),
  withSuite "AEAD.Encrypt" fun suite => do
    pure (one (Vector.toList <$> suite.AEAD.Encrypt (← vector _) (← vector _) (← bytes) (← bytes))),
  withSuite "AEAD.Decrypt" fun suite => do
    pure (one (suite.AEAD.Decrypt (← vector _) (← vector _) (← bytes) (← bytes))),
  withSuite "derive_subkeys" fun suite => do
    let Nka ← nat
    let (enc_key, auth_key) := Compound.derive_subkeys (Nka := Nka) suite.Hash (← vector _)
    pure [.bytes enc_key, .bytes auth_key],
  op "truncate" do
    let (tag, n) := (← bytes, ← nat)
    pure (if h : _ then [.bytes (Compound.truncate tag n h)] else [.fail]),
  op "split_ct" do
    let (ct, tag_len) := (← bytes, ← nat)
    pure (result (Compound.split_ct ct tag_len) fun (ct, tag) => [.bytes ct, .bytes tag]),
  op "sizes" do
    let (H, Nk, Nn) := (← sized, ← nat, ← nat)
    let A : AEAD := ⟨Nk, Nn, 0, fun _ _ _ _ => none, fun _ _ _ _ => none⟩
    pure (if h : _ then [.int (CipherSuite.mk 0 H A h).Nh] else [.fail]),
  op "Length" do pure [truth (decide (Compound.AES_CTR.Length (← nat)))],
  op "TagLengths" do
    let (H, Nt, aad, ct) := (← sized, ← nat, ← nat, ← nat)
    pure [truth (decide (Compound.TagLengths H Nt aad ct))],
  -- Both directions of CTR mode, from any initial counter.
  op "AES-CTR" do
    let (key, counter, x) := (← vector 16, ← vector 16, ← bytes)
    if h : _ then pure [.bytes (Compound.AES_CTR.Encrypt Fips197.AES_128 key counter x h),
      .bytes (Compound.AES_CTR.Decrypt Fips197.AES_128 key counter x h)] else failure,
  -- The compound AEAD with AES-256 and SHA-512, for messages of fewer than max bytes and any length of tag.
  op "Compound" do
    let (max, Nt) := (← nat, ← nat)
    if h : _ then
      let A := Compound.toAEAD Fips197.AES_256 (short max h) Nt
      let (key, nonce, aad, pt, ct) := (← vector A.Nk, ← vector A.Nn, ← bytes, ← bytes, ← bytes)
      pure (one (Vector.toList <$> A.Encrypt key nonce aad pt) ++ one (A.Decrypt key nonce aad ct))
    else failure,
  withSuite "ratchet" fun suite => do pure [.bytes (ratchet (← baseKey suite)).val],
  op "SenderKeys.KID" do
    let (R, key_generation, ratchet_step) := (← nat, ← nat, ← nat)
    pure (if h : _ then [.int (SenderKeys.KID R key_generation ratchet_step h).toNat] else [.fail]),
  -- A first key, then updates: a string is a new key, and a number is a ratchet.
  withSuite "SenderKeys.Sender" fun suite => do
    let first ← baseKey suite
    let updates ← Rfc9420.times (some <$> baseKey suite <|> (fun _ => none) <$> nat)
    let s := updates.foldl (fun (s : SenderKeys.Sender suite) x => x.elim s.ratchet s.distribute) { base_key := first }
    pure [.bytes s.base_key.val, .int s.key_generation, .int s.ratchet_step],
  withSuite "SenderKeys.FreshKeys" fun suite => do
    pure [truth (SenderKeys.FreshKeys (← Rfc9420.times (baseKey suite)))],
  op "SenderKeys.InWindow" do pure [truth (SenderKeys.InWindow (← nat) (← nat))],
  withSuite "SenderKeys.receive" fun suite => do
    pure (one (Subtype.val <$> SenderKeys.receive (← nat) (← word 64) (← baseKey suite) (← word 64))),
  Rfc9420.withSuite "MLS.base_key" fun K => do
    let some suite := registry (← word 16) | failure
    pure (one (Vector.toList <$> MLS.base_key suite K.C (← vector _))),
  -- Epochs with their keys in the order of introduction. The epochs that remain, and the choice for a KID.
  withSuite "MLS.Epochs" fun suite => do
    let E ← nat
    let introduced ← Rfc9420.times do pure (← nat, ← baseKey suite)
    let epochs := introduced.foldl (fun (t : MLS.Epochs suite) (e, k) => t.introduce E e k) []
    pure (numbers (epochs.map (·.1)) ++ result (epochs.select E (← word 64)) fun (e, k) => [.int e, .bytes k.val]),
  withSuite "MLS.Epochs.key_store" fun suite => do
    let (E, epochs) := (← nat, ← Rfc9420.times do pure (← nat, ← baseKey suite))
    pure (result (MLS.Epochs.key_store epochs E (← word 64)) fun (key, salt) => [.bytes key, .bytes salt]),
  op "MLS.S" do pure [.int (MLS.S (← nat))],
  op "MLS.KID" do
    let (S, E, context, sender_index, epoch) := (← nat, ← nat, ← nat, ← nat, ← nat)
    pure (if h : _ then [.int (MLS.KID S E context sender_index epoch h).toNat] else [.fail]),
  op "MLS.PermittedKID" do pure [truth (MLS.PermittedKID (← nat) (← nat) (← nat) (← nat) (← word 64))],
  withSuite "RecommendedKeys" fun suite => do
    pure [truth (RecommendedKeys (← Rfc9420.times (baseKey suite)) (← Rfc9420.times (baseKey suite)))],
  withSuite "PermittedNonces" fun suite => do
    pure [truth (PermittedNonces (suite := suite) (← Rfc9420.times do pure (← vector _, ← vector _)))],
  op "NoReplay" do pure [truth (NoReplay (← Rfc9420.times (word 64)))],
  op "Reserved" do pure [truth (Reserved (← word 16))],
  op "PrivateUse" do pure [truth (PrivateUse (← word 16))],
  op "SeparateKIDs" do pure [truth (SeparateKIDs (← Rfc9420.times do pure (← word 64, ← nat)))],
  -- Keys added in turn, each with 1 for sending or 0 for receiving. What is stored for a KID.
  withSuite "Client.add" fun suite => do
    let keys ← Rfc9420.times do pure (← nat, ← word 64, ← baseKey suite)
    let c := keys.foldl (fun (c : Client suite) (send, KID, base_key) =>
      if send = 1 then c.add_send_key KID base_key else c.add_recv_key KID base_key) (.create suite)
    pure (result (c (← word 64)) fun
      | .encryption base_key next => [.bytes base_key.val, .int next]
      | .decryption base_key => [.bytes base_key.val])]

end Run.Rfc9605
