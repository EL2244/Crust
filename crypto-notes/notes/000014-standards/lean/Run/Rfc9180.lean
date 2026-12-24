import Run.Domain
import Standards.Rfc9180

/-! Algorithms are given by their identifiers, and keys in serialized form. The random input is `ikmE`, or `fail`.
An input that is absent in a mode is the empty string. -/
namespace Run.Rfc9180
open Standards Standards.Rfc9180 Run.Domain

def vector (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def rbg (n : Nat) : Reader (RBG n) := do
  match ← value with
  | .bytes x => some <$> vector? n x
  | _ => pure none

/-- A KEM, how its random input is read, how a private key is read and shown without its serialization, and the
optional functions that are found for it. -/
structure Kem where
  D : DHKEM
  random : Reader D.Random
  key : Reader D.PrivateKey
  showKey : D.PrivateKey → Value
  [auth : D.toKEM.Auth]
  [keys : D.toKEM.PrivateKeys]

attribute [instance] Kem.auth Kem.keys

def kems : List Kem := [
  .mk DHKEM_P256 (rbg _) nat (.int ∘ .ofNat), .mk DHKEM_P384 (rbg _) nat (.int ∘ .ofNat),
  .mk DHKEM_P521 (rbg _) nat (.int ∘ .ofNat), .mk DHKEM_X25519 (rbg _) (vector _) (.bytes ·),
  .mk DHKEM_X448 (rbg _) (vector _) (.bytes ·)]
def kdfs : List KDF := [HKDF_SHA256, HKDF_SHA384, HKDF_SHA512]
def aeads : List AEAD := [AES_128_GCM, AES_256_GCM, ChaCha20Poly1305, ExportOnly]

/-- For the checks of lengths, the identifier 0 is followed by the sizes of an algorithm that computes nothing. -/
def kdf : Reader KDF := do
  let id + 1 ← nat | do
    let (Nh, max_salt, max_ikm, max_info, max_L) := (← nat, ← nat, ← nat, ← nat, ← nat)
    if h : _ then pure ⟨0, Nh, max_salt, max_ikm, max_info, max_L, fun _ _ _ => .replicate _ 0,
      fun _ _ _ _ => .replicate _ 0, h⟩ else failure
  kdfs.find? (·.kdf_id.toNat = id + 1)
def aead : Reader AEAD := do
  let id + 1 ← nat | pure ⟨0, ← nat, ← nat, 0, fun _ _ _ _ => none, fun _ _ _ _ => none⟩
  aeads.find? (·.aead_id.toNat = id + 1)

def withKem (name : String) (f : Kem → Reader (List Value)) : Op := op name do
  let id ← nat
  match kems.find? (·.D.kem_id.toNat = id) with
  | some k => f k
  | none => failure

def withSuite (name : String)
    (f : (C : Ciphersuite) → [C.KEM.Auth] → [C.KEM.PrivateKeys] → Reader C.KEM.EncapRandom → Reader (List Value)) : Op :=
  withKem name fun k => do
    let (K, A) := (← kdf, ← aead)
    if h : _ then f ⟨k.D.toKEM, K, A, h⟩ k.random else failure

def result {α : Type} (x : Option α) (f : α → List Value) : List Value := x.elim [.fail] f
def one {n : Nat} (x : Option (Vector Byte n)) : List Value := result x fun x => [.bytes x]
def two {m n : Nat} (x : Option (Vector Byte m × Vector Byte n)) : List Value :=
  result x fun (a, b) => [.bytes a, .bytes b]

/-- A public key or an encapsulated key of another length is refused. -/
def publicKey (K : KEM) : Reader (Option K.PublicKey) := do
  pure ((vector? _ (← bytes)).bind K.DeserializePublicKey)
def privateKey (K : KEM) [K.PrivateKeys] : Reader (Option K.PrivateKey) := do
  pure ((vector? _ (← bytes)).bind DeserializePrivateKey)
def encapsulated (K : KEM) : Reader (Option (Vector Byte K.Nenc)) := vector? _ <$> bytes

section
variable (C : Ciphersuite) [C.KEM.Auth] [C.KEM.PrivateKeys]

/-- The mode, pkR, info, psk, psk_id, skS and the random input. -/
def setupS (random : Reader C.KEM.EncapRandom) : Reader (SetupS C) := do
  let (mode, pkR, info, psk, psk_id) := (← nat, ← publicKey _, ← bytes, ← bytes, ← bytes)
  let (skS, r) := (← privateKey _, ← random)
  if h : Lengths C info psk psk_id ∧ Lengths C info [] [] then
    pure do
      match mode with
      | 0 => SetupBaseS C (← pkR) info r h.2
      | 1 => SetupPSKS C (← pkR) info psk psk_id r h.1
      | 2 => SetupAuthS C (← pkR) info (← skS) r h.2
      | _ => SetupAuthPSKS C (← pkR) info psk psk_id (← skS) r h.1
  else failure

/-- The mode, enc, skR, info, psk, psk_id and pkS. -/
def setupR : Reader (SetupR C) := do
  let (mode, enc, skR, info) := (← nat, ← encapsulated _, ← privateKey _, ← bytes)
  let (psk, psk_id, pkS) := (← bytes, ← bytes, ← publicKey _)
  if h : Lengths C info psk psk_id ∧ Lengths C info [] [] then
    pure do
      match mode with
      | 0 => SetupBaseR C (← enc) (← skR) info h.2
      | 1 => SetupPSKR C (← enc) (← skR) info psk psk_id h.1
      | 2 => SetupAuthR C (← enc) (← skR) info (← pkS) h.2
      | _ => SetupAuthPSKR C (← enc) (← skR) info psk psk_id (← pkS) h.1
  else failure

end

/-- key, base_nonce, seq and exporter_secret. -/
def context (C : Ciphersuite) (ROLE : Role) : Reader (Context C ROLE) := do
  let (key, base_nonce, seq, exporter_secret) := (← vector _, ← vector _, ← nat, ← vector _)
  if h : _ then pure ⟨key, base_nonce, ⟨seq, h⟩, exporter_secret⟩ else failure

def showContext {C : Ciphersuite} {ROLE : Role} (x : Context C ROLE) : List Value :=
  [.bytes x.key, .bytes x.base_nonce, .int x.seq, .bytes x.exporter_secret]

/-- All remaining arguments, in pairs. -/
def pairs : Reader (List (Bytes × Bytes)) := do
  let rec go : List Value → Option (List (Bytes × Bytes))
    | .bytes a :: .bytes b :: rest => ((a, b) :: ·) <$> go rest
    | [] => some []
    | _ => none
  fun args => (·, []) <$> go args

/-- Messages in turn on one context, which a failure leaves as it was. -/
def inTurn {σ : Type} (f : σ → Bytes → Bytes → Option (Bytes × σ)) (s : σ) : List (Bytes × Bytes) → List Value
  | [] => []
  | (a, b) :: rest => match f s a b with
    | some (x, s) => .bytes x :: inTurn f s rest
    | none => .fail :: inTurn f s rest

/-- An operation on any curve over a prime field. -/
def onCurve (name : String) (f : (p : Nat) → [NeZero p] → Domain (.prime p) → Reader (List Value)) : Op := op name do
  let ⟨Fq.prime p, T⟩ ← domain | failure
  f p T

/-- All remaining arguments. -/
def rest : Reader (List Bytes) := fun args => do
  pure (← args.mapM fun | .bytes x => some x | _ => none, [])

instance (x) : Decidable (PermittedPSK x) := by unfold PermittedPSK; infer_instance
instance (C x) : Decidable (RecommendedPSK C x) := by unfold RecommendedPSK; infer_instance
instance (x) : Decidable (RecommendedLength x) := by unfold RecommendedLength; infer_instance
instance (K : KEM) (x) : Decidable (K.RecommendedIkm x) := by unfold KEM.RecommendedIkm; infer_instance
instance (x y) : Decidable (RecommendedSingleShot x y) := by unfold RecommendedSingleShot; infer_instance
instance (x) : Decidable (PermittedIkms x) := by unfold PermittedIkms; infer_instance
instance (x) : Decidable (PermittedRandomness DHKEM_X25519.toKEM x) :=
  inferInstanceAs (Decidable (List.Nodup (α := Option (Vector Byte 32)) x))
instance (x y) : Decidable (PermittedMode x y) := by unfold PermittedMode; infer_instance
instance (x y) : Decidable (RecommendedInfo x y) := by unfold RecommendedInfo; infer_instance
instance (x) : Decidable (RecommendedAuxiliary x) := by unfold RecommendedAuxiliary; infer_instance
instance (x y) : Decidable (PermittedOrder x y) := by unfold PermittedOrder; infer_instance
instance (x y) : Decidable (RecommendedAad x y) := by unfold RecommendedAad; infer_instance
instance (x y z) : Decidable (RecommendedLevels x y z) := by unfold RecommendedLevels; infer_instance

def ops : List Op := [
  op "I2OSP" do
    let (n, w) := (← nat, ← nat)
    pure (if h : _ then [.bytes (I2OSP n w h)] else [.fail]),
  op "modes" do pure [.bytes [mode_base, mode_psk, mode_auth, mode_auth_psk], .bytes default_psk, .bytes default_psk_id],
  withKem "kem" fun k =>
    let K := k.D.toKEM
    pure (.bytes (KEM.suite_id K.kem_id) :: [K.Nsecret, K.Nenc, K.Npk, K.Nsk, k.D.Ndh, K.max_ikm].map fun n : Nat => .int n),
  op "kdf" do
    let K ← kdf
    pure ([K.Nh, K.max_salt, K.max_ikm, K.max_info, K.max_L].map fun n : Nat => .int n),
  op "aead" do
    let A ← aead
    pure ([A.Nk, A.Nn, A.Nt].map fun n : Nat => .int n),
  op "LabeledExtract" do
    let (K, suite_id, salt, label, ikm) := (← kdf, ← bytes, ← bytes, ← bytes, ← bytes)
    pure (if h : _ then [.bytes (LabeledExtract K suite_id salt label ikm h)] else [.fail]),
  op "LabeledExpand" do
    let K ← kdf
    let (suite_id, prk, label, info, L) := (← bytes, ← vector _, ← bytes, ← bytes, ← nat)
    pure (if h : _ then [.bytes (LabeledExpand K suite_id prk label info L h)] else [.fail]),
  -- The private key as it is derived, and the public key.
  withKem "DeriveKeyPair" fun k => do
    let ikm ← bytes
    if h : _ then pure (result (k.D.toKEM.DeriveKeyPair ikm h) fun (sk, pk) =>
      [k.showKey sk, .bytes (k.D.toKEM.SerializePublicKey pk)]) else failure,
  withKem "GenerateKeyPair" fun k => do
    pure (result (k.D.toKEM.GenerateKeyPair (← k.random)) fun (sk, pk) =>
      [.bytes (SerializePrivateKey (K := k.D.toKEM) sk), .bytes (k.D.toKEM.SerializePublicKey pk)]),
  withKem "SerializePrivateKey" fun k => do pure [.bytes (SerializePrivateKey (K := k.D.toKEM) (← k.key))],
  withKem "DeserializePrivateKey" fun k => do pure (result (← privateKey k.D.toKEM) fun sk => [k.showKey sk]),
  withKem "pk" fun k => do pure (one (k.D.toKEM.SerializePublicKey <$> k.D.toKEM.pk (← k.key))),
  withKem "DH" fun k => do
    let (sk, pk) := (← k.key, ← publicKey k.D.toKEM)
    pure (one (pk.bind (k.D.DH sk))),
  withKem "ExtractAndExpand" fun k => do
    let (dh, kem_context) := (← bytes, ← bytes)
    pure (if h : _ then [.bytes (k.D.ExtractAndExpand dh kem_context h)] else [.fail]),
  withKem "Encap" fun k => do
    let (pkR, r) := (← publicKey k.D.toKEM, ← k.random)
    pure (two do k.D.toKEM.Encap (← pkR) r),
  withKem "Decap" fun k => do
    let (enc, skR) := (← encapsulated k.D.toKEM, ← k.key)
    pure (one do k.D.toKEM.Decap (← enc) skR),
  withKem "AuthEncap" fun k => do
    let (pkR, skS, r) := (← publicKey k.D.toKEM, ← k.key, ← k.random)
    pure (two do AuthEncap (K := k.D.toKEM) (← pkR) skS r),
  withKem "AuthDecap" fun k => do
    let (enc, skR, pkS) := (← encapsulated k.D.toKEM, ← k.key, ← publicKey k.D.toKEM)
    pure (one do AuthDecap (K := k.D.toKEM) (← enc) skR (← pkS)),
  withSuite "suite_id" fun C _ _ _ => pure [.bytes C.suite_id],
  op "VerifyPSKInputs" do
    let (mode, psk, psk_id) := (← nat, ← bytes, ← bytes)
    pure (result (VerifyPSKInputs (.ofNat 8 mode) psk psk_id) fun _ => []),
  withSuite "KeySchedule" fun C _ _ _ => do
    let (mode, shared_secret, info, psk, psk_id) := (← nat, ← vector _, ← bytes, ← bytes, ← bytes)
    if h : _ then pure (result (KeySchedule C .S (.ofNat 8 mode) shared_secret info psk psk_id h) showContext)
    else failure,
  -- The intermediate values key_schedule_context and secret.
  withSuite "KeySchedule-values" fun C _ _ _ => do
    let (mode, shared_secret, info, psk, psk_id) := (← nat, ← bytes, ← bytes, ← bytes, ← bytes)
    let extract (salt : Bytes) (label : String) (ikm : Bytes) : Option (Vector Byte C.KDF.Nh) :=
      if h : _ then LabeledExtract C.KDF C.suite_id salt (Rfc8032.ascii label) ikm h else none
    let x : KeyScheduleContext C := ⟨.ofNat 8 mode, ← extract [] "psk_id_hash" psk_id, ← extract [] "info_hash" info⟩
    pure [.bytes x.serialize, .bytes (← extract shared_secret "secret" psk)],
  withSuite "SetupS" fun C _ _ r => do pure (result (← setupS C r) fun (enc, x) => .bytes enc :: showContext x),
  withSuite "SetupR" fun C _ _ _ => do pure (result (← setupR C) showContext),
  withSuite "ComputeNonce" fun C _ _ _ => do
    let (x, seq) := (← context C .S, ← nat)
    if h : _ then pure [.bytes (x.ComputeNonce ⟨seq, h⟩)] else failure,
  withSuite "IncrementSeq" fun C _ _ _ => do pure (result (← context C .R).IncrementSeq showContext),
  withSuite "ContextS.Seal" fun C _ _ _ => do
    pure (inTurn (fun x aad pt => (ContextS.Seal x aad pt).map fun (ct, x) => (ct.toList, x)) (← context C .S) (← pairs)),
  withSuite "ContextR.Open" fun C _ _ _ => do pure (inTurn ContextR.Open (← context C .R) (← pairs)),
  withSuite "Export" fun C _ _ _ => do
    let (x, exporter_context, L) := (← context C .S, ← bytes, ← nat)
    pure (if h : _ then [.bytes (x.Export exporter_context L h)] else [.fail]),
  withSuite "response" fun C _ _ _ => do
    let x ← context C .R
    if h : _ then pure (two (some (response x h))) else failure,
  withSuite "Seal" fun C _ _ r => do pure (two (Seal (← setupS C r) (← bytes) (← bytes))),
  withSuite "Open" fun C _ _ _ => do pure (result (Open (← setupR C) (← bytes) (← bytes)) fun pt => [.bytes pt]),
  -- Messages in turn after the setup.
  withSuite "Opens" fun C _ _ _ => do
    let (x, messages) := (← setupR C, ← pairs)
    pure (result x (inTurn ContextR.Open · messages)),
  withSuite "SendExport" fun C _ _ r => do
    let (x, exporter_context, L) := (← setupS C r, ← bytes, ← nat)
    pure (if h : _ then two (SendExport x exporter_context L h) else [.fail]),
  withSuite "ReceiveExport" fun C _ _ _ => do
    let (x, exporter_context, L) := (← setupR C, ← bytes, ← nat)
    pure (if h : _ then one (ReceiveExport x exporter_context L h) else [.fail]),
  withSuite "SealAuthPSK" fun C _ _ r => do
    let (pkR, info, aad, pt, psk, psk_id) := (← publicKey _, ← bytes, ← bytes, ← bytes, ← bytes, ← bytes)
    let (skS, r) := (← privateKey _, ← r)
    if h : _ then pure (two do SealAuthPSK C (← pkR) info aad pt psk psk_id (← skS) r h) else failure,
  withSuite "OpenAuthPSK" fun C _ _ _ => do
    let (enc, skR, info, aad, ct) := (← encapsulated _, ← privateKey _, ← bytes, ← bytes, ← bytes)
    let (psk, psk_id, pkS) := (← bytes, ← bytes, ← publicKey _)
    if h : _ then pure (result (do OpenAuthPSK C (← enc) (← skR) info aad ct psk psk_id (← pkS) h) fun pt => [.bytes pt])
    else failure,
  op "rejectionSampling" do
    let K ← kdf
    let (suite_id, order, Nsk, bitmask) := (← vector 5, ← nat, ← nat, ← nat)
    let (dkp_prk, sk, counter) := (← vector _, ← nat, ← nat)
    if h : _ then
      pure (result (NIST.rejectionSampling K suite_id order Nsk (.ofNat 8 bitmask) dkp_prk sk counter h) fun sk => [.int sk])
    else failure,
  onCurve "NIST.DeriveKeyPair" fun _ _ T => do
    let (K, suite_id, bitmask, ikm) := (← kdf, ← vector 5, ← nat, ← bytes)
    if h : _ ∧ _ then
      pure (result (NIST.DeriveKeyPair T K suite_id (.ofNat 8 bitmask) ikm h.1 h.2) fun (sk, pk) =>
        [.int sk, .bytes (NIST.SerializePublicKey pk)])
    else failure,
  op "XDH.DeriveKeyPair" do
    let (n, K, suite_id, ikm) := (← nat, ← kdf, ← vector 5, ← bytes)
    if h : _ ∧ _ then pure (two (some (XDH.DeriveKeyPair (n := n) id K suite_id ikm h.1 h.2))) else failure,
  -- A variant in which only the private key has a length.
  op "variant" do
    let (n, K, ikm) := (← nat, ← kdf, ← bytes)
    let G : Group := ⟨0, 0, n, Unit, Unit, some, fun _ _ => none, fun _ => #v[], fun _ => none,
      fun _ => .replicate _ 0, fun _ => none⟩
    if h : _ then
      let D := (variant 0 G K (fun _ _ _ => some ((), ())) h).toKEM
      if h : _ then pure (result (D.DeriveKeyPair ikm h) fun _ => []) else failure
    else failure,
  op "HKDF" do
    let (B, L, max) := (← nat, ← nat, ← nat)
    if h : _ then
      let H : Hash := ⟨B, L, max, fun _ _ => .replicate _ 0, h⟩
      if h : _ then pure [.int (HKDF 0 H h).max_info] else failure
    else failure,
  -- These take the length of a string in its place.
  withSuite "PSK" fun C _ _ _ => do
    let psk := List.replicate (← nat) 1
    pure [truth (PermittedPSK psk), truth (RecommendedPSK C psk)],
  op "RecommendedLength" do pure [truth (RecommendedLength (.replicate (← nat) 1))],
  withKem "RecommendedIkm" fun k => do pure [truth (k.D.toKEM.RecommendedIkm (.replicate (← nat) 1))],
  op "RecommendedSingleShot" do pure [truth (RecommendedSingleShot (← bytes) (← bytes))],
  op "PermittedIkms" do pure [truth (PermittedIkms ((← pairs).map fun (id, ikm) => (.ofNat 16 (natOfBytesBE id), ikm)))],
  op "PermittedRandomness" do
    let draws ← (← rest).mapM fun x => (some <$> vector? 32 x : Option (RBG 32))
    pure [truth (PermittedRandomness DHKEM_X25519.toKEM draws)],
  op "RecommendedLevels" do pure [truth (RecommendedLevels (← nat) (← nat) (← optional nat))],
  op "PermittedMode" do pure [truth (PermittedMode (← flag) (.ofNat 8 (← nat)))],
  op "default_info" do pure [.bytes default_info],
  op "RecommendedInfo" do pure [truth (RecommendedInfo (← bytes) (← bytes))],
  op "RecommendedAuxiliary" do pure [truth (RecommendedAuxiliary (← bytes))],
  -- The number of ciphertexts that were generated comes first.
  op "PermittedOrder" do
    let (n, cts) := (← nat, ← rest)
    pure [truth (PermittedOrder (cts.take n) (cts.drop n))],
  op "RecommendedAad" do pure [truth (RecommendedAad (← bytes) (← bytes))],
  op "registry" do
    let value := .ofNat 16 (← nat)
    let numbers (x : Option (List Nat)) : Value := x.elim .fail fun x => .bytes (x.map (.ofNat 8))
    pure [numbers ((KEM.registry value).map fun K => [K.Nsecret, K.Npk]), numbers ((KDF.registry value).map ([·.Nh])),
      numbers ((AEAD.registry value).map fun A => [A.Nk, A.Nn, A.Nt]),
      (AEAD.registry value).elim .fail (.int ·.aead_id.toNat)],
  -- The public key is a pair of coordinates that has not been deserialized.
  onCurve "NIST.DH" fun p _ T => do
    let (sk, x, y) := (← nat, ← elem (.prime p), ← elem (.prime p))
    pure (one (NIST.DH T sk (x, y)))]

end Run.Rfc9180
