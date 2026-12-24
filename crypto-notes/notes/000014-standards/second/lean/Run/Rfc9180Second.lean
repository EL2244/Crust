import Run.Value
import Standards.Rfc9180Second

/-! Algorithms are given by their identifiers, keys in serialized form, and an ephemeral key by its `ikm`. An absent
key of the sender is the empty string, and bit 0 of the mode says whether a pre-shared key is passed. An error is
`fail` with its position in `Error`. Each name begins with `second.`. -/
namespace Run.Rfc9180Second
open Standards Standards.Rfc9180Second

abbrev Out := Option (List Value)

def result (r : Result (List Value)) : Out :=
  match r with
  | .ok x => some x
  | .error e => some [.fail, .int e.ctorIdx]

def code (n : Nat) : Option Code := if h : n < 256 ^ 2 then some ⟨n, h⟩ else none
def whole (x : Bytes) : Vector Byte x.length := ⟨x.toArray, by simp⟩
def number (w n : Nat) : Option (Fin (256 ^ w)) := if h : n < 256 ^ w then some ⟨n, h⟩ else none
def mode (m : Nat) : Mode := ⟨m % 2 = 1, m / 2 = 1⟩

def kem (id : Nat) (f : Code → Group → KDF → Out) : Out :=
  match dhkems.find? (·.1.val = id) with
  | some (id, G, F) => f id G F
  | none => none
def kdf (id : Nat) : Option KDF := kdfs.find? (·.id.val = id)
def aead (id : Nat) : Option (Option AEAD) := aeads.find? (·.elim 0xFFFF (·.id.val) = id)

def scope : List Value → Option Scope
  | [.int (.ofNat a)] => do some (.kem (← code a))
  | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat c)] => do some (.hpke (← code a) (← code b) (← code c))
  | _ => none

/-- A string of another length than a key has is refused. -/
def parse {n : Nat} {α : Type} (f : Vector Byte n → Result α) (x : Bytes) : Result α :=
  Error.DeserializeError.unless (vector? n x) >>= f
def given {α : Type} (f : Bytes → Result α) (x : Bytes) : Result (Given true α) :=
  if x = [] then .ok none else (some ⟨·, rfl⟩) <$> f x

def pairs : List Value → Option (List (Bytes × Bytes))
  | [] => some []
  | .bytes a :: .bytes b :: r => ((a, b) :: ·) <$> pairs r
  | _ => none

section
variable (id : Code) (G : Group) (F : KDF)

/-- The arguments of `SetupS` and `SetupR` from strings. -/
def sender (m : Nat) (pkR psk psk_id skS ikmE : Bytes) : Result (G.PK × Extras (DHKEM id G F) G.SK × G.SK) := do
  return (← parse G.DeserializePublicKey pkR,
    ⟨if m % 2 = 1 then some (psk, psk_id) else none, ← given (parse G.DeserializePrivateKey) skS⟩,
    ← (DHKEM id G F).DeriveKeyPair ikmE)
def recipient (m : Nat) (enc skR psk psk_id pkS : Bytes) :
    Result (Vector Byte G.Npk × G.SK × Extras (DHKEM id G F) G.PK) := do
  return (← parse .ok enc, ← parse G.DeserializePrivateKey skR,
    ⟨if m % 2 = 1 then some (psk, psk_id) else none, ← given (parse G.DeserializePublicKey) pkS⟩)
end

/-- An operation whose first arguments name a suite. -/
def suite (name : String) (f : Code → Group → KDF → KDF → Option AEAD → List Value → Out) : Op := (name, fun
  | .int (.ofNat a) :: .int (.ofNat b) :: .int (.ofNat c) :: rest =>
    kem a fun id G F => do f id G F (← kdf b) (← aead c) rest
  | _ => none)

def group (name : String) (f : Code → Group → KDF → List Value → Out) : Op := (name, fun
  | .int (.ofNat a) :: rest => kem a fun id G F => f id G F rest
  | _ => none)

def context {K F A role} (key nonce exp : Bytes) (seq : Nat) : Option (Context ⟨K, F, some A⟩ role) := do
  some ⟨⟨← vector? _ key, ← vector? _ nonce, ← number _ seq⟩, ← vector? _ exp⟩

def channel : {A : Option AEAD} → Channel? A → List Value
  | some _, c => [.bytes c.key, .bytes c.base_nonce, .int c.seq]
  | none, _ => []

def blank : (A : Option AEAD) → Channel? A
  | some _ => ⟨.replicate _ 0, .replicate _ 0, 0⟩
  | none => ()

def hash : Nat → Option Hash
  | 1 => Fips180.SHA256.bytes
  | 2 => Fips180.SHA384.bytes
  | 3 => Fips180.SHA512.bytes
  | _ => none

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  ("I2OSP", fun
    | [.int (.ofNat n), .int (.ofNat w)] => some [(number w n).elim .fail (.bytes <| I2OSP w ·)]
    | _ => none),
  ("OS2IP", fun
    | [.bytes x] => some [.int (OS2IP (whole x))]
    | _ => none),
  ("suite_id", fun s => do some [.bytes (← scope s).suite_id]),
  ("LabeledExtract", fun
    | .int (.ofNat f) :: .bytes salt :: .bytes label :: .bytes ikm :: s => do
      result (([.bytes ·]) <$> (← kdf f).LabeledExtract (← scope s) salt label ikm)
    | _ => none),
  ("LabeledExpand", fun
    | .int (.ofNat f) :: .bytes prk :: .bytes label :: .bytes info :: .int (.ofNat L) :: s => do
      result (([.bytes ·]) <$> (← kdf f).LabeledExpand (← scope s) (← vector? _ prk) label info L)
    | _ => none),
  -- HKDF over a hash function that takes fewer than 200 bytes.
  ("short-hash", fun
    | [.int (.ofNat salt), .int (.ofNat ikm), .int (.ofNat info), .int (.ofNat L)] =>
      let F := HKDF 1 ⟨64, 32, 200, fun _ _ => .replicate 32 0, by decide⟩
      some [.bits [(F.Extract (.replicate salt 0) (.replicate ikm 0)).toBool,
        (F.Expand (.replicate _ 0) (.replicate info 0) L).toBool]]
    | _ => none),
  ("limits", fun
    | .int (.ofNat f) :: .bytes label :: s => do
      some [.int (maxIkm (← hash f) (← scope s) label), .int (maxInfo (← hash f) (← scope s) label)]
    | _ => none),
  ("kems", fun _ => some (kems.flatMap fun K =>
    [.int K.id, .int K.Nsecret, .int K.Nenc, .int K.Npk, .int K.Nsk, .bits [K.Auth]])),
  ("kdfs", fun _ => some (kdfs.flatMap fun F => [.int F.id, .int F.Nh])),
  ("aeads", fun _ => some (aeads.flatMap (·.elim [] fun A => [.int A.id, .int A.Nk, .int A.Nn, .int A.Nt]))),
  group "DeriveKeyPair" fun id G F => fun
    | [.bytes ikm] => result do
      let sk ← (DHKEM id G F).DeriveKeyPair ikm
      return [.bytes (G.SerializePrivateKey sk), .bytes (G.SerializePublicKey (G.pk sk))]
    | _ => none,
  -- The private key itself, which is a string for X25519 and X448.
  ("DeriveKeyPair-string", fun
    | [.int 32, .bytes ikm] => result (([.bytes ·]) <$> (DHKEM 32 X25519 HKDF_SHA256).DeriveKeyPair ikm)
    | [.int 33, .bytes ikm] => result (([.bytes ·]) <$> (DHKEM 33 X448 HKDF_SHA512).DeriveKeyPair ikm)
    | _ => none),
  group "GenerateKeyPair" fun id G F => fun
    | [.bytes r] => do
      result (([.bytes <| G.SerializePrivateKey ·]) <$> (DHKEM id G F).GenerateKeyPair (some (← vector? _ r)))
    | [.fail] => result (([.bytes <| G.SerializePrivateKey ·]) <$> (DHKEM id G F).GenerateKeyPair none)
    | _ => none,
  -- The candidate is x for the counters below k, and y from there on.
  group "sample" fun _ G _ => fun
    | [.int (.ofNat k), .bytes x, .bytes y] => do
      let (x, y) := (← vector? _ x, ← vector? _ y)
      result (([.bytes <| G.SerializePrivateKey ·]) <$> G.sample fun _ c => .ok (if natOfBytesBE c < k then x else y))
    | _ => none,
  group "private" fun _ G _ => fun
    | [.bytes x] => result do
      let sk ← parse G.DeserializePrivateKey x
      return [.bytes (G.SerializePrivateKey sk), .bytes (G.SerializePublicKey (G.pk sk))]
    | _ => none,
  group "public" fun _ G _ => fun
    | [.bytes x] => result (([.bytes <| G.SerializePublicKey ·]) <$> parse G.DeserializePublicKey x)
    | _ => none,
  ("integer", fun
    | [.int 16, .int k] => some [.bytes (Nist.serializeInteger Sp800186.P256 k)]
    | [.int 17, .int k] => some [.bytes (Nist.serializeInteger Sp800186.P384 k)]
    | [.int 18, .int k] => some [.bytes (Nist.serializeInteger Sp800186.P521 k)]
    | _ => none),
  group "DH" fun _ G _ => fun
    | [.bytes sk, .bytes pk] => result do
      return [.bytes (← G.DH (← parse G.DeserializePrivateKey sk) (← parse G.DeserializePublicKey pk))]
    | _ => none,
  -- A public key that did not come through DeserializePublicKey.
  ("DH-P256", fun
    | [.bytes sk, .int (.ofNat x), .int (.ofNat y)] => result do
      return [.bytes (← P256.DH (← parse P256.DeserializePrivateKey sk) (.ofNat _ x, .ofNat _ y))]
    | _ => none),
  group "ExtractAndExpand" fun id _ F => fun
    | [.bytes dh, .bytes kem_context] => result (([.bytes ·]) <$> ExtractAndExpand F id dh kem_context)
    | _ => none,
  group "encap" fun id G F => fun
    | [.bytes pkR, .bytes skS, .bytes ikmE] => result do
      let (pkR, x, skE) ← sender id G F 0 pkR [] [] skS ikmE
      let (secret, enc) ← (DHKEM id G F).encap pkR x.sender skE
      return [.bytes secret, .bytes enc]
    | _ => none,
  group "decap" fun id G F => fun
    | [.bytes enc, .bytes skR, .bytes pkS] => result do
      let (enc, skR, x) ← recipient id G F 0 enc skR [] [] pkS
      return [.bytes (← (DHKEM id G F).decap enc skR x.sender)]
    | _ => none,
  ("VerifyPSKInputs", fun
    | [.int (.ofNat m), .bytes psk, .bytes psk_id] =>
      result ((fun p => [.bytes [(mode m).value], .bytes p.psk, .bytes p.psk_id]) <$>
        VerifyPSKInputs (mode m) psk psk_id)
    | _ => none),
  suite "KeySchedule" fun id G F' F A => fun
    | [.int (.ofNat m), .bytes secret, .bytes info, .bytes psk, .bytes psk_id] => do
      let S : Suite := ⟨DHKEM id G F', F, A⟩
      let secret ← vector? _ secret
      result do
        let σ ← S.schedule secret info (← VerifyPSKInputs (mode m) psk psk_id)
        let c ← KeySchedule S .S (mode m) secret info psk psk_id
        return [.bytes σ.context.serialize, .bytes σ.secret, .bytes c.exporter_secret] ++ channel c.channel
    | _ => none,
  ("ComputeNonce", fun
    | [.bytes base, .int (.ofNat seq)] => do some [.bytes (ComputeNonce (whole base) (← number _ seq))]
    | _ => none),
  ("IncrementSeq", fun
    | [.int (.ofNat w), .int (.ofNat seq)] => do result (([.int ·.val]) <$> IncrementSeq (← number w seq))
    | _ => none),
  suite "Context.Seal" fun id G F' F A => fun
    | [.bytes key, .bytes nonce, .bytes exp, .int (.ofNat seq), .bytes aad, .bytes pt] => do
      let c ← context (K := DHKEM id G F') (F := F) (A := ← A) key nonce exp seq
      result ((fun (ct, c) => [.bytes ct, .int c.channel.seq]) <$> (Context.Seal aad pt).run c)
    | _ => none,
  suite "Context.Open" fun id G F' F A => fun
    | [.bytes key, .bytes nonce, .bytes exp, .int (.ofNat seq), .bytes aad, .bytes ct] => do
      let c ← context (K := DHKEM id G F') (F := F) (A := ← A) key nonce exp seq
      result ((fun (pt, c) => [.bytes pt, .int c.channel.seq]) <$> (Context.Open aad ct).run c)
    | _ => none,
  suite "Context.Export" fun id G F' F A => fun
    | [.bytes exp, .bytes exporter_context, .int (.ofNat L)] => do
      let c : Context ⟨DHKEM id G F', F, A⟩ .S := ⟨blank A, ← vector? _ exp⟩
      result (([.bytes ·]) <$> c.Export exporter_context L)
    | _ => none,
  suite "response" fun id G F' F A => fun
    | [.bytes exp] => do
      let A ← A
      let c : Context ⟨DHKEM id G F', F, some A⟩ .R := ⟨blank A, ← vector? _ exp⟩
      result ((fun (key, nonce) => [.bytes key, .bytes nonce]) <$> response c)
    | _ => none,
  -- A setup and the messages that follow it, each after its associated data.
  suite "send" fun id G F' F A => fun
    | .int (.ofNat m) :: .bytes pkR :: .bytes info :: .bytes psk :: .bytes psk_id :: .bytes skS :: .bytes ikmE :: r => do
      let (A, r) := (← A, ← pairs r)
      result do
        let (pkR, x, skE) ← sender id G F' m pkR psk psk_id skS ikmE
        let (enc, c) ← SetupS ⟨DHKEM id G F', F, A⟩ pkR info x skE
        return .bytes enc :: (← (r.mapM fun (aad, pt) => (Value.bytes ·) <$> Context.Seal aad pt).run' c)
    | _ => none,
  suite "receive" fun id G F' F A => fun
    | .int (.ofNat m) :: .bytes enc :: .bytes skR :: .bytes info :: .bytes psk :: .bytes psk_id :: .bytes pkS :: r => do
      let (A, r) := (← A, ← pairs r)
      result do
        let (enc, skR, x) ← recipient id G F' m enc skR psk psk_id pkS
        let c ← SetupR ⟨DHKEM id G F', F, A⟩ enc skR info x
        (r.mapM fun (aad, ct) => Value.bytes <$> Context.Open aad ct).run' c
    | _ => none,
  suite "Seal" fun id G F' F A => fun
    | [.int (.ofNat m), .bytes pkR, .bytes info, .bytes psk, .bytes psk_id, .bytes skS, .bytes ikmE, .bytes aad,
        .bytes pt] => do
      let A ← A
      result do
        let (pkR, x, skE) ← sender id G F' m pkR psk psk_id skS ikmE
        let (enc, ct) ← Seal (K := DHKEM id G F') (F := F) (A := A) pkR info aad pt x skE
        return [.bytes enc, .bytes ct]
    | _ => none,
  suite "Open" fun id G F' F A => fun
    | [.int (.ofNat m), .bytes enc, .bytes skR, .bytes info, .bytes psk, .bytes psk_id, .bytes pkS, .bytes aad,
        .bytes ct] => do
      let A ← A
      result do
        let (enc, skR, x) ← recipient id G F' m enc skR psk psk_id pkS
        return [.bytes (← Open (K := DHKEM id G F') (F := F) (A := A) enc skR info aad ct x)]
    | _ => none,
  suite "SendExport" fun id G F' F A => fun
    | [.int (.ofNat m), .bytes pkR, .bytes info, .bytes psk, .bytes psk_id, .bytes skS, .bytes ikmE, .bytes context,
        .int (.ofNat L)] => result do
      let (pkR, x, skE) ← sender id G F' m pkR psk psk_id skS ikmE
      let (enc, exported) ← SendExport (S := ⟨DHKEM id G F', F, A⟩) pkR info context L x skE
      return [.bytes enc, .bytes exported]
    | _ => none,
  suite "ReceiveExport" fun id G F' F A => fun
    | [.int (.ofNat m), .bytes enc, .bytes skR, .bytes info, .bytes psk, .bytes psk_id, .bytes pkS, .bytes context,
        .int (.ofNat L)] => result do
      let (enc, skR, x) ← recipient id G F' m enc skR psk psk_id pkS
      return [.bytes (← ReceiveExport (S := ⟨DHKEM id G F', F, A⟩) enc skR info context L x)]
    | _ => none]

end Run.Rfc9180Second
