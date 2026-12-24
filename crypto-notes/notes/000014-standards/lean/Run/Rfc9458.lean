import Run.Rfc5116
import Run.Rfc5869
import Run.Rfc9180
import Standards.Rfc9458

/-! Algorithms are given by their identifiers, and keys in serialized form. The random input of a request is the
ephemeral private key. The strings are `0` for binary HTTP, `1` for DNS, or two strings of bytes. -/
namespace Run.Rfc9458
open Standards Standards.Rfc9180 Standards.Rfc9458 Run.Domain Run.Rfc9180

def word (n : Nat) : Reader (BitVec n) := do
  let x ← nat
  if h : _ then pure (.ofNatLT x h) else failure
def list {α : Type} (item : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => item

def strings : Reader Strings := do
  match ← value with
  | .int 0 => pure bhttp
  | .int 1 => pure dns
  | .bytes request => pure ⟨request, ← bytes⟩
  | _ => failure

/-- The KEM in which `GenerateKeyPair` is given the private key. -/
def given (D : DHKEM) : DHKEM :=
  { D with
    Random := RBG D.Nsk
    GenerateKeyPair random := do
      let sk ← D.DeserializePrivateKey (← random)
      return (sk, ← D.pk sk) }

def symmetric : Reader SymmetricAlgorithms := do pure ⟨← word 16, ← word 16⟩

def config (Npk : Nat) : Reader (KeyConfig Npk) := do
  let (key_id, kem_id, public_key, symmetric) := (← word 8, ← word 16, ← vector _, ← list symmetric)
  if h : _ then pure ⟨key_id, kem_id, public_key, symmetric, h⟩ else failure

def showConfig {Npk : Nat} (x : KeyConfig Npk) : List Value :=
  [.int x.key_id.toNat, .int x.kem_id.toNat, .bytes x.public_key, .int x.symmetric.length] ++
    x.symmetric.flatMap fun s => [.int s.kdf_id.toNat, .int s.aead_id.toNat]

def Npk (kem_id : BitVec 16) : Option Nat := kems.findSome? fun k => if k.D.kem_id = kem_id then some k.D.Npk else none

def combination (F : Strings) (K : KEM) : Reader (Combination F K) := do
  let (D, A) := (← kdf, ← aead)
  if h : _ then if h' : _ then pure ⟨D, A, h, h'⟩ else failure else failure

def withSuite (name : String) (f : (F : Strings) → (D : DHKEM) → Combination F (given D).toKEM → Reader (List Value)) : Op :=
  withKem name fun k => do
    let F ← strings
    f F k.D (← combination F _)

def retained (C : Ciphersuite) (ROLE : Role) : Reader (Retained C ROLE) := do pure ⟨← vector _, ← context C ROLE⟩

def showResult {C : Ciphersuite} {ROLE : Role} (x : Option (Bytes × Retained C ROLE)) : List Value :=
  result x fun (m, r) => .bytes m :: .bytes r.enc :: showContext r.context

/-- A gateway with two keys, each with its KEM, identifier, private key and combinations. -/
def gateway (k₁ : Kem) : Reader (List Value) := do
  let F ← strings
  let (id₁, sk₁, willing₁) := (← word 8, ← k₁.key, ← list (combination F k₁.D.toKEM))
  let kem₂ ← nat
  let some k₂ := kems.find? (·.D.kem_id.toNat = kem₂) | failure
  let (id₂, sk₂, willing₂) := (← word 8, ← k₂.key, ← list (combination F k₂.D.toKEM))
  let keys (id : Byte) : Option (Key F) :=
    if id = id₁ then some ⟨_, sk₁, willing₁⟩ else if id = id₂ then some ⟨_, sk₂, willing₂⟩ else none
  match decapsulateRequest F keys (← bytes) with
  | some ⟨_, x, r⟩ => pure (.bytes x.suite.suite_id :: showResult (some r))
  | none => pure [.fail]

instance (N x) : Decidable (PermittedLength N x) := by unfold PermittedLength; infer_instance
instance (F) : Decidable (RecommendedStrings F) := by unfold RecommendedStrings; infer_instance
instance (F k c) : Decidable (PermittedConfig F k c) := by unfold PermittedConfig; infer_instance

def ops : List Op := Rfc5869.ops ++ Rfc9180.ops ++ [
  op "encode" do
    let (n, v) := (← nat, ← nat)
    pure (if h : _ then [.bytes (encode n v h)] else [.fail]),
  -- A string of one character, given by its code point.
  op "encode_str" do
    let s := String.singleton (.ofNat (← nat))
    pure (if h : _ then [.bytes (encode_str s h)] else [.fail]),
  op "strings" do
    let F ← strings
    pure [.bytes F.request, .bytes F.response],
  op "RecommendedStrings" do pure [truth (RecommendedStrings (← strings))],
  op "names" (pure ([ohttp_keys, ohttp_req, ohttp_res].map (.bytes <| Rfc8032.ascii ·) ++
    [date, ohttp_key].flatMap (fun t => [.bytes (Rfc8032.ascii t.uri), .bytes (Rfc8032.ascii t.title), .int t.status]) ++
    [.int unprocessableContent])),
  op "PermittedLength" do
    let n ← nat
    pure [truth (PermittedLength Npk ⟨n, ← config n⟩)],
  withKem "PermittedConfig" fun k => do
    let F ← strings
    let key : Key F := ⟨_, ← k.key, ← list (combination F k.D.toKEM)⟩
    pure [truth (PermittedConfig F key (← config _))],
  op "rejectable" do pure [truth (rejectable (← list (vector 1)) (← vector 1) (← flag))],
  op "KeyConfig.encode" do pure [.bytes (← config (← nat)).encode],
  op "KeyConfig.decode" do
    let (Npk, X) := (← nat, ← bytes)
    pure (result (KeyConfig.decode Npk X) showConfig),
  -- A configuration with n pairs of zeros, as a structure and as a string.
  op "KeyConfig" do
    let symmetric := List.replicate (← nat) ⟨0, 0⟩
    pure (if h : _ then [.int (KeyConfig.mk 0 0 #v[] symmetric h).encode.length] else [.fail]),
  op "KeyConfig.range" do
    let n ← nat
    let X := [0, 0, 0] ++ (bytesBE (n := 2) (.ofNat _ (4 * n))).toList ++ List.replicate (4 * n) 0
    pure (result (KeyConfig.decode 0 X) fun x => [.int x.symmetric.length, truth (x.encode = X)]),
  op "prefixed" do
    let l ← list bytes
    pure (if h : _ then [.bytes (prefixed l h)] else [.fail]),
  op "unprefixed" do pure (result (unprefixed (← bytes)) fun l => .int l.length :: l.map .bytes),
  op "encodeKeys" do
    let configs ← list do
      let n ← nat
      pure (⟨n, ← config n⟩ : Σ Npk, KeyConfig Npk)
    pure (if h : _ then [.bytes (encodeKeys configs h)] else [.fail]),
  op "decodeKeys" do pure (result (decodeKeys Npk (← bytes)) fun l => .int l.length :: l.flatMap (showConfig ·.2)),
  op "parse" do
    let (Nenc, X) := (← nat, ← bytes)
    pure (result (parse Nenc X) fun r =>
      [r.key_id.toNat, r.kem_id.toNat, r.kdf_id.toNat, r.aead_id.toNat].map (fun n : Nat => .int n) ++
        [.bytes r.enc, .bytes r.ct]),
  -- The KDF has other limits on salt, ikm and info, and the AEAD another length of key.
  Rfc9180.withSuite "Admits" fun C _ _ _ => do
    let (F, max_salt, max_ikm, max_info, Nk) := (← strings, ← nat, ← nat, ← nat, ← nat)
    let A : AEAD := { C.AEAD with Nk, Seal _ _ _ _ := none, Open _ _ _ _ := none }
    let K : KDF := { C.KDF with
      max_salt, max_ikm, max_info, Extract _ _ _ := .replicate _ 0, Expand _ _ _ _ := .replicate _ 0 }
    if h : _ then pure [truth (decide (Admits ⟨C.KEM, K, A, h⟩ F))] else failure,
  withSuite "encapsulateRequest" fun F _ x => do
    let (c, request, random) := (← config _, ← bytes, ← rbg _)
    pure (if h : _ then showResult (encapsulateRequest F x.suite c request random ⟨x.admits, h⟩) else [.fail]),
  withSuite "Pseudocode.encapsulateRequest" fun F _ x => do
    let (key_id, pkR, request, random) := (← word 8, ← publicKey _, ← bytes, ← rbg _)
    pure (showResult do Pseudocode.encapsulateRequest F x.suite key_id (← pkR) request random x.admits),
  withKem "decapsulateRequest" gateway,
  -- The suite and the request alone.
  withKem "decapsulateRequest-message" fun k => (·.take 2) <$> gateway k,
  withSuite "Pseudocode.decapsulateRequest" fun F D x => do
    let (skR, enc_request) := (← privateKey (given D).toKEM, ← bytes)
    pure (showResult do Pseudocode.decapsulateRequest F x.suite (← skR) enc_request x.admits),
  withSuite "derive" fun F _ x => do pure (two (some (derive F (← retained x.suite .R) (← vector _) x.admits))),
  withSuite "encapsulateResponse" fun F _ x => do
    let (r, response, random) := (← retained x.suite .R, ← bytes, ← rbg _)
    pure (one (encapsulateResponse F r response random x.admits) ++
      one (Pseudocode.encapsulateResponse F r response random x.admits)),
  withSuite "decapsulateResponse" fun F _ x => do
    pure (result (decapsulateResponse F (← retained x.suite .S) (← bytes) x.admits) fun m => [.bytes m]),
  -- From the keys to the messages: the request and the response, encapsulated and then decapsulated.
  withSuite "exchange" fun F D x => do
    let (skR, X, request, skE, response, nonce) := (← privateKey (given D).toKEM, ← bytes, ← bytes, ← rbg _, ← bytes, ← rbg _)
    let c ← KeyConfig.decode D.Npk X
    if h : Selects x.suite c then
      let (enc_request, s) ← encapsulateRequest F x.suite c request skE ⟨x.admits, h⟩
      let (request, r) ← Pseudocode.decapsulateRequest F x.suite (← skR) enc_request x.admits
      let enc_response ← encapsulateResponse F r response nonce x.admits
      let response ← decapsulateResponse F s enc_response x.admits
      let (key, nonce) := derive F r (first _ enc_response) x.admits
      pure [.bytes enc_request, .bytes request, .bytes key, .bytes nonce, .bytes enc_response, .bytes response]
    else failure,
  -- The encapsulated request alone, or the encapsulated response to it.
  withSuite "message" fun F D x => do
    let (skR, X, request, skE) := (← privateKey (given D).toKEM, ← bytes, ← bytes, ← rbg _)
    let c ← KeyConfig.decode D.Npk X
    if h : Selects x.suite c then
      let (enc_request, _) ← encapsulateRequest F x.suite c request skE ⟨x.admits, h⟩
      let (_, r) ← Pseudocode.decapsulateRequest F x.suite (← skR) enc_request x.admits
      if ← flag then pure [.bytes (← encapsulateResponse F r (← bytes) (← rbg _) x.admits)] else pure [.bytes enc_request]
    else failure,
  -- The gateway's side of an exchange, with the response that it would open as the Client.
  withSuite "observe" fun F D x => do
    let (skR, enc_request, enc_response) := (← privateKey (given D).toKEM, ← bytes, ← bytes)
    let (request, ⟨enc, key, base_nonce, seq, secret⟩) ←
      Pseudocode.decapsulateRequest F x.suite (← skR) enc_request x.admits
    pure (.bytes request :: result (decapsulateResponse F ⟨enc, key, base_nonce, seq, secret⟩ enc_response x.admits)
      fun m => [.bytes m])]

end Run.Rfc9458
