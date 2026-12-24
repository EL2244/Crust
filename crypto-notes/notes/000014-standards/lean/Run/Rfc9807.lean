import Run.Rfc9497
import Standards.Rfc9807

/-! The name of an operation begins with the configuration, and the first argument is the context. Messages and
structures are written as their encodings, a message that cannot be read gives `fail`, and nil is 0. -/
namespace Run.Rfc9807
open Standards Standards.Fips180 Standards.Rfc9807 Run.Rfc8017
open Standards.Rfc9846 (Reader decode)
open Standards.Rfc9497 (Ciphersuite)
open Run.Rfc9497 (input orFail)

/-- A configuration, with the encoding of its private keys. -/
structure Setup where
  C : Configuration
  key : Bytes → Option C.Group.PrivateKey
  outKey : C.Group.PrivateKey → Bytes

def bytes (n : Nat) : Value → Option (Vector Byte n)
  | .bytes x => vector? n x
  | _ => none

def sized (floor ceiling : Nat) : Value → Option (Rfc9846.Opaque floor ceiling)
  | .bytes x => if h : _ then some ⟨x, h⟩ else none
  | _ => none

def optional : Value → Option (Option Identity)
  | .int 0 => some none
  | x => some <$> sized _ _ x

def message {α : Type} (T : Reader α) : Value → Option α
  | .bytes x => decode T x
  | _ => none

def out {n : Nat} (x : Vector Byte n) : Value := .bytes x

instance [Configuration] : Decidable SizesFit := by unfold SizesFit; infer_instance

def operations (S : Setup) : List Op :=
  let _ := S.C
  let key : Value → Option PrivateKey := fun | .bytes x => S.key x | _ => none
  let blind := Run.Rfc9497.random OPRF
  let recovered : PrivateKey × CleartextCredentials × Vector Byte Nh → List Value :=
    fun (k, x, e) => [.bytes (S.outKey k), .bytes x.encode, out e]
  let finished : KE3 × Vector Byte Nx × Vector Byte Nh → List Value := fun (x, k, e) => [out x.encode, out k, out e]
  let ke2 (name : String) (f : KE2 × ServerState → List Value) : Op := (name, fun
    | [idS, skS, pkS, record, id, seed, ke1, idU, r₁, r₂, r₃] => do
      let (idS, skS, pkS, idU) := (← optional idS, ← key skS, ← bytes _ pkS, ← optional idU)
      let (.bytes id, seed, r₁, r₂, r₃) := (id, ← bytes _ seed, ← rbg _ r₁, ← rbg _ r₂, ← rbg _ r₃) | none
      orFail (do
        GenerateKE2 idS skS pkS (← message RegistrationRecord.read record) id seed (← message KE1.read ke1)
          idU r₁ r₂ r₃) f
    | _ => none)
  List.append [("sizes", fun
    | [] => some (.bytes OPRF.identifier :: bool SizesFit :: [Noe, Nok, Nx, Nm, Nh, Npk, Nsk, Group.Ndh].map fun n : Nat => .int n)
    | _ => none),
  ("RecommendedSeeds", fun x => do
    let x ← x.mapM (bytes Nh)
    some [@bool (RecommendedSeeds x) (by unfold RecommendedSeeds; infer_instance)]),
  ("PermittedSeeds", fun x => do
    let rec uses : List Value → Option (List (Bytes × Vector Byte Nh))
      | [] => some []
      | .bytes id :: seed :: x => do some ((id, ← bytes _ seed) :: (← uses x))
      | _ => none
    let x ← uses x
    some [@bool (PermittedSeeds x) (by unfold PermittedSeeds; infer_instance)]),
  ("Extract", fun | [.bytes salt, .bytes ikm] => some [octets (Extract salt ikm)] | _ => none),
  ("Expand", fun | [.bytes prk, .bytes x, .int (.ofNat L)] => some [octets (Expand prk x L)] | _ => none),
  ("MAC", fun | [.bytes k, .bytes x] => some [octets (MAC k x)] | _ => none),
  ("Hash", fun | [.bytes x] => some [octets (Rfc9807.Hash x)] | _ => none),
  ("Stretch", fun | [.bytes x] => orFail (Stretch x) ([.bytes ·]) | _ => none),
  ("DeriveDiffieHellmanKeyPair", fun
    | [seed] => do orFail (DeriveDiffieHellmanKeyPair (← bytes _ seed)) fun (k, B) => [.bytes (S.outKey k), out B]
    | _ => none),
  ("DiffieHellman", fun
    | [k, B] => do let B ← bytes _ B; some [bool (valid B), octets (DiffieHellman (← key k) B)]
    | _ => none),
  ("credentials", fun
    | [pkS, pkU, idS, idU] => do
      some [.bytes (CreateCleartextCredentials (← bytes _ pkS) (← bytes _ pkU) (← optional idS) (← optional idU)).encode]
    | _ => none),
  ("Store", fun
    | [rp, pkS, idS, idU, r] => do
      orFail (Store (← bytes _ rp) (← bytes _ pkS) (← optional idS) (← optional idU) (← rbg _ r))
        fun (x, pkU, m, e) => [out x.encode, out pkU, out m, out e]
    | _ => none),
  ("Store-toCompletion", fun
    | rp :: pkS :: idS :: idU :: draws => do
      let draws ← draws.mapM (rbg _)
      orFail (← Store.toCompletion (← bytes _ rp) (← bytes _ pkS) (← optional idS) (← optional idU) (draws[·]?.join))
        fun (x, _, _, e) => [out x.encode, out e]
    | _ => none),
  ("Recover", fun
    | [rp, pkS, x, idS, idU] => do
      let (rp, pkS, idS, idU) := (← bytes _ rp, ← bytes _ pkS, ← optional idS, ← optional idU)
      orFail (do Recover rp pkS (← message Envelope.read x) idS idU) recovered
    | _ => none),
  ("CreateRegistrationRequest", fun
    | [pw, r] => do
      orFail (CreateRegistrationRequest (← input pw) (← blind r))
        fun (x, r) => [out x.encode, out (OPRF.SerializeScalar r)]
    | _ => none),
  ("CreateRegistrationResponse", fun
    | [x, pkS, .bytes id, seed] => do
      let (pkS, seed) := (← bytes _ pkS, ← bytes _ seed)
      orFail (do CreateRegistrationResponse (← message RegistrationRequest.read x) pkS id seed) ([out ·.encode])
    | _ => none),
  ("oprf_key", fun
    | [.bytes id, .bytes seed] => do
      let seed ← Expand seed (id ++ Rfc8032.ascii "OprfKey") Nok
      some [out (OPRF.SerializeScalar (← DeriveKeyPair seed (info "OPAQUE-DeriveKeyPair")).1)]
    | _ => none),
  ("randomize", fun
    | [pw, r, x] => do some [octets (randomize (← input pw) (← blind r) (← bytes _ x))]
    | _ => none),
  ("FinalizeRegistrationRequest", fun
    | [pw, r, x, idS, idU, nonce] => do
      let (pw, r, idS, idU, nonce) := (← input pw, ← blind r, ← optional idS, ← optional idU, ← rbg _ nonce)
      orFail (do FinalizeRegistrationRequest pw r (← message RegistrationResponse.read x) idS idU nonce)
        fun (x, e) => [out x.encode, out e]
    | _ => none),
  -- The same without the public key of the client.
  ("masking", fun
    | [pw, r, x, idS, idU, nonce] => do
      let (pw, r, idS, idU, nonce) := (← input pw, ← blind r, ← optional idS, ← optional idU, ← rbg _ nonce)
      orFail (do FinalizeRegistrationRequest pw r (← message RegistrationResponse.read x) idS idU nonce)
        fun (x, e) => [.bytes (x.masking_key.toList ++ x.envelope.encode.toList), out e]
    | _ => none),
  ("CreateCredentialResponse", fun
    | [x, pkS, record, .bytes id, seed, r] => do
      let (pkS, seed, r) := (← bytes _ pkS, ← bytes _ seed, ← rbg _ r)
      orFail (do
        CreateCredentialResponse (← message CredentialRequest.read x) pkS (← message RegistrationRecord.read record) id seed r)
        ([out ·.encode])
    | _ => none),
  ("acceptRecord", fun
    | [x] => orFail (do acceptRecord (← message RegistrationRecord.read x)) fun x =>
      [out x.client_public_key, out x.masking_key, out x.envelope.envelope_nonce, out x.envelope.auth_tag]
    | _ => none),
  ("fakeRecord", fun | [pkU, r] => do orFail (fakeRecord (← bytes _ pkU) (← rbg _ r)) ([out ·.encode]) | _ => none),
  ("recordOrFake", fun
    | [.int 0, y] => do some [out (recordOrFake none (← message RegistrationRecord.read y)).encode]
    | [x, y] => do
      let (x, y) := (← message RegistrationRecord.read x, ← message RegistrationRecord.read y)
      some [out (recordOrFake (some x) y).encode]
    | _ => none),
  ("RecommendedFakeRecords", fun x => do
    let x ← x.mapM (message RegistrationRecord.read)
    some [@bool (RecommendedFakeRecords x) (by unfold RecommendedFakeRecords; infer_instance)]),
  ("RecoverCredentials", fun
    | [pw, r, x, idS, idU] => do
      let (pw, r, idS, idU) := (← input pw, ← blind r, ← optional idS, ← optional idU)
      orFail (do RecoverCredentials pw r (← message CredentialResponse.read x) idS idU) recovered
    | _ => none)] [
  ("Expand-Label", fun
    | [.bytes k, l, c, .int (.ofNat L)] => do
      if h : _ then some [octets (Expand_Label k (← sized _ _ l) (← sized _ _ c) L h)] else none
    | _ => none),
  ("Preamble", fun
    | [idU, ke1, idS, ke2] => do
      let (idU, ke1, idS, ke2) := (← sized _ _ idU, ← message KE1.read ke1, ← sized _ _ idS, ← message KE2.read ke2)
      let a := ke2.auth_response
      some ([Preamble idU ke1 idS ke2.credential_response a.server_nonce a.server_public_keyshare,
        HMQV.preamble idU ke1 idS ke2].map (·.elim .fail .bytes))
    | _ => none),
  ("DeriveKeys", fun
    | [.bytes ikm, .bytes preamble] => orFail (DeriveKeys ikm preamble) fun (a, b, c) => [out a, out b, out c]
    | _ => none),
  -- The intermediate values of the key schedule, as the server computes them.
  ("schedule", fun
    | [idU, ke1, idS, ke2, skS, pkU, seed] => do
      let (ke1, ke2, (k, _)) :=
        (← message KE1.read ke1, ← message KE2.read ke2, ← DeriveDiffieHellmanKeyPair (← bytes _ seed))
      let (B, a) := (ke1.auth_request.client_public_keyshare, ke2.auth_response)
      let dh (k : PrivateKey) (B : Vector Byte Npk) : Option Bytes := (DiffieHellman k B).map (·.toList)
      let ikm := (← dh k B) ++ (← dh (← key skS) B) ++ (← dh k (← bytes _ pkU))
      let (idU, idS) : Identity × Identity := (← sized _ _ idU, ← sized _ _ idS)
      let preamble ← Preamble idU ke1 idS ke2.credential_response a.server_nonce
        a.server_public_keyshare
      let (Km2, Km3, _) ← DeriveKeys ikm preamble
      let digest ← sized 0 255 (out (← Rfc9807.Hash preamble))
      some [octets (Derive_Secret (← Extract [] ikm) (label "HandshakeSecret") digest), out Km2, out Km3]
    | _ => none),
  -- The steps of AuthServerRespond from a seed of Nok bytes, where the group is that of the OPRF.
  ("long-seed", fun
    | [idU, ke1, idS, ke2, skS, pkU, seed] => do
      let (ke1, ke2) := (← message KE1.read ke1, ← message KE2.read ke2)
      let (k, A) ← DeriveKeyPair (← bytes Nok seed) (info "OPAQUE-DeriveDiffieHellmanKeyPair")
      let (k, A) := (← S.key (OPRF.SerializeScalar k), ← vector? Npk (← SerializeElement A))
      let B := ke1.auth_request.client_public_keyshare
      let ikm := (← DiffieHellman k B) ++ (← DiffieHellman (← key skS) B) ++ (← DiffieHellman k (← bytes _ pkU))
      let (idU, idS) : Identity × Identity := (← sized _ _ idU, ← sized _ _ idS)
      let preamble ← Preamble idU ke1 idS ke2.credential_response ke2.auth_response.server_nonce A
      let (Km2, Km3, session_key) ← DeriveKeys ikm preamble
      let server_mac ← MAC Km2 (← Rfc9807.Hash preamble)
      some [out (A ++ server_mac), octets (MAC Km3 (← Rfc9807.Hash (preamble ++ server_mac))), out session_key]
    | _ => none),
  ("AuthClientStart", fun
    | [x, r₁, r₂] => do
      orFail (AuthClientStart (← message CredentialRequest.read x) (← rbg _ r₁) (← rbg _ r₂))
        fun (ke1, s) => [out ke1.encode, .bytes (S.outKey s.client_secret), out s.ke1.encode]
    | _ => none),
  ("GenerateKE1", fun
    | [pw, r, r₁, r₂] => do
      orFail (GenerateKE1 (← input pw) (← blind r) (← rbg _ r₁) (← rbg _ r₂)) ([out ·.1.encode])
    | _ => none),
  ke2 "GenerateKE2" (fun x =>
    [out x.1.encode, out x.2.server_ake_state.expected_client_mac, out x.2.server_ake_state.session_key]),
  ke2 "GenerateKE2-message" ([out ·.1.encode]),
  ("GenerateKE3", fun
    | [pw, r, k, ke1, idU, idS, x] => do
      let a : ClientAkeState := ⟨← key k, ← message KE1.read ke1⟩
      let s : ClientState := ⟨← input pw, ← blind r, a⟩
      let (idU, idS) := (← optional idU, ← optional idS)
      orFail (do GenerateKE3 s idU idS (← message KE2.read x)) finished
    | [pw, r, k, ke1, rp, idU, idS, x] => do
      let a : ClientAkeState := ⟨← key k, ← message KE1.read ke1⟩
      orFail (GenerateKE3.fromBackup ⟨← input pw, ← blind r, a⟩ (← bytes _ rp) (← optional idU) (← optional idS)
        (← message KE2.read x)) finished
    | _ => none),
  -- Both steps of the client, the second with or without a backup.
  ("client", fun
    | [pw, r, r₁, r₂, idU, idS, x] => do
      let (_, s) ← GenerateKE1 (← input pw) (← blind r) (← rbg _ r₁) (← rbg _ r₂)
      let (idU, idS) := (← optional idU, ← optional idS)
      orFail (do GenerateKE3 s idU idS (← message KE2.read x)) finished
    | [pw, r, r₁, r₂, rp, idU, idS, x] => do
      let (_, s) ← GenerateKE1 (← input pw) (← blind r) (← rbg _ r₁) (← rbg _ r₂)
      orFail (GenerateKE3.fromBackup s (← bytes _ rp) (← optional idU) (← optional idS) (← message KE2.read x))
        finished
    | _ => none),
  ("ServerFinish", fun
    | [mac, k, x] => do
      let s : ServerState := ⟨⟨← bytes _ mac, ← bytes _ k⟩⟩
      some [octets (do ServerFinish s (← message KE3.read x))]
    | _ => none),
  ("authenticated", fun
    | [mac, k, x] => do
      let s : ServerState := ⟨⟨← bytes _ mac, ← bytes _ k⟩⟩
      some [bool (authenticated s (message KE3.read x))]
    | _ => none),
  ("HMQV-L", fun | [] => some [.int (HMQV.L OPRF.toGroup)] | _ => none),
  ("HMQV-exponents", fun
    | [.bytes epk, .bytes x] =>
      if h : HMQV.L OPRF.toGroup ≤ 8 * Nh then some ([HMQV.u OPRF.toGroup epk x h, HMQV.s _ epk x h].map fun e => int (e.map GF.val))
      else some [.fail]
    | _ => none),
  ("HMQV-keys", fun
    | [epk, pk] => do
      let (epk, pk) := (← bytes _ epk, ← bytes _ pk)
      some [@bool (HMQV.RecommendedKeys OPRF.toGroup epk pk) (by unfold HMQV.RecommendedKeys; infer_instance)]
    | [IKM] => do
      let IKM ← Run.Rfc9497.element OPRF IKM
      some [@bool (HMQV.PermittedIKM OPRF.toGroup IKM) (by unfold HMQV.PermittedIKM; infer_instance)]
    | _ => none),
  ("HMQV-IKM", fun
    | [u, s, esk, sk, epk, pk] => do
      let [u, s, esk, sk] ← [u, s, esk, sk].mapM (Run.Rfc9497.scalar OPRF) | none
      let [epk, pk] ← [epk, pk].mapM (Run.Rfc9497.element OPRF) | none
      some ([HMQV.clientIKM _ u s esk sk epk pk, HMQV.serverIKM _ u s esk sk epk pk].map (Run.Rfc9497.outElement OPRF))
    | _ => none)]

def family (name : String) (S : Bytes → Setup) : List Op :=
  (operations (S [])).map fun (s, _) => (name ++ "-" ++ s, fun
    | .bytes context :: args => do (← (operations (S context)).lookup s) args
    | _ => none)

def scalars (C : Configuration) (G : Ciphersuite) (h : C.Group = primeOrderGroup G := by rfl) : Setup :=
  ⟨C, fun x => h ▸ do G.DeserializeScalar (← vector? _ x), h ▸ fun k => G.SerializeScalar k⟩

def strings (C : Configuration) (h : C.Group = Curve25519 := by rfl) : Setup :=
  ⟨C, fun x => h ▸ vector? 32 x, h ▸ Vector.toList⟩

abbrev uniform (G : Ciphersuite) (H : Standards.Hash) (E : Group) (context : Bytes)
    (sizes : (1 ≤ E.Npk ∧ E.Npk ≤ 2 ^ 16 - 1) ∧ H.L < 2 ^ 16 ∧ H.L ≤ 255 := by decide) : Configuration :=
  ⟨G, HKDF H, HMAC H, hashFunction H, identity, E, context, sizes⟩

open Standards.Rfc9497 in
/-- An OPRF and its hash function with each group. -/
def withGroups (name : String) (G : Ciphersuite) (H : Standards.Hash) (h : H.L < 2 ^ 16 ∧ H.L ≤ 255 := by decide) :
    List Op :=
  family (name ++ "+ristretto255") (fun c => scalars (uniform G H ristretto255 c ⟨by decide, h⟩) _) ++
  family (name ++ "+curve25519") (fun c => strings (uniform G H Curve25519 c ⟨by decide, h⟩)) ++
  family (name ++ "+P256") (fun c => scalars (uniform G H P256 c ⟨by decide, h⟩) _) ++
  family (name ++ "+P384") (fun c => scalars (uniform G H (primeOrderGroup P384.suite) c ⟨by decide, h⟩) _) ++
  family (name ++ "+P521") (fun c => scalars (uniform G H (primeOrderGroup P521.suite) c ⟨by decide, h⟩) _)

open Standards.Rfc9497 in
/-- Those pairs, the configurations of Appendix C and section 7, two with larger groups, one in which the lengths differ, and
one whose hashes reach the rare cases. -/
def ops : List Op :=
  withGroups "ristretto255" ristretto255.suite SHA512.bytes ++ withGroups "P256" P256.suite SHA256.bytes ++
  withGroups "P384" P384.suite SHA384.bytes ++ withGroups "P521" P521.suite SHA512.bytes ++
  family "ristretto255" (fun c => scalars (uniform ristretto255.suite SHA512.bytes ristretto255 c) _) ++
  family "curve25519" (fun c => strings (uniform ristretto255.suite SHA512.bytes Curve25519 c)) ++
  family "P256" (fun c => scalars (uniform P256.suite SHA256.bytes P256 c) _) ++
  family "ristretto255-Argon2id" (fun c => scalars (ristretto255_SHA512_Argon2id c) _) ++
  family "P256-Argon2id" (fun c => scalars (P256_SHA256_Argon2id c) _) ++
  family "P256-scrypt" (fun c => scalars (P256_SHA256_scrypt c) _) ++
  family "P384" (fun c => scalars (uniform P384.suite SHA384.bytes (primeOrderGroup P384.suite) c) _) ++
  family "P521" (fun c => scalars (uniform P521.suite SHA512.bytes (primeOrderGroup P521.suite) c) _) ++
  family "mixed" (fun c => strings ⟨P256.suite, HKDF SHA224.bytes, HMAC SHA384.bytes, hashFunction SHA512.bytes,
    ⟨fun x => Sec1.hash SHA1.bytes x⟩, Curve25519, c, by decide⟩) ++
  family "rare" (fun c => scalars (uniform Rfc9497.rare SHA512.bytes (primeOrderGroup Rfc9497.rare) c) _) ++ [
  ("Argon2id-H0", fun
    | [.int (.ofNat Nh), .bytes x] =>
      if h : _ then some [out (@Rfc9106.H0 (Argon2id.inputs Nh x h))] else some [.fail]
    | _ => none),
  ("SizesFit", fun
    | [.int (.ofNat Nx), .int (.ofNat Npk), .int (.ofNat Nsk)] =>
      let none {n} : Option (Vector Byte n) := none
      if h : _ then
        let _ : Configuration := ⟨P256.suite, ⟨Nx, fun _ _ => none, fun _ _ _ => none⟩, HMAC SHA1.bytes,
          hashFunction SHA1.bytes, identity,
          ⟨Npk, Nsk, 0, Unit, fun _ => .none, fun _ _ => some #v[], fun _ => true⟩, [], h⟩
        some [bool SizesFit]
      else .none
    | _ => none),
  ("RecommendedNh", fun
    | [.int (.ofNat Nh)] =>
      let _ : HashFunction := ⟨Nh, fun _ => none⟩
      some [@bool RecommendedNh (by unfold RecommendedNh; infer_instance)]
    | _ => none),
  ("PermittedNonces", fun x => do
    let x ← x.mapM (bytes Nn)
    some [@bool (PermittedNonces x) (by unfold PermittedNonces; infer_instance)]),
  ("RecommendedKeyLength", fun
    | [.int (.ofNat Nh)] =>
      let _ : HashFunction := ⟨Nh, fun _ => none⟩
      some ([SHA256.bytes, SHA512.bytes].map fun H =>
        @bool (RecommendedKeyLength H) (by unfold RecommendedKeyLength; infer_instance))
    | _ => none),
  ("RecommendedIdentities", fun
    | [idS, idU] => do
      let (idS, idU) := (← optional idS, ← optional idU)
      some [@bool (RecommendedIdentities idS idU) (by unfold RecommendedIdentities; infer_instance)]
    | _ => none),
  ("PermittedIdentifiers", fun x => do
    let x ← x.mapM fun | .bytes x => some x | _ => none
    some [@bool (PermittedIdentifiers x) (by unfold PermittedIdentifiers; infer_instance)]),
  -- A string of this many bytes is an identity, is a Label and is the label of a CustomLabel.
  ("length", fun
    | [.int (.ofNat n)] =>
      let x := Value.bytes (.replicate n 0)
      let (a, b, c) : Option Identity × Option Label × Option CustomLabel :=
        (sized _ _ x, sized _ _ x, (sized _ _ x).map (⟨0, ·, empty⟩))
      some [bool a.isSome, bool b.isSome, bool c.isSome]
    | _ => none),
  ("zeroes", fun | [.int (.ofNat n)] => some [out (zeroes n)] | _ => none)]

end Run.Rfc9807
