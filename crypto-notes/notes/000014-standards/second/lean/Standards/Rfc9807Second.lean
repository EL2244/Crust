import Standards.Rfc5869
import Standards.Rfc7914.Fast
import Standards.Rfc9106.Fast
import Standards.Rfc9497
import Standards.Rfc9846

/-!
# RFC 9807, The OPAQUE Augmented Password-Authenticated Key Exchange (aPAKE) Protocol (July 2025), second text

A structure is the product of its fields. A private key is the function that it computes (10.12). A party has no
state: a step returns its message together with the function that takes the next one. What two functions of the
text compute alike is defined once, so the order follows the dependencies and not the sections.
-/
namespace Standards.Rfc9807Second
open Rfc8017 (I2OSP OS2IP)
open Rfc8032 (ascii)
open Rfc9497 hiding Context
open Rfc9846 (Opaque)

/-! ## Errors and notation -/

/-- 9.3: the named errors, and the implicit ones: a string of the wrong size, an invalid public key, an input that a
primitive does not take, and a failure of the generator. -/
inductive Error
  | InvalidInputError | DeserializeError | DeriveKeyPairError
  | EnvelopeRecoveryError | ServerAuthenticationError | ClientAuthenticationError
  | size | publicKey | limit | random
  deriving DecidableEq

abbrev Result := Except Error

def orRaise {α : Type} (x : Option α) (e : Error) : Result α := x.elim (.error e) .ok

/-- 9.3: a primitive refuses an input that is beyond its limits. -/
scoped instance : MonadLift Option Result := ⟨(orRaise · .limit)⟩

/-- 1.2. -/
def random {n : Nat} (draw : RBG n) : Result (Vector Byte n) := orRaise draw .random
abbrev zeroes (n : Nat) : Vector Byte n := .replicate n 0

/-- 1.2: `x` if `ct_equal(a, b)`, and the error `e` otherwise. -/
def provided {n : Nat} {α : Type} (a b : Vector Byte n) (e : Error) (x : α) : Result α :=
  if a = b then .ok x else .error e

/-- 1.2: the values of a structure of fixed size are the strings of `n` bytes. -/
class Wire (α : Type) (n : outParam Nat) where
  encode : α → Vector Byte n
  decode : Vector Byte n → α

export Wire (encode decode)

instance {n : Nat} : Wire (Vector Byte n) n := ⟨id, id⟩
instance {α β : Type} {m n : Nat} [Wire α m] [Wire β n] : Wire (α × β) (m + n) where
  encode | (a, b) => encode a ++ encode b
  decode x := (decode (.ofFn fun i => x[i]), decode (.ofFn fun i => x[m + i.val]))

/-- 9.3: a message has its expected size. -/
def receive (α : Type) {n : Nat} [Wire α n] (message : Bytes) : Result α :=
  if h : message.length = n then .ok (decode (first n message)) else .error .size

/-- 1.2: the value of a vector `<floor..ceiling>`. -/
def within (floor ceiling : Nat) (x : Bytes) : Result (Opaque floor ceiling) :=
  if h : _ then .ok ⟨x, h⟩ else .error .size

/-- 4.1.2, 6.4.2.1: `concat(I2OSP(len(x), 2), x)`. -/
def prefixed (x : Bytes) : Result Bytes := (·.toList ++ x) <$> orRaise (I2OSP x.length 2) .size

/-! ## Dependencies -/

/-- 2. -/
abbrev Nn : Nat := 32
abbrev Nseed : Nat := 32

/-- 10.12: the function `DiffieHellman(k, ·)` of a private key `k`. -/
abbrev PrivateKey (Npk Ndh : Nat) := Vector Byte Npk → Result (Vector Byte Ndh)

/-- 6.4.1, 10.7: the group of the key exchange, whose shared secrets have `Ndh` bytes. -/
structure Group where
  (Nsk Npk Ndh : Nat)
  DeriveDiffieHellmanKeyPair : Vector Byte Nseed → Result (Vector Byte Nsk × Vector Byte Npk)
  DiffieHellman : Vector Byte Nsk → PrivateKey Npk Ndh
  valid : Vector Byte Npk → Bool

/-- 2.2. -/
structure KDF where
  Nx : Nat
  Extract : (salt ikm : Bytes) → Option (Vector Byte Nx)
  Expand : (prk info : Bytes) → (L : Nat) → Option (Vector Byte L)

/-- 7: a configuration, with the interfaces of 2. -/
structure Configuration extends KDF, Group where
  OPRF : Ciphersuite
  (Nm Nh : Nat)
  MAC : (key msg : Bytes) → Option (Vector Byte Nm)
  Hash : Bytes → Option (Vector Byte Nh)
  Stretch : Bytes → Option Bytes
  Context : Bytes

variable (C : Configuration)

namespace Configuration

/-- 2.1. -/
abbrev Noe := C.OPRF.Ne
abbrev Nok := C.OPRF.Ns
abbrev contextString := CreateContextString modeOPRF C.OPRF.identifier

abbrev PublicKey := Vector Byte C.Npk
abbrev PrivateKey := Rfc9807Second.PrivateKey C.Npk C.Ndh

/-- 6.4.1: the pair of keys of a seed. -/
def keyPair (seed : Vector Byte Nseed) : Result (C.PrivateKey × C.PublicKey) :=
  Prod.map C.DiffieHellman id <$> C.DeriveDiffieHellmanKeyPair seed

/-- 5, 10.7: the validation of a key that is received in the registration. -/
def validate (key : C.PublicKey) : Result Unit := if C.valid key then .ok () else .error .publicKey

end Configuration

/-! ## The OPRF, in both stages -/

/-- 5.2.1, 6.3.2.1: `blinded_message`. -/
def blinded (password : PrivateInput) (blind : C.OPRF.RandomScalar) : Result (Vector Byte C.Noe) := do
  let (_, blinded_element) ← orRaise (OPRF.Blind C.OPRF C.contextString password blind) .InvalidInputError
  C.OPRF.SerializeElement blinded_element

/-- 5.2.2, 6.3.2.2. -/
def oprf_key (oprf_seed : Vector Byte C.Nh) (credential_identifier : Bytes) : Result C.OPRF.Scalar := do
  let seed ← C.Expand oprf_seed (credential_identifier ++ ascii "OprfKey") C.Nok
  Prod.fst <$> orRaise (deriveKeyPair C.OPRF C.contextString seed ⟨ascii "OPAQUE-DeriveKeyPair", by decide⟩)
    .DeriveKeyPairError

/-- 5.2.2, 6.3.2.2: `evaluated_message`. -/
def evaluated (oprf_key : C.OPRF.Scalar) (blinded_message : Vector Byte C.Noe) : Result (Vector Byte C.Noe) := do
  let blinded_element ← orRaise (C.OPRF.DeserializeElement blinded_message) .DeserializeError
  C.OPRF.SerializeElement (OPRF.BlindEvaluate C.OPRF oprf_key blinded_element)

/-- 5.2.3, 6.3.2.3: from `oprf_output` to `randomized_password`. -/
def harden (oprf_output : Bytes) : Result (Vector Byte C.Nx) := do
  C.Extract [] (oprf_output ++ (← C.Stretch oprf_output))

def randomized_password (password : PrivateInput) (blind : C.OPRF.RandomScalar)
    (evaluated_message : Vector Byte C.Noe) : Result (Vector Byte C.Nx) := do
  let evaluated_element ← orRaise (C.OPRF.DeserializeElement evaluated_message) .DeserializeError
  harden C (← OPRF.Finalize C.OPRF password blind evaluated_element)

/-! ## 4 Credentials and envelopes -/

/-- 4: the optional identities, where `none` is nil. -/
structure Identities where
  (server client : Option Bytes)

abbrev Identity := Opaque 1 (2 ^ 16 - 1)
abbrev CleartextCredentials := C.PublicKey × Identity × Identity

def CleartextCredentials.encode : CleartextCredentials C → Bytes
  | (server_public_key, server_identity, client_identity) =>
    server_public_key ++ server_identity.encode ++ client_identity.encode

def CreateCleartextCredentials (server_public_key client_public_key : C.PublicKey) (identities : Identities) :
    Result (CleartextCredentials C) := do
  return (server_public_key, ← within _ _ (identities.server.getD server_public_key),
    ← within _ _ (identities.client.getD client_public_key))

/-- 4.1.1: `envelope_nonce` and `auth_tag`. -/
abbrev Envelope := Vector Byte Nn × Vector Byte C.Nm

section
variable (randomized_password : Vector Byte C.Nx) (envelope_nonce : Vector Byte Nn)

/-- 4.1.2, 4.1.3, 6.3.2.3: the keys under `randomized_password`. -/
def masking_key := C.Expand randomized_password (ascii "MaskingKey") C.Nh
def auth_key := C.Expand randomized_password (envelope_nonce.toList ++ ascii "AuthKey") C.Nh
def export_key := C.Expand randomized_password (envelope_nonce.toList ++ ascii "ExportKey") C.Nh
def seed := C.Expand randomized_password (envelope_nonce.toList ++ ascii "PrivateKey") Nseed

/-- 4.1.2, 4.1.3: what a nonce stands for. -/
structure Contents where
  client : C.PrivateKey × C.PublicKey
  cleartext_credentials : CleartextCredentials C
  auth_tag : Vector Byte C.Nm
  export_key : Vector Byte C.Nh

def contents (server_public_key : C.PublicKey) (identities : Identities) : Result (Contents C) := do
  let client ← C.keyPair (← seed C randomized_password envelope_nonce)
  let credentials ← CreateCleartextCredentials C server_public_key client.2 identities
  return ⟨client, credentials,
    ← C.MAC (← auth_key C randomized_password envelope_nonce) (envelope_nonce ++ credentials.encode),
    ← export_key C randomized_password envelope_nonce⟩

end

/-- 4.1.2: the message of the MAC as this clause spells it out. -/
def Store.message (envelope_nonce server_public_key server_identity client_identity : Bytes) : Result Bytes := do
  return envelope_nonce ++ server_public_key ++ (← prefixed server_identity) ++ (← prefixed client_identity)

/-- 10.3: the message of the MAC if the identities that are not supplied are left out. -/
def Omitted.message (envelope_nonce server_public_key : Bytes) (identities : Identities) : Result Bytes := do
  return envelope_nonce ++ server_public_key ++ (← identities.server.elim (pure []) prefixed) ++
    (← identities.client.elim (pure []) prefixed)

/-- 5.1: `client_public_key`, `masking_key` and `envelope`. -/
abbrev RegistrationRecord := C.PublicKey × Vector Byte C.Nh × Envelope C

/-- 4.1.2: the outputs are the fields of the record, and `export_key`. -/
def Store (randomized_password : Vector Byte C.Nx) (server_public_key : C.PublicKey) (identities : Identities)
    (envelope_nonce : Vector Byte Nn) : Result (RegistrationRecord C × Vector Byte C.Nh) := do
  let c ← contents C randomized_password envelope_nonce server_public_key identities
  return ((c.client.2, ← masking_key C randomized_password, envelope_nonce, c.auth_tag), c.export_key)

/-- 4.1.2: `f` is run again, from the draw `i` on, while the derivation of the key fails. -/
def again {α : Type} {n : Nat} (f : Vector Byte n → Result α) (draws : Nat → RBG n) (i : Nat := 0) :
    IfEnds (Result α) :=
  match random (draws i) >>= f with
  | .error .DeriveKeyPairError => again f draws (i + 1)
  | result => some result
partial_fixpoint

/-- 4.1.3: an envelope is accepted if it has the tag of its nonce. -/
def Recover (randomized_password : Vector Byte C.Nx) (server_public_key : C.PublicKey) (identities : Identities) :
    Envelope C → Result (Contents C)
  | (envelope_nonce, auth_tag) => do
    let c ← contents C randomized_password envelope_nonce server_public_key identities
    provided auth_tag c.auth_tag .EnvelopeRecoveryError c

/-! ## 5 Registration -/

/-- 5.1. -/
abbrev RegistrationRequest := Vector Byte C.Noe
abbrev RegistrationResponse := Vector Byte C.Noe × C.PublicKey

/-- 5.2.2, for a key of either origin (10.9). -/
def CreateRegistrationResponse (oprf_key : C.OPRF.Scalar) (server_public_key : C.PublicKey)
    (request : RegistrationRequest C) : Result (RegistrationResponse C) :=
  (·, server_public_key) <$> evaluated C oprf_key request

/-- 5.2.3. -/
def FinalizeRegistrationRequest (password : PrivateInput) (blind : C.OPRF.RandomScalar) (identities : Identities)
    (envelope_nonce : RBG Nn) : RegistrationResponse C → Result (RegistrationRecord C × Vector Byte C.Nh)
  | (evaluated_message, server_public_key) => do
    Store C (← randomized_password C password blind evaluated_message) server_public_key identities
      (← random envelope_nonce)

/-- 5, Figure 1: the client sends the request, and for the response it has the record and `export_key`. -/
def Client.register (password : PrivateInput) (identities : Identities) (blind : C.OPRF.RandomScalar)
    (envelope_nonce : RBG Nn) : Result (Bytes × (Bytes → Result (Bytes × Vector Byte C.Nh))) := do
  return (← blinded C password blind, fun response => do
    let response ← receive (RegistrationResponse C) response
    C.validate response.2
    Prod.map (encode ·) id <$> FinalizeRegistrationRequest C password blind identities envelope_nonce response)

/-- 5, Figure 1: the server answers the request, and takes the record. -/
def Server.register (server_public_key : C.PublicKey) (credential_identifier : Bytes) (oprf_seed : Vector Byte C.Nh)
    (request : Bytes) : Result (Bytes × (Bytes → Result (RegistrationRecord C))) := do
  let response ← CreateRegistrationResponse C (← oprf_key C oprf_seed credential_identifier) server_public_key
    (← receive (RegistrationRequest C) request)
  return (encode response, fun record => do
    let record ← receive (RegistrationRecord C) record
    C.validate record.1
    return record)

/-! ## 6.3 Credential retrieval -/

/-- 6.3.1: `evaluated_message`, `masking_nonce` and `masked_response`. -/
abbrev CredentialRequest := Vector Byte C.Noe
abbrev CredentialResponse := Vector Byte C.Noe × Vector Byte Nn × Vector Byte (C.Npk + (Nn + C.Nm))

/-- 6.3.2.2, 6.3.2.3: `xor(credential_response_pad, ·)`, which masks and unmasks. -/
def mask (masking_key : Vector Byte C.Nh) (masking_nonce : Vector Byte Nn) (x : Vector Byte (C.Npk + (Nn + C.Nm))) :
    Result (Vector Byte (C.Npk + (Nn + C.Nm))) :=
  (· ^^^ x) <$> (C.Expand masking_key (masking_nonce.toList ++ ascii "CredentialResponsePad") _ : Result _)

/-- 6.3.2.2, for a key of either origin (10.9). -/
def CreateCredentialResponse (oprf_key : C.OPRF.Scalar) (server_public_key : C.PublicKey) (request : CredentialRequest C)
    (masking_nonce : Vector Byte Nn) : RegistrationRecord C → Result (CredentialResponse C)
  | (_, masking_key, envelope) => do
    return (← evaluated C oprf_key request, masking_nonce,
      ← mask C masking_key masking_nonce (encode (server_public_key, envelope)))

/-- 6.3.2.2: the record of a client that is not registered. -/
def fake (client_public_key : C.PublicKey) (masking_key : Vector Byte C.Nh) : RegistrationRecord C :=
  (client_public_key, masking_key, decode (zeroes (Nn + C.Nm)))

def fake.generate (seed : RBG Nseed) (masking_key : RBG C.Nh) : Result (RegistrationRecord C) := do
  return fake C (← C.keyPair (← random seed)).2 (← random masking_key)

/-- 6.3.2.3, 10.13: `source` gives `randomized_password` for `evaluated_message`. -/
def RecoverCredentials (source : Vector Byte C.Noe → Result (Vector Byte C.Nx)) (identities : Identities) :
    CredentialResponse C → Result (Contents C)
  | (evaluated_message, masking_nonce, masked_response) => do
    let randomized_password ← source evaluated_message
    let (server_public_key, envelope) :=
      decode (← mask C (← masking_key C randomized_password) masking_nonce masked_response)
    Recover C randomized_password server_public_key identities envelope

/-! ## 6.1, 6.4 Messages and key schedule -/

/-- 6.1: a nonce and a public keyshare, which in `AuthResponse` are followed by `server_mac`. -/
abbrev AuthRequest := Vector Byte Nn × C.PublicKey
abbrev KE1 := CredentialRequest C × AuthRequest C
abbrev AuthResponse := Vector Byte Nn × C.PublicKey × Vector Byte C.Nm
abbrev KE2 := CredentialResponse C × AuthResponse C
abbrev KE3 := Vector Byte C.Nm

/-- 6.4.2.1. -/
def CustomLabel (Label : String) (Context : Bytes) (Length : Nat) : Result Bytes := do
  return (← orRaise (I2OSP Length 2) .size) ++ (← within 8 255 (ascii "OPAQUE-" ++ ascii Label)).encode ++
    (← within 0 255 Context).encode

def Expand_Label (Secret : Bytes) (Label : String) (Context : Bytes) (Length : Nat) : Result (Vector Byte Length) := do
  C.Expand Secret (← CustomLabel Label Context Length) Length

def Derive_Secret (Secret : Bytes) (Label : String) (Transcript_Hash : Bytes) : Result (Vector Byte C.Nx) :=
  Expand_Label C Secret Label Transcript_Hash C.Nx

/-- 6.4.2.1, B.1: what the parties have said when the server computes its tag: the identities, `KE1`, and `KE2`
up to `server_mac`. -/
def transcript (client_identity server_identity : Bytes) (ke1 : KE1 C)
    (ke2 : CredentialResponse C × Vector Byte Nn × C.PublicKey) : Result Bytes := do
  return (← prefixed client_identity) ++ encode ke1 ++ (← prefixed server_identity) ++ encode ke2

/-- 6.4.2.1. -/
def Preamble (client_identity server_identity : Bytes) (ke1 : KE1 C)
    (ke2 : CredentialResponse C × Vector Byte Nn × C.PublicKey) : Result Bytes := do
  return ascii "OPAQUEv1-" ++ (← prefixed C.Context) ++ (← transcript C client_identity server_identity ke1 ke2)

section
variable (ikm preamble : Bytes)

/-- 6.4.2.2: the tree of keys. -/
def secret (Label : String) : Result (Vector Byte C.Nx) := do
  Derive_Secret C (← C.Extract [] ikm) Label (← C.Hash preamble)
def handshake_secret := secret C ikm preamble "HandshakeSecret"
def session_key := secret C ikm preamble "SessionKey"
def Km2 := do Derive_Secret C (← handshake_secret C ikm preamble) "ServerMAC" []
def Km3 := do Derive_Secret C (← handshake_secret C ikm preamble) "ClientMAC" []

/-- 6.4.3, 6.4.4: the tags. -/
def server_mac : Result (Vector Byte C.Nm) := do C.MAC (← Km2 C ikm preamble) (← C.Hash preamble)
def client_mac : Result (Vector Byte C.Nm) := do
  C.MAC (← Km3 C ikm preamble) (← C.Hash (preamble ++ (← server_mac C ikm preamble)))

end

/-- 6.4.3, 6.4.4: a party has a key for the session and a lasting one. -/
inductive Kind | keyshare | key

def Kind.choose {α : Type} (keyshare key : α) : Kind → α
  | .keyshare => keyshare
  | .key => key

/-- 6.4.3, 6.4.4: the key of the client and that of the server in `dh1`, `dh2` and `dh3`. -/
def threeDH : List (Kind × Kind) := [(.keyshare, .keyshare), (.keyshare, .key), (.key, .keyshare)]

/-- 6.4.3, 6.4.4: each pair names an own key and one of the peer. -/
def ikm (pairs : List (Kind × Kind)) (own : Kind → C.PrivateKey) (peer : Kind → C.PublicKey) : Result Bytes :=
  List.flatten <$> pairs.mapM fun (a, b) => Vector.toList <$> own a (peer b)

/-- 6.4.3, 6.4.4: what both parties compute. -/
structure Session where
  (server_mac client_mac : Vector Byte C.Nm)
  session_key : Vector Byte C.Nx

def session (ikm : Bytes) (ke1 : KE1 C) (ke2 : CredentialResponse C × Vector Byte Nn × C.PublicKey) :
    CleartextCredentials C → Result (Session C)
  | (_, server_identity, client_identity) => do
    let preamble ← Preamble C client_identity server_identity ke1 ke2
    return ⟨← server_mac C ikm preamble, ← client_mac C ikm preamble, ← session_key C ikm preamble⟩

/-- 6.4.3: `client_secret` and `ke1`. -/
def AuthClientStart (credential_request : CredentialRequest C) (client_nonce : RBG Nn)
    (client_keyshare_seed : RBG Nseed) : Result (C.PrivateKey × KE1 C) := do
  let client_nonce ← random client_nonce
  Prod.map id (credential_request, client_nonce, ·) <$> C.keyPair (← random client_keyshare_seed)

def AuthClientFinalize (client_secret : C.PrivateKey) (ke1 : KE1 C) (credentials : CleartextCredentials C)
    (client_private_key : C.PrivateKey) : KE2 C → Result (KE3 C × Vector Byte C.Nx)
  | (credential_response, server_nonce, server_public_keyshare, server_mac) => do
    let ikm ← ikm C threeDH (Kind.choose client_secret client_private_key)
      (Kind.choose server_public_keyshare credentials.1)
    let s ← session C ikm ke1 (credential_response, server_nonce, server_public_keyshare) credentials
    provided server_mac s.server_mac .ServerAuthenticationError (s.client_mac, s.session_key)

/-- 6.4.4: the response, and the session, which has `expected_client_mac` and `session_key`. -/
def AuthServerRespond (credentials : CleartextCredentials C) (server_private_key : C.PrivateKey)
    (client_public_key : C.PublicKey) (ke1 : KE1 C) (credential_response : CredentialResponse C)
    (server_nonce : RBG Nn) (server_keyshare_seed : RBG Nseed) : Result (AuthResponse C × Session C) := do
  let server_nonce ← random server_nonce
  let (server_private_keyshare, server_public_keyshare) ← C.keyPair (← random server_keyshare_seed)
  let ikm ← ikm C (threeDH.map Prod.swap) (Kind.choose server_private_keyshare server_private_key)
    (Kind.choose ke1.2.2 client_public_key)
  let s ← session C ikm ke1 (credential_response, server_nonce, server_public_keyshare) credentials
  return ((server_nonce, server_public_keyshare, s.server_mac), s)

def AuthServerFinalize (s : Session C) (client_mac : KE3 C) : Result (Vector Byte C.Nx) :=
  provided client_mac s.client_mac .ClientAuthenticationError s.session_key

/-! ## 6.2 The two parties -/

/-- 6.2.3: the function that the client applies to `KE2`. It gives `KE3`, `session_key` and `export_key`. -/
def GenerateKE3 (source : Vector Byte C.Noe → Result (Vector Byte C.Nx)) (client_secret : C.PrivateKey) (ke1 : KE1 C)
    (identities : Identities) (ke2 : KE2 C) : Result (KE3 C × Vector Byte C.Nx × Vector Byte C.Nh) := do
  let c ← RecoverCredentials C source identities ke2.1
  let (ke3, session_key) ← AuthClientFinalize C client_secret ke1 c.cleartext_credentials c.client.1 ke2
  return (ke3, session_key, c.export_key)

/-- 6.2.1, 10.13: `KE1` and `GenerateKE3`, with or without a copy of `randomized_password`. -/
def GenerateKE1 (password : PrivateInput) (backup : Option (Vector Byte C.Nx)) (blind : C.OPRF.RandomScalar)
    (client_nonce : RBG Nn) (client_keyshare_seed : RBG Nseed) :
    Result (KE1 C × (Identities → KE2 C → Result (KE3 C × Vector Byte C.Nx × Vector Byte C.Nh))) := do
  let (client_secret, ke1) ← AuthClientStart C (← blinded C password blind) client_nonce client_keyshare_seed
  return (ke1, GenerateKE3 C (backup.elim (randomized_password C password blind) fun x _ => .ok x) client_secret ke1)

/-- 6.2.2, 6.2.4: `KE2` and `ServerFinish`. -/
def GenerateKE2 (identities : Identities) (server : C.PrivateKey × C.PublicKey) (record : RegistrationRecord C)
    (oprf_key : C.OPRF.Scalar) (ke1 : KE1 C) (masking_nonce server_nonce : RBG Nn)
    (server_keyshare_seed : RBG Nseed) : Result (KE2 C × (KE3 C → Result (Vector Byte C.Nx))) := do
  let credential_response ← CreateCredentialResponse C oprf_key server.2 ke1.1 (← random masking_nonce) record
  let credentials ← CreateCleartextCredentials C server.2 record.1 identities
  let (auth_response, s) ←
    AuthServerRespond C credentials server.1 record.1 ke1 credential_response server_nonce server_keyshare_seed
  return ((credential_response, auth_response), AuthServerFinalize C s)

/-- 6, Figure 2: the parties on the wire. -/
def Client.login (password : PrivateInput) (identities : Identities) (blind : C.OPRF.RandomScalar)
    (client_nonce : RBG Nn) (client_keyshare_seed : RBG Nseed) :
    Result (Bytes × (Bytes → Result (Bytes × Vector Byte C.Nx × Vector Byte C.Nh))) := do
  let (ke1, next) ← GenerateKE1 C password none blind client_nonce client_keyshare_seed
  return (encode ke1, fun ke2 => do Prod.map (encode ·) id <$> next identities (← receive (KE2 C) ke2))

def Server.login (identities : Identities) (server : C.PrivateKey × C.PublicKey) (record : RegistrationRecord C)
    (credential_identifier : Bytes) (oprf_seed : Vector Byte C.Nh) (masking_nonce server_nonce : RBG Nn)
    (server_keyshare_seed : RBG Nseed) (ke1 : Bytes) : Result (Bytes × (Bytes → Result (Vector Byte C.Nx))) := do
  let (ke2, next) ← GenerateKE2 C identities server record (← oprf_key C oprf_seed credential_identifier)
    (← receive (KE1 C) ke1) masking_nonce server_nonce server_keyshare_seed
  return (encode ke2, fun ke3 => do next (← receive (KE3 C) ke3))

/-! ## 6.4.1 The groups -/

/-- 6.4.1.1, 6.4.1.2, 10.7: a group of RFC 9497, where `Decode` also validates. -/
def primeOrder (G : Ciphersuite) (Decode : Vector Byte G.Ne → Option G.Element) : Group where
  Nsk := G.Ns
  Npk := G.Ne
  Ndh := G.Ne
  DeriveDiffieHellmanKeyPair seed := do
    let (k, A) ← orRaise (DeriveKeyPair G (CreateContextString modeOPRF G.identifier) seed
      ⟨ascii "OPAQUE-DeriveDiffieHellmanKeyPair", by decide⟩) .DeriveKeyPairError
    return (G.SerializeScalar k, ← G.SerializeElement A)
  DiffieHellman k B := do
    let Z := (← orRaise (G.DeserializeScalar k) .DeserializeError) * (← orRaise (Decode B) .publicKey)
    if Z == G.Identity then throw .publicKey else G.SerializeElement Z
  valid B := (Decode B).isSome

/-- 6.4.1.1. -/
def ristretto255 : Group :=
  open Rfc9496.ristretto255 in
  primeOrder ristretto255.suite fun B => (Decode B.toList).filter (!Equals · identity)

/-- 6.4.1.2. -/
def P256 : Group :=
  primeOrder P256.suite fun B => do
    some <$> Sp80056a.ECC.partialValidation Sp800186.P256 (← Sec1.octetsToPoint Sp800186.P256.toCurve B.toList).val

/-- 6.4.1.3: the scalar that X25519 takes from `seed`. -/
def clamped (seed : Vector Byte 32) : Vector Byte 32 := bytesLE (.ofNat (8 * 32) (Rfc7748.decodeScalar25519 seed))

/-- 6.4.1.3, where `k` maps the seed to the private key: `clamped` or the identity. -/
def curve25519 (k : Vector Byte 32 → Vector Byte 32 := clamped) : Group where
  Nsk := 32
  Npk := 32
  Ndh := 32
  DeriveDiffieHellmanKeyPair seed := .ok (k seed, Rfc7748.X25519 (k seed) Rfc7748.base25519)
  DiffieHellman k B := orRaise (Rfc7748.sharedSecret25519 k B) .publicKey
  valid _ := true

/-! ## 7 Configurations -/

/-- 7. -/
def HKDF (H : Hash) : KDF where
  Nx := H.L
  Extract salt ikm := if h : _ then some (Rfc5869.HKDF_Extract H salt ikm h) else none
  Expand prk info L := if h : _ ∧ _ then some (Rfc5869.HKDF_Expand H prk info L h.1 h.2) else none

def HMAC (H : Hash) (key msg : Bytes) : Option (Vector Byte H.L) :=
  if h : _ then some (Rfc2104.HMAC H key msg h) else none

def Argon2id (T : Nat) (m : Nat := 2 ^ 21) (msg : Bytes) : Option Bytes :=
  if h : _ then some (Rfc9106.Argon2
    { P := msg, S := zeroes 16, p := 4, T, m, t := 1, v := 0x13, K := [], X := [], y := 2, range := h }) else none

def scrypt (N : Nat := 32768) (msg : Bytes) : Option Bytes :=
  if h : _ ∧ _ then some (Rfc7914.scrypt msg (zeroes 16) N 8 1 32 h.1 h.2) else none

/-- 7, C: a configuration whose KDF, MAC and Hash come from one hash function. -/
def configuration (OPRF : Ciphersuite) (H : Hash) (KSF : Bytes → Option Bytes) (Group : Group) (Context : Bytes) :
    Configuration :=
  { HKDF H, Group with OPRF, Nm := H.L, MAC := HMAC H, Nh := H.L, Hash := Sec1.hash H, Stretch := KSF, Context }

/-- 7: the recommended configurations. -/
def recommended : List (Bytes → Configuration) := open Fips180 in [
  configuration ristretto255.suite SHA512.bytes (Argon2id 64) ristretto255,
  configuration P256.suite SHA256.bytes (Argon2id 32) P256,
  configuration P256.suite SHA256.bytes scrypt P256]

/-- 7: the first consideration, as written and as the lengths that the functions ask of `Expand` require. -/
def KeysFit : Prop := C.Npk ≤ 255 * C.Nx ∧ C.Nsk ≤ 255 * C.Nx
def OutputsFit : Prop := ∀ L ∈ [C.Nh, Nseed, C.Nok, C.Npk + Nn + C.Nm, C.Nx], L ≤ 255 * C.Nx

/-! ## B Alternate instantiations -/

/-- B.1, B.2: the preamble with another prefix, and no context. -/
def Alternate.preamble («prefix» : String) (client_identity server_identity : Bytes) (ke1 : KE1 C)
    (ke2 : CredentialResponse C × Vector Byte Nn × C.PublicKey) : Result Bytes :=
  (ascii «prefix» ++ ·) <$> transcript C client_identity server_identity ke1 ke2

/-- B.1: `u` or `s`, for the `role` "client" or "server". The `modulus` is `L` as written, or `2 ^ L`. -/
def HMQV.exponent (modulus : Nat) [NeZero modulus] (epk info : Bytes) (role : String) : Result (Fin modulus) := do
  let hashInput := List.flatten (← [epk, info, ascii role].mapM prefixed)
  return OS2IP (← C.Hash hashInput) mod modulus

/-- B.1, written additively: a party with the exponent `own`, whose peer has the exponent `peer`. -/
def HMQV.IKM (G : Rfc9497.Group) (esk sk : G.Scalar) (own : Nat) (epk pk : G.Element) (peer : Nat) : G.Element :=
  (esk + .ofNat _ own * sk) * (epk + GF.ofNat G.Order peer * pk)

/-- B.2: the pairs of keys in `ikm`. -/
def SIGMA_I : List (Kind × Kind) := [(.keyshare, .keyshare)]

/-! ## C Test vectors -/

/-- C: the KSF of the vectors. -/
def Identity.Stretch (msg : Bytes) : Option Bytes := some msg

end Standards.Rfc9807Second
