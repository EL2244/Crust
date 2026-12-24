import Run.Rfc9497
import Standards.Rfc9807Second

/-! The name of an operation begins with the OPRF and the group, and its first arguments are the KSF (0 for the
identity, and otherwise the cost of scrypt) and the context. An identity that is nil is written 0, and an error is
`fail` followed by its number. -/
namespace Run.Rfc9807Second
open Standards Standards.Fips180 Standards.Rfc9497 Standards.Rfc9807Second Run.Rfc8017

abbrev Reader := StateT (List Value) Option

def read {α : Type} (f : Value → Option α) : Reader α
  | x :: rest => (f x).map (·, rest)
  | [] => none
def bytes : Reader Bytes := read fun | .bytes x => some x | _ => none
def nat : Reader Nat := read fun | .int (.ofNat n) => some n | _ => none
def wire (α : Type) {n : Nat} [Wire α n] : Reader α := do decode <$> vector? n (← bytes)
def vec (n : Nat) := wire (Vector Byte n)
def draw (n : Nat) : Reader (RBG n) := read (rbg n)
def orNil : Reader (Option Bytes) := read fun | .bytes x => some (some x) | .int 0 => some none | _ => none
def identities : Reader Identities := do return ⟨← orNil, ← orNil⟩
def string : Reader String := do return .ofList ((← bytes).map fun b => .ofNat b.toNat)
def password := read Rfc9497.input

def number : Error → Int
  | .InvalidInputError => 1 | .DeserializeError => 2 | .DeriveKeyPairError => 3 | .EnvelopeRecoveryError => 4
  | .ServerAuthenticationError => 5 | .ClientAuthenticationError => 6 | .size => 7 | .publicKey => 8 | .limit => 9
  | .random => 10

def out : Result (List Bytes) → List Value
  | .ok x => x.map .bytes
  | .error e => [.fail, .int (number e)]
def one {n : Nat} (x : Result (Vector Byte n)) : List Value := out (([·.toList]) <$> x)
def op (name : String) (f : Reader (List Value)) : Op :=
  (name, fun args => do
    let (r, []) ← f args | none
    some r)

instance (C) : Decidable (KeysFit C) := by unfold KeysFit; infer_instance
instance (C) : Decidable (OutputsFit C) := by unfold OutputsFit; infer_instance

def family (name : String) (OPRF : Ciphersuite) (H : Hash) (G : Rfc9807Second.Group) : List Op :=
  List.map (fun ((s, f) : String × (Configuration → Reader (List Value))) => op (name ++ "-" ++ s) do
    let N ← nat
    f (configuration OPRF H (if N = 0 then Identity.Stretch else scrypt N) G (← bytes))) [
  ("sizes", fun C => pure <| [C.Nh, C.Npk, C.Nsk, C.Nm, C.Nx, C.Nok].map fun n : Nat => .int n),
  ("derive", fun C => do return out ((fun (k, A) => [k, A]) <$> C.DeriveDiffieHellmanKeyPair (← vec _))),
  ("keyshare", fun C => do return one (Prod.snd <$> C.keyPair (← vec _))),
  ("DH", fun C => do return one (C.DiffieHellman (← vec _) (← vec _))),
  ("validate", fun C => do return out ((fun _ => []) <$> C.validate (← vec _))),
  ("oprf_key", fun C => do return one (C.OPRF.SerializeScalar <$> oprf_key C (← vec _) (← bytes))),
  ("randomized_password", fun C => do
    return one (randomized_password C (← password) (← read (Rfc9497.random _)) (← vec _))),
  ("auth_key", fun C => do return [octets (auth_key C (← vec _) (← vec _))]),
  ("message", fun C => do
    let (nonce, S, U, ids) := (← vec Nn, ← vec C.Npk, ← vec C.Npk, ← identities)
    return out (([nonce ++ ·.encode]) <$> CreateCleartextCredentials C S U ids) ++
      out (([·]) <$> Store.message nonce S (ids.server.getD S) (ids.client.getD U)) ++
      out (([·]) <$> Omitted.message nonce S ids)),
  -- Whether the tag of an envelope is the MAC of the message of 10.3.
  ("omitted", fun C => do
    let (key, (nonce, tag), S, ids) := (← bytes, ← wire (Envelope C), ← bytes, ← identities)
    return [bool ((Omitted.message nonce S ids).toOption.bind (C.MAC key) = some tag)]),
  ("Store-again", fun C => do
    let (x, S, ids) := (← vec _, ← vec _, ← identities)
    let draws ← ((← getModify fun _ => []).mapM (rbg Nn) : Option _)
    return out ((fun (r, k) => [encode r, k]) <$> (← again (Store C x S ids) (draws[·]?.join)))),
  ("Recover", fun C => do
    let c := Recover C (← vec _) (← vec _) (← identities) (← wire _)
    return out ((fun c => [c.client.2, c.cleartext_credentials.encode, c.export_key]) <$> c)),
  ("register", fun C => do
    let client := Client.register C (← password) (← identities) (← read (Rfc9497.random _)) (← draw _)
    let server := Server.register C (← vec _) (← bytes) (← vec _)
    return out do
      let (request, client) ← client
      let (response, server) ← server request
      let (record, export_key) ← client response
      return [request, response, record, encode (← server record), export_key]),
  ("client-register", fun C => do
    let client := Client.register C (← password) (← identities) (← read (Rfc9497.random _)) (← draw _)
    let response ← bytes
    return out do let (record, export_key) ← (← client).2 response; return [record, export_key]),
  ("server-register", fun C => do
    let server := Server.register C (← vec _) (← bytes) (← vec _) (← bytes)
    let record ← bytes
    return out do return [encode (← (← server).2 record)]),
  ("fake", fun C => do return [.bytes (encode (fake C (← vec _) (← vec _)))]),
  ("fake-generate", fun C => do return one (encode <$> fake.generate C (← draw _) (← draw _))),
  ("login", fun C => do
    let (password, ids) := (← password, ← identities)
    let client := Client.login C password ids (← read (Rfc9497.random _)) (← draw _) (← draw _)
    let server := Server.login C ids (C.DiffieHellman (← vec _), ← vec _) (← wire _) (← bytes) (← vec _)
      (← draw _) (← draw _) (← draw _)
    return out do
      let (ke1, client) ← client
      let (ke2, server) ← server ke1
      let (ke3, session_key, export_key) ← client ke2
      return [ke1, ke2, ke3, export_key, session_key, ← server ke3]),
  ("client-login", fun C => do
    let client := Client.login C (← password) (← identities) (← read (Rfc9497.random _)) (← draw _) (← draw _)
    let ke2 ← bytes
    return out do let (ke3, session_key, export_key) ← (← client).2 ke2; return [ke3, export_key, session_key]),
  ("client-backup", fun C => do
    let client := GenerateKE1 C (← password) (some (← vec _)) (← read (Rfc9497.random _)) (← draw _) (← draw _)
    let (ids, ke2) := (← identities, ← wire _)
    return out do let (ke3, session_key, export_key) ← (← client).2 ids ke2; return [ke3, export_key, session_key]),
  -- KE2, and then the answer to KE3 if there is one.
  ("server-login", fun C => do
    let server := Server.login C (← identities) (C.DiffieHellman (← vec _), ← vec _) (← wire _) (← bytes) (← vec _)
      (← draw _) (← draw _) (← draw _) (← bytes)
    match ← orNil with
    | none => return out (([·.1]) <$> server)
    | some ke3 => return one do (← server).2 ke3),
  -- The keys of a session, from the private keys of the server.
  ("keys", fun C => do
    let (ids, seed, key, S, U) := (← identities, ← vec _, ← vec _, ← vec C.Npk, ← vec C.Npk)
    let (ke1, (response, nonce, keyshare, _)) := (← wire (KE1 C), ← wire (KE2 C))
    return out do
      let ikm ← ikm C (threeDH.map Prod.swap) (Kind.choose (← C.keyPair seed).1 (C.DiffieHellman key))
        (Kind.choose ke1.2.2 U)
      let preamble ← Preamble C (ids.client.getD U) (ids.server.getD S) ke1 (response, nonce, keyshare)
      return [← handshake_secret C ikm preamble, ← Km2 C ikm preamble, ← Km3 C ikm preamble]),
  ("Expand-Label", fun C => do return one (Expand_Label C (← bytes) (← string) (← bytes) (← nat))),
  ("Preamble", fun C => do return out (([·]) <$> Preamble C (← bytes) (← bytes) (← wire _) (← wire _))),
  ("alternate", fun C => do
    return out (([·]) <$> Alternate.preamble C (← string) (← bytes) (← bytes) (← wire _) (← wire _))),
  ("exponent", fun C => do
    let m + 1 ← nat | failure
    match HMQV.exponent C (m + 1) (← bytes) (← bytes) (← string) with
    | .ok u => return [.int u.val]
    | .error e => return out (.error e)),
  ("HMQV", fun C => do
    let (scalar, element) := (read (Rfc9497.scalar C.OPRF), read (Rfc9497.element C.OPRF))
    return [Rfc9497.outElement _ (HMQV.IKM _ (← scalar) (← scalar) (← nat) (← element) (← element) (← nat))]),
  ("SIGMA-I", fun C => do
    let own := Kind.choose (C.DiffieHellman (← vec _)) (C.DiffieHellman (← vec _))
    return out (([·]) <$> ikm C SIGMA_I own (Kind.choose (← vec _) (← vec _))))]

/-- Curve25519 with a derivation that fails on seeds that begin with an even byte. -/
def rare : Rfc9807Second.Group := { curve25519 with
  DeriveDiffieHellmanKeyPair seed :=
    if seed[0] &&& 1 = 0 then .error .DeriveKeyPairError else curve25519.DeriveDiffieHellmanKeyPair seed }

def ops : List Op :=
  family "ristretto255-ristretto255" ristretto255.suite SHA512.bytes ristretto255 ++
  family "ristretto255-curve25519" ristretto255.suite SHA512.bytes curve25519 ++
  family "ristretto255-unclamped" ristretto255.suite SHA512.bytes (curve25519 id) ++
  family "P256-P256" P256.suite SHA256.bytes P256 ++
  family "P256-curve25519" P256.suite SHA256.bytes curve25519 ++
  family "P256-rare" P256.suite SHA256.bytes rare ++
  family "rare-ristretto255" Rfc9497.rare SHA512.bytes (primeOrder Rfc9497.rare Rfc9497.rare.DeserializeElement) ++ [
  op "Argon2id" do return [(Argon2id (← nat) (← nat) (← bytes)).elim .fail .bytes],
  op "scrypt" do return [(scrypt (← nat) (← bytes)).elim .fail .bytes],
  op "recommended" do
    let i ← nat
    recommended[i]?.elim failure fun C => let C := C []
      pure [.bytes C.OPRF.identifier, .int C.Nh, .int C.Npk, bool (KeysFit C), bool (OutputsFit C)],
  op "recommended-Stretch" do
    let (i, msg) := (← nat, ← bytes)
    recommended[i]?.elim failure fun C => pure [((C []).Stretch msg).elim .fail .bytes],
  op "fit" do
    let G := { curve25519 with Nsk := ← nat, Npk := ← nat, DeriveDiffieHellmanKeyPair _ := .error .limit,
                               DiffieHellman _ _ := .error .limit, valid _ := true }
    let C := configuration P256.suite SHA256.bytes Identity.Stretch G []
    return [bool (KeysFit C), bool (OutputsFit C)]]

end Run.Rfc9807Second
