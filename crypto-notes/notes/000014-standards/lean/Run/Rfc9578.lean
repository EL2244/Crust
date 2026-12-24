import Run.Rfc4648
import Run.Rfc9497
import Standards.Rfc9578

/-! Structures are written as their encodings. A token type is its three numbers. Scalars and elements are as in
`Run.Rfc9497`. An RSA public key is `n e`, and a list of key pairs `n e d` comes last. Its encoding has no NULL unless
two more numbers say where. -/
namespace Run.Rfc9578
open Standards Standards.Rfc9578 Run.Rfc8017 Run.Rfc9497
open Rfc9846 (decode)

def tokenType : List Value → Option TokenType
  | [.int (.ofNat v), .int (.ofNat k), .int (.ofNat i)] => some ⟨.ofNat 16 v, k, i⟩
  | _ => none

def authenticatorInput (T : TokenType) (X : Bytes) : Option (AuthenticatorInput T) := do
  return (← decode (Token.read T) (X ++ .replicate T.Nk 0)).toAuthenticatorInput

def groups {α : Type} (n : Nat) (f : List Value → Option α) (x : List Value) : Option (List α) :=
  (List.range (x.length / n)).mapM fun i => f ((x.drop (n * i)).take n)

def issuerKey (n e : Value) (null := (false, false)) : Option BlindRSA.IssuerPublicKey := do
  let pk ← publicKey [n, e]
  if h : _ then some ⟨pk, h, null⟩ else none

open BlindRSA in
def variant (name : String) (V : Variant) : List Op := [
  ("BlindRSA-request-" ++ name, fun
    | [n, e, .bytes challenge, nonce, salt, .int (.ofNat r)] => do
      let pk ← issuerKey n e
      if h : _ then
        orFail (request V pk challenge (← rbg 32 nonce) (← rbg _ salt) ⟨r, h⟩) fun (x, s) =>
          [.bytes x.encode, .bytes s.token_input.encode, .int s.blind_inv]
      else none
    | _ => none),
  ("BlindRSA-finalize-" ++ name, fun
    | [n, e, .bytes x, .int (.ofNat inv), .bytes response] => do
      orFail (finalize V (← issuerKey n e) ⟨← authenticatorInput _ x, inv⟩ response) ([.bytes ·.encode])
    | _ => none)]

def ops : List Op :=
  let G := VOPRF.G
  variant "PSS" .PSS ++ variant "PSSZERO" .PSSZERO ++ [
  ("types", fun
    | [] => some ([VOPRF.tokenType, BlindRSA.tokenType].flatMap fun T => [.int T.Value.toNat, .int T.Nk, .int T.Nid])
    | _ => none),
  ("registry", fun
    | [] => some (registry.flatMap fun x => [.int x.Value.toNat, Run.Rfc4648.showText x.Name, .int x.Nk, .int x.Nid,
      bool x.PubliclyVerifiable, bool x.PublicMetadata, bool x.PrivateMetadata])
    | _ => none),
  ("names", fun
    | [] => some ([directoryLocation, directoryMediaType, requestMediaType, responseMediaType].map Run.Rfc4648.showText)
    | _ => none),
  ("PermittedNames", fun
    | [.bytes a, .bytes c, .bytes origin] => do
      let x : TokenChallenge VOPRF.tokenType ← if h : _ ∧ _ then some ⟨⟨a, h.1⟩, ⟨[], by simp⟩, ⟨c, h.2⟩, by simp⟩ else none
      some [@bool (x.PermittedNames origin) (by unfold TokenChallenge.PermittedNames; infer_instance)]
    | _ => none),
  ("RecommendedUse", fun
    | .int (.ofNat now) :: t => do
      let key : TokenKey := ⟨0, [], ← match t with | [] => some none | [.int (.ofNat t)] => some (some t) | _ => none⟩
      some [@bool (key.RecommendedUse now) (by unfold TokenKey.RecommendedUse; infer_instance)]
    | _ => none),
  ("TokenChallenge", fun
    | .bytes X :: T => do
      orFail (decode (TokenChallenge.read (← tokenType T)) X) fun x =>
        [.bytes x.issuer_name, .bytes x.redemption_context, .bytes x.origin_info, .bytes x.encode]
    | _ => none),
  -- From the fields of a challenge.
  ("AuthenticatorInput", fun
    | .bytes a :: .bytes b :: .bytes c :: .bytes nonce :: .bytes id :: T => do
      let T ← tokenType T
      let x : TokenChallenge T ← if h : _ ∧ _ ∧ _ ∧ (b.length = 0 ∨ b.length = 32) then
        some ⟨⟨a, h.1⟩, ⟨b, h.2.1⟩, ⟨c, h.2.2.1⟩, h.2.2.2⟩ else none
      some [.bytes (AuthenticatorInput.encode (T := T) ⟨← vector? _ nonce, ← SHA256 x.encode, ← vector? _ id⟩)]
    | _ => none),
  ("Matches", fun | .bytes X :: T => do some [bool (Matches (← tokenType T) X)] | _ => none),
  -- Of a list of key identifiers.
  ("NoCollision", fun x => do
    let keys ← x.mapM fun | .bytes id => do some ((), ← vector? 32 id) | _ => none
    some [bool (NoCollision some keys)]),
  ("token-key", fun | [.bytes x] => some [Run.Rfc4648.showText (TokenKey.base64url ⟨0, x, none⟩)] | _ => none),
  ("PermittedEncoding", fun
    | [.int (.ofNat v), .bytes x] =>
      let key : TokenKey := ⟨.ofNat 16 v, x, none⟩
      some [@bool key.PermittedEncoding (by unfold TokenKey.PermittedEncoding; infer_instance)]
    | _ => none),
  ("Token", fun
    | .bytes X :: T => do
      orFail (decode (Token.read (← tokenType T)) X) fun x => [.bytes x.nonce, .bytes x.challenge_digest,
        .bytes x.token_key_id, .bytes x.authenticator, .bytes x.toAuthenticatorInput.encode, .bytes x.encode]
    | _ => none),
  ("TokenRequest", fun
    | .bytes X :: .int (.ofNat N) :: T => do
      orFail (decode (TokenRequest.read (← tokenType T) N) X) fun x =>
        [.int x.truncated_token_key_id.toNat, .bytes x.blinded_msg, .bytes x.encode]
    | _ => none),
  -- Each key is its type, its value and the time, or fail if it has none.
  ("preferredKey", fun
    | .int (.ofNat v) :: .int (.ofNat now) :: keys => do
      let keys ← groups 3 (fun
        | [.int (.ofNat v), .bytes x, .int (.ofNat t)] => some ⟨.ofNat 16 v, x, some t⟩
        | [.int (.ofNat v), .bytes x, .fail] => some ⟨.ofNat 16 v, x, none⟩
        | _ => none) keys
      orFail (preferredKey ⟨.ofNat 16 v, 0, 0⟩ keys now) ([.bytes ·.token_key])
    | _ => none),
  ("VOPRF-generateKeys", fun
    | [seed] => do orFail (VOPRF.generateKeys (← rbg _ seed)) fun (sk, pk) => [outScalar G sk, outElement G pk]
    | _ => none),
  ("VOPRF-token_key_id", fun | [pk] => do some [octets (VOPRF.token_key_id (← element G pk))] | _ => none),
  ("VOPRF-request", fun
    | [pk, .bytes challenge, nonce, blind] => do
      orFail (VOPRF.request (← element G pk) challenge (← rbg 32 nonce) (← random G blind)) fun (x, s) =>
        [.bytes x.encode, .bytes s.token_input.encode, outScalar G s.blind, outElement G s.blinded_element]
    | _ => none),
  ("VOPRF-respond", fun
    | .bytes request :: r :: keys => do
      let keys ← groups 2 (fun | [sk, pk] => do some (← scalar G sk, ← element G pk) | _ => none) keys
      orFail (VOPRF.respond keys request (← random G r)) ([.bytes ·.encode])
    | _ => none),
  ("VOPRF-finalize", fun
    | [pk, .bytes x, blind, A, .bytes response] => do
      orFail (VOPRF.finalize (← element G pk) ⟨← authenticatorInput _ x, ← random G blind, ← element G A⟩ response)
        ([.bytes ·.encode])
    | _ => none),
  ("VOPRF-verify", fun
    | [sk, .bytes token] => do some [truth (VOPRF.verify (← scalar G sk) (← decode (Token.read _) token))]
    | _ => none),
  ("BlindRSA-key", fun
    | [.bytes X] => orFail (BlindRSA.decodeKey X) fun pk => ints [pk.n, pk.e] ++ [bool pk.null.1, bool pk.null.2]
    | [n, e, .int a, .int b] => orFail (issuerKey n e (a = 1, b = 1)) fun pk =>
      [(BlindRSA.encoded_key pk).elim .fail .bytes, octets (BlindRSA.token_key_id pk)]
    | _ => none),
  ("BlindRSA-respond", fun
    | .bytes request :: keys => do
      let keys ← groups 3 (fun | [n, e, d] => do some (← privateKey [n, d], ← issuerKey n e) | _ => none) keys
      some [octets (BlindRSA.respond keys request)]
    | _ => none),
  ("BlindRSA-verify", fun
    | [n, e, .bytes token] => do some [bool (BlindRSA.verify (← issuerKey n e) (← decode (Token.read _) token))]
    | _ => none)]

end Run.Rfc9578
