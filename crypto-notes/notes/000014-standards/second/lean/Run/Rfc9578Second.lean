import Run.Rfc8017
import Run.Rfc9474
import Run.Rfc9497Second
import Standards.Rfc9578Second

/-! A failure is `fail` with its place in the list of failures. An absent value is `fail`. -/
namespace Run.Rfc9578Second
open Standards Standards.Rfc9497Second Standards.Rfc9578Second
open Run.Rfc9497Second (upto rbg scalar nonZero element keys)

def failure : Failure → List Value
  | .random => [.fail, .int 0]
  | .unprocessable => [.fail, .int 1]
  | .malformed => [.fail, .int 2]
  | .oprf e => .fail :: .int 3 :: Rfc9497Second.failure e
  | .blindRsa => [.fail, .int 4]

def result (x : Except Failure (List Value)) : Option (List Value) := some (match x with | .ok v => v | .error e => failure e)

def tokenType : Value → Option TokenType
  | .int i => [TokenType.voprf, .blindRsa].find? fun t => (t.value : Int) = i
  | _ => none

def variant : Value → Option Public.Variant
  | .int 48 => some .pss
  | .int 0 => some .pssZero
  | _ => none

def key : Value → Option Public.Key
  | .bytes x => Public.Key.decode x
  | _ => none

def directoryKeys : List Value → Option (List DirectoryKey)
  | [] => some []
  | .int (.ofNat t) :: .bytes k :: .fail :: rest => (⟨t, k, none⟩ :: ·) <$> directoryKeys rest
  | .int (.ofNat t) :: .bytes k :: .int (.ofNat n) :: rest => (⟨t, k, some n⟩ :: ·) <$> directoryKeys rest
  | _ => none

def issuerKeys : List Value → Option (List (Public.Key × Rfc8017.PrivateKey))
  | [] => some []
  | K :: n :: d :: rest => do some ((← key K, ← Rfc8017.privateKey [n, d]) :: (← issuerKeys rest))
  | _ => none

instance (t c) : Decidable (Matches t c) := by unfold Matches; infer_instance
instance (k τ) : Decidable (Private.Valid k τ) := (inferInstance : DecidableEq (Option (Vector Byte 48))) _ _
instance (k τ) : Decidable (Public.Valid k τ) := by unfold Public.Valid; infer_instance
instance (V k τ) : Decidable (Public.ValidFor V k τ) := by unfold Public.ValidFor; infer_instance

def ops : List Op := [
  ("types", fun
    | [t] => do let t ← tokenType t; some [.bytes t.bytes, .int t.Nk, .int t.Nid]
    | _ => none),
  ("challenge", fun
    | [.bytes x] => some ((TokenChallenge.read.all x).elim [.fail] fun c =>
      [.int c.tokenType, .bytes c.issuerName.val, c.redemptionContext.elim .fail (.bytes ·), .bytes c.originInfo, .bytes c.encode])
    | _ => none),
  ("input", fun
    | [.int (.ofNat n), name, .bytes context, origin, nonce, .bytes id] => do
      let (t, name) := (← tokenType (.int n), ← upto _ name)
      let c : TokenChallenge ← if h : n < 2 ^ 16 ∧ name.val ≠ [] then
        some ⟨⟨n, h.1⟩, ⟨name, h.2⟩, vector? 32 context, ← upto _ origin⟩ else none
      result ((fun a => [.bytes a.encode]) <$> tokenInput t c.encode (← vector? _ id) (← rbg _ nonce))
    | _ => none),
  ("matches", fun | [t, c] => do some [.bits [decide (Matches (← tokenType t) (← upto _ c))]] | _ => none),
  ("token", fun
    | [t, .bytes x] => do
      some (((Token.read (← tokenType t)).all x).elim [.fail] fun τ =>
        [.bytes τ.nonce, .bytes τ.challengeDigest, .bytes τ.tokenKeyId, .bytes τ.authenticator, .bytes τ.encode])
    | _ => none),
  ("preferred", fun
    | t :: .int (.ofNat now) :: rest => do
      some [((Directory.mk "" (← directoryKeys rest)).preferred (← tokenType t) now).elim .fail (.bytes ·.tokenKey)]
    | _ => none),
  ("private.keys", fun | [seed] => do result (keys P384.suite <$> Private.generateKeys (← rbg _ seed)) | _ => none),
  ("private.request", fun
    | [pk, c, nonce, blind] => do
      result ((fun s => [.bytes s.request]) <$>
        Private.begin (← element P384.suite pk) (← upto _ c) (← rbg _ nonce) (← nonZero P384.suite blind))
    | _ => none),
  ("private.respond", fun
    | .bytes request :: r :: sks => do
      result ((fun x => [.bytes x]) <$> Private.respond ((← sks.mapM (scalar P384.suite)).map P384.suite.keyPair) request
        (← nonZero P384.suite r))
    | _ => none),
  ("private.finalize", fun
    | [pk, c, nonce, blind, .bytes response] => do
      let s := Private.begin (← element P384.suite pk) (← upto _ c) (← rbg _ nonce) (← nonZero P384.suite blind)
      result do return [.bytes (← (← s).finalize response).encode]
    | _ => none),
  ("private.valid", fun
    | [sk, .bytes τ] => do some [.bits [decide (Private.Valid (← scalar P384.suite sk) (← (Token.read _).all τ))]]
    | _ => none),
  ("public.key", fun
    | [K] => some ((key K).elim [.fail] fun K =>
      [.int K.pkI.n.val, .int K.pkI.e.val, .bits [K.null.1, K.null.2], .bytes K.tokenKeyId])
    | _ => none),
  ("public.request", fun
    | [V, K, c, nonce, salt, r] => do
      let (V, K) := (← variant V, ← key K)
      result ((fun s => [.bytes s.request]) <$>
        Public.begin V K (← upto _ c) (← rbg _ nonce) (← rbg _ salt) (← Rfc9474.blind _ r))
    | _ => none),
  ("public.respond", fun
    | .bytes request :: rest => do result ((fun x => [.bytes x]) <$> Public.respond (← issuerKeys rest) request)
    | _ => none),
  ("public.finalize", fun
    | [V, K, c, nonce, salt, r, .bytes response] => do
      let (V, K) := (← variant V, ← key K)
      let s := Public.begin V K (← upto _ c) (← rbg _ nonce) (← rbg _ salt) (← Rfc9474.blind _ r)
      result do return [.bytes (← (← s).finalize response).encode]
    | _ => none),
  ("public.valid", fun
    | [K, .bytes τ] => do
      let (K, τ) := (← key K, ← (Token.read _).all τ)
      some [.bits [decide (Public.Valid K τ), decide (Public.ValidFor .pss K τ), decide (Public.ValidFor .pssZero K τ)]]
    | _ => none)]

end Run.Rfc9578Second
