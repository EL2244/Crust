import Standards.Rfc7518Second

/-!
# RFC 8037, CFRG ECDH and Signatures in JOSE (January 2017), second text

A subtype of key either signs or agrees, and each use is a partial function of the subtype.
-/
namespace Standards.Rfc8037Second
open Rfc7515Second Rfc7516Second Rfc7518Second Json
open Rfc8032 (Equation)

variable {V : Type} [Json V]

/-! ## 2 Key type "OKP" -/

/-- 2: the subtypes of 3.1 and 3.2, with the length of their keys. -/
inductive Subtype
  | Ed25519 | Ed448 | X25519 | X448
  deriving DecidableEq

def Subtype.named : Format String Subtype := .among (all := [Ed25519, Ed448, X25519, X448]) fun
  | Ed25519 => "Ed25519"
  | Ed448 => "Ed448"
  | X25519 => "X25519"
  | X448 => "X448"

abbrev Subtype.octets : Subtype → Nat
  | Ed25519 | X25519 => 32
  | Ed448 => 57
  | X448 => 56

abbrev Subtype.Octets (c : Subtype) := Vector Byte c.octets

/-- 2: a public key, with `d` a private key. -/
structure OKP where
  crv : Subtype
  x : crv.Octets
  d : Option crv.Octets

def OKP.members : Format (Members V) OKP where
  write K := kty.write "OKP" ++ (required "crv" (string ≫ Subtype.named)).write K.crv ++
    (required "x" (encoded ≫ .length _)).write K.x ++ (optional "d" (encoded ≫ .length _)).write K.d
  read m := do
    guard ((← kty.read m) = "OKP")
    let crv ← (required "crv" (string ≫ Subtype.named)).read m
    return ⟨crv, ← (required "x" (encoded ≫ .length _)).read m, ← (optional "d" (encoded ≫ .length _)).read m⟩

/-- 2: the input of the hash function in a JWK Thumbprint, and the thumbprint. -/
def OKP.canonical (K : OKP) : String :=
  "{\"crv\":\"" ++ Subtype.named.write K.crv ++ "\",\"kty\":\"OKP\",\"x\":\"" ++ ascii.write (BASE64URL K.x) ++ "\"}"

def OKP.thumbprint (K : OKP) (H : Hash) (h : (UTF8 K.canonical).length < H.max) : Vector Byte H.L :=
  H (UTF8 K.canonical) h

/-! ## 3 Algorithms -/

/-- 3.1: an EdDSA variant, on messages that it accepts. -/
structure Variant (n : Nat) where
  publicKey : Vector Byte n → Vector Byte n
  sign : Vector Byte n → Bytes → Result (Vector Byte (2 * n))
  verify : Equation → Vector Byte n → Bytes → Vector Byte (2 * n) → Result Bool

open Rfc8032 in
def Subtype.variant : (c : Subtype) → Result (Variant c.octets)
  | Ed25519 => pure {
      publicKey := Ed25519.publicKey
      sign d M := if h : Ed25519.Short M then pure (Ed25519.sign .Ed25519 d M) else throw .tooLong
      verify e x M S := if h : Ed25519.Short M then pure (Ed25519.verify e .Ed25519 x M S) else throw .tooLong}
  | Ed448 => pure {
      publicKey := Ed448.publicKey
      sign d M := pure (Ed448.sign (.Ed448 ⟨[], by decide⟩) d M)
      verify e x M S := pure (Ed448.verify e (.Ed448 ⟨[], by decide⟩) x M S)}
  | _ => throw .noKey

/-- 3.1.1. -/
def OKP.sign (K : OKP) (input : Bytes) : Result Bytes := do
  let EdDSA ← K.crv.variant
  let d ← require .noKey K.d
  ensure .noKey (K.x = EdDSA.publicKey d)
  EdDSA.sign d input

/-- 3.1.2. -/
def OKP.validate (e : Equation) (K : OKP) (input signature : Bytes) : Result Unit := do
  let EdDSA ← K.crv.variant
  ensure .invalid (← EdDSA.verify e K.x input (← sized .invalid _ signature))

/-- 3.2: the ECDH function and the standard base point. -/
def Subtype.function : (c : Subtype) → Result ((c.Octets → c.Octets → c.Octets) × c.Octets)
  | X25519 => pure (Rfc7748.X25519, Rfc7748.base25519)
  | X448 => pure (Rfc7748.X448, Rfc7748.base448)
  | _ => throw .noKey

/-- 3.2.1: `Z`. A party that `checks` refuses the all-zero value (RFC 7748, 6). -/
def ECDH (checks : Bool) (K : OKP) (h : Object V) (role : Role) : Result Bytes := do
  let ⟨c, x, none⟩ ← parameter (epk ≫ OKP.members) h | throw .notUnderstood
  if same : K.crv = c then
    let (f, base) ← c.function
    let Z ← match role with
      | .producer coins => do
        let d ← require .noRandomness (coins.octets c.octets)
        ensure .malformed (x = f d base)
        pure (f d (same ▸ K.x))
      | .recipient => do pure (f (← require .noKey (same ▸ K.d)) x)
    ensure .invalid (checks → Z ≠ .replicate _ 0)
    return Z
  else throw .noKey

/-! ## 5 The registries with the additions -/

/-- 5: the key types. -/
abbrev Key := Rfc7518Second.Key ⊕ OKP

def Key.members : Format (Members V) Key where
  write := Sum.elim Rfc7518Second.Key.members.write OKP.members.write
  read m := .inl <$> Rfc7518Second.Key.members.read m <|> .inr <$> OKP.members.read m

def Key.okp (key : Key) : Result OKP := require .noKey key.getRight?
def Key.other (key : Key) : Result Rfc7518Second.Key := require .noKey key.getLeft?

/-- 5: the algorithms. -/
def signer (coins : Coins) (key : Result Key) : Signer V := fun alg h input =>
  if ascii.write alg = "EdDSA" then do (← (← key).okp).sign input
  else Rfc7518Second.signer coins (key >>= Key.other) alg h input

def validator (e : Equation) (key : Object V → Result Key) (acceptsEdDSA : Bool := true)
    (acceptable : Signature → Bool := (· ≠ .none)) : Validator V := fun alg h input signature =>
  if ascii.write alg = "EdDSA" then do
    ensure .notUnderstood acceptsEdDSA
    (← (← key h).okp).validate e input signature
  else Rfc7518Second.validator (key · >>= Key.other) acceptable alg h input signature

def keying (checks : Bool) (role : Role) (key : Object V → Result Key) (acceptable : Management → Bool := fun _ => true) :
    Keying V := fun alg h keyLength => do
  let a ← supported Management.named alg
  ensure .notUnderstood (acceptable a)
  match ← key h, a with
  | .inl K, _ => a.mode role K h keyLength
  | .inr K, .ECDH_ES wrapping => return ECDH_ES (ECDH checks K h role) h keyLength role wrapping
  | .inr _, _ => throw .noKey

end Standards.Rfc8037Second
