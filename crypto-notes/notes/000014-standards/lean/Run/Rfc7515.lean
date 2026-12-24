import Run.Rfc4648
import Standards.Rfc7518

/-! A JSON value is written as its text, and results have no whitespace and escape all but printable ASCII. An absent
value is `fail`. A list is its length and its elements. A serialization is 0 (compact), 1 (general) or 2 (flattened).
The parser below serves the vectors only, and keeps duplicate names. -/
namespace Run.Rfc7515
open Standards Standards.Rfc7515 Run.Domain Run.Rfc4648

abbrev Parser := StateT (List Char) Option

def next : Parser Char := fun | c :: r => some (c, r) | [] => none
def while' (p : Char → Bool) : Parser (List Char) := fun s => some (s.span p)
def spaces : Parser Unit := discard (while' (" \t\n\r".contains ·))
def expect (w : String) : Parser Unit := fun s => if w.toList <+: s then some ((), s.drop w.length) else none
def hex4 : Parser Nat := do (List.range 4).foldlM (fun n _ => do pure (16 * n + (← hexDigit (← next)))) 0
def digits : Parser (List Char) := do
  let d ← while' Char.isDigit
  guard (d ≠ [])
  pure d

partial def characters (done : List Char) : Parser String := do
  match ← next with
  | '"' => pure (.ofList done.reverse)
  | '\\' =>
    match ← next with
    | 'u' =>
      let u ← hex4
      if 0xD800 ≤ u ∧ u < 0xDC00 then
        expect "\\u"
        let v ← hex4
        guard (0xDC00 ≤ v ∧ v < 0xE000)
        characters (.ofNat (0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)) :: done)
      else
        guard (¬(0xDC00 ≤ u ∧ u < 0xE000))
        characters (.ofNat u :: done)
    | c => characters ((← ("\"\\/bfnrt".toList.zip "\"\\/\x08\x0c\n\r\t".toList).lookup c) :: done)
  | c => guard (c.toNat ≥ 0x20); characters (c :: done)

def number : Parser Json := fun s => do
  let (int, rest) ← (do
    let _ ← optional (expect "-")
    let d ← digits
    guard (d = ['0'] ∨ d.head? ≠ some '0')
    let fraction ← optional (expect "." *> digits)
    let exponent ← optional ((expect "e" <|> expect "E") *> optional (expect "+" <|> expect "-") *> digits)
    pure (fraction.isNone ∧ exponent.isNone : Bool) : Parser Bool) s
  let t := String.ofList (s.take (s.length - rest.length))
  if int then pure (.integer (← t.toInt?), rest) else pure (.number t, rest)

partial def separated {α : Type} (p : Parser α) (close : String) : Parser (List α) := do
  let x ← p
  (expect close *> pure [x]) <|> (expect "," *> (x :: ·) <$> separated p close)

partial def json : Parser Json := spaces *> (
  (expect "null" *> pure .null) <|> (expect "true" *> pure (.bool true)) <|> (expect "false" *> pure (.bool false)) <|>
  (expect "\"" *> .string <$> characters []) <|>
  (expect "[" *> spaces *> .array <$> ((expect "]" *> pure []) <|> separated json "]")) <|>
  (expect "{" *> spaces *> .object <$> ((expect "}" *> pure []) <|> separated (do
    pure (← spaces *> expect "\"" *> characters [] <* spaces <* expect ":", ← json)) "}")) <|> number) <* spaces

def parse (s : String) : Option Json := do
  let (v, []) ← json s.toList | none
  v

def quote (s : String) : String :=
  let u (n : Nat) := "\\u" ++ (BitVec.ofNat 16 n).toHex
  "\"" ++ String.join (s.toList.map fun c =>
    match ("\"\\\x08\x0c\n\r\t".toList.zip "\"\\bfnrt".toList).lookup c with
    | some e => s!"\\{e}"
    | none => if 0x20 ≤ c.toNat ∧ c.toNat < 0x7f then c.toString else if c.toNat < 0x10000 then u c.toNat
      else u (0xD800 + (c.toNat - 0x10000) / 0x400) ++ u (0xDC00 + c.toNat % 0x400)) ++ "\""

partial def print : Json → String
  | .null => "null"
  | .bool b => toString b
  | .integer n => toString n
  | .number t => t
  | .string s => quote s
  | .array a => "[" ++ ",".intercalate (a.map print) ++ "]"
  | .object o => "{" ++ ",".intercalate (o.map fun (n, v) => quote n ++ ":" ++ print v) ++ "}"

def maybe {α : Type} (p : Reader α) : Reader (Option α) := fun
  | .fail :: rest => some (none, rest)
  | args => (some <$> p) args
def list {α : Type} (p : Reader α) : Reader (List α) := do (List.range (← nat)).mapM fun _ => p
def anyJson : Reader Json := do parse (← text)
def object : Reader Object := do
  let .object o ← anyJson | failure
  pure o
def serialization : Reader Serialization := do [.compact, .general, .flattened][← nat]?
def showJson (v : Json) : Value := showText (print v)
def one (x : Option Bytes) : List Value := result x fun x => [.bytes x]
def outcome (x : Option (Bytes × List Bool)) : List Value := result x fun (x, b) => [.bytes x, .bits b]

/-- Whether it is strict, and the names of the extensions that it understands, unless their value is null. -/
def implementation : Reader Implementation := do
  let (strict, names) := (← flag, ← list text)
  pure ⟨parse, fun name header => name ∈ names ∧ !(header.lookup name matches some .null), strict⟩

def serialize (s : Serialization) (jws : JWS) : List Value :=
  result (match s with
    | .compact => jws.compact
    | .general => print (.object jws.general)
    | .flattened => (print <| .object ·) <$> jws.flattened) fun t => [showText t]

def read (s : Serialization) (t : String) : Option JWS :=
  match s with
  | .compact => JWS.ofCompact t
  | .general => parse t >>= Json.object? >>= JWS.ofGeneral
  | .flattened => parse t >>= Json.object? >>= JWS.ofFlattened

def interval (n k : Nat) (h : 2 ≤ n) : Sec1.Interval n := if h : _ then ⟨k, h⟩ else ⟨1, by omega⟩
def scalar (k : Nat) (crv : Rfc7518.Crv) : Sec1.Interval crv.D.n := interval _ k (by cases crv <;> decide +kernel)

/-- A JWK, the salt and the per-message secret numbers. -/
def signer : Reader (String → Bytes → IfEnds (Option Bytes)) := do
  let (jwk, salt, k) := (← maybe object, ← bytes, ← list nat)
  pure (Rfc7518.sign (jwk >>= Rfc7518.Private.ofJWK) (sized · salt) fun crv i => scalar k[i]! crv)

/-- Whether "none" is accepted, the only algorithm that is acceptable or the empty string, and JWKs. A key with
a "kid" is tried for that value only. -/
def validator : Reader Validator := do
  let (unsecured, only, keys) := (← flag, ← text, ← list object)
  pure fun header alg input signature => (only = "" ∨ only = alg) ∧ (none :: keys.map some).any fun jwk =>
    let kid (o : Object) := o.required "kid" Json.string?
    (jwk >>= kid).all (kid header = ·) ∧
      Rfc7518.validate (jwk >>= Rfc7518.Public.ofJWK) unsecured alg input signature

instance (a b c) : Decidable (PermittedTrust a b c) := by unfold PermittedTrust; infer_instance
instance (a) : Decidable (RecommendedEntropy a) := by unfold RecommendedEntropy; infer_instance
instance (a : Bool) (s) : Decidable (StringOrURI (fun _ => a) s) := by unfold StringOrURI; infer_instance
instance (a : Bool) (h) : Decidable (PermittedAlg (fun _ => a) h) := by unfold PermittedAlg; infer_instance
instance (r) (a : Bool) (s) : Decidable (RecommendedName r (fun _ => a) s) := by unfold RecommendedName; infer_instance
instance (r) (a : Bool) (s) : Decidable (PrivateName r (fun _ => a) s) := by unfold PrivateName; infer_instance
instance (a) : Decidable (PermittedTypes a) := by unfold PermittedTypes; infer_instance
instance (a : Signature) : Decidable (a.PermittedHeaders) := by unfold Signature.PermittedHeaders; infer_instance
instance (a b) : Decidable (PermittedAcceptance a b) := by unfold PermittedAcceptance; infer_instance
instance (a b) : Decidable (RecommendedIdentification a b) := by
  unfold RecommendedIdentification; infer_instance
instance (a) : Decidable (RecommendedShort a) := by unfold RecommendedShort; infer_instance
instance (a b c) : Decidable (PermittedCase a b c) := by unfold PermittedCase; infer_instance
instance (a) : Decidable (RecommendedLocations a) := by unfold RecommendedLocations; infer_instance
instance (a) : Decidable (AlgProtected a) := by unfold AlgProtected; infer_instance
instance (a b) : Decidable (AlgMatched a b) := by unfold AlgMatched; infer_instance

def ops : List Op := Rfc4648.ops ++ [
  op "StringOrURI" do
    let isURI ← flag
    pure [truth (StringOrURI (fun _ => isURI) (← text))],
  op "kid" do pure (result (kid (← object)) (·.toList.map showText)),
  op "jku" do pure (result (jku (← object)) (·.toList.map showText)),
  op "jwk" do pure (result (jwk (← object)) (·.toList.map fun o => showJson (.object o))),
  op "x5u" do pure (result (x5u (← object)) (·.toList.map showText)),
  op "typ" do pure (result (typ (← object)) (·.toList.map showText)),
  op "cty" do pure (result (cty (← object)) (·.toList.map showText)),
  op "x5c.read" do pure (result (x5c.read (← object)) (·.toList.flatten.map .bytes)),
  op "x5t.read" do pure (result (x5t.read (← object)) (·.toList.map fun X => .bytes X.toList)),
  op "x5t#S256.read" do pure (result (x5t_S256.read (← object)) (·.toList.map fun X => .bytes X.toList)),
  op "kid.agrees" do pure [truth (kid.agrees (← object) (← object))],
  op "mustUnderstand" do pure (mustUnderstand.map showText),
  op "identifying" do pure (identifying.map showText),
  op "PermittedAlg" do
    let isURI ← flag
    pure [truth (PermittedAlg (fun _ => isURI) (← object))],
  op "RecommendedName" do
    let (registry, isPublic, name) := (← list text, ← flag, ← text)
    pure [truth (RecommendedName registry (fun _ => isPublic) name), truth (PrivateName registry (fun _ => isPublic) name)],
  op "PermittedTypes" do pure [truth (PermittedTypes (← object))],
  op "PermittedHeaders" do pure (result (Signature.ofMembers (← object)) fun s => [truth s.PermittedHeaders]),
  op "PermittedAcceptance" do pure [truth (PermittedAcceptance (← list nat) (← list flag))],
  op "RecommendedIdentification" do pure [truth (RecommendedIdentification (← flag) (← object))],
  op "RecommendedShort" do pure [truth (RecommendedShort (← text))],
  op "PermittedCase" do pure [truth (PermittedCase (← flag) (← list text) (← text))],
  op "RecommendedLocations" do pure [truth (RecommendedLocations (← list text))],
  op "Serialization.mediaType" do pure [showText (← serialization).mediaType],
  op "AlgProtected" do pure [truth (AlgProtected (← object))],
  op "AlgMatched" do pure [truth (AlgMatched (← object) (← text))],
  op "PermittedTrust" do pure [truth (PermittedTrust (← flag) (← list text) (← object))],
  op "RecommendedEntropy" do pure [truth (RecommendedEntropy (← nat))],
  op "UTF8" do pure [.bytes (UTF8 (.ofList ((← list nat).map .ofNat)))],
  op "UTF8.decode" do pure (result (UTF8.decode (← bytes)) (·.toList.map fun c => .int c.toNat)),
  op "ASCII" do pure [.bytes (ASCII (← text))],
  op "BASE64URL" do pure [showText (BASE64URL (← bytes))],
  op "BASE64URL.decode" do pure (one (BASE64URL.decode (← text))),
  op "padding" do pure (result (padding (← nat)) fun s => [showText s]),
  op "sized" do
    let n ← nat
    pure (one (Vector.toList <$> sized n (← bytes))),
  op "parse" do pure (result (parse (← text)) fun v => [showJson v]),
  op "JWS_Signing_Input" do pure [.bytes (JWS_Signing_Input (← maybe text) (← bytes))],
  op "JOSE_Header" do pure (result (JOSE_Header (← object) (← object)) fun o => [showJson (.object o)]),
  op "registered" do pure (registered.map showText),
  op "x5c" do
    let chain ← list bytes
    if h : _ then pure [showJson (x5c chain h)] else failure,
  op "alg" do pure (result (alg (← object)) fun s => [showText s]),
  op "x5c.chain" do pure (result (x5c.chain (← anyJson)) (·.map .bytes)),
  op "x5t" do
    let DER ← bytes
    if h : _ then pure [showJson (x5t DER h), showJson (x5t_S256 DER h)] else failure,
  op "shorten" do pure [showText (shorten (← text))],
  op "mediaType" do pure [showText (mediaType (← text))],
  op "crit.produce" do pure [truth (crit.produce (← list text) (← object) (← object)).isSome],
  op "crit.process" do pure [truth (crit.process (← implementation) (← list text) (← object) (← object)).isSome],
  op "JWS.convert" do
    let («from», to) := (← serialization, ← serialization)
    pure (result (read «from» (← text)) (serialize to)),
  op "JWS.create" do
    let (s, payload) := (← serialization, ← bytes)
    let operations ← list do pure (Operation.mk (← maybe text) (← object) (← signer))
    pure (result (← create ⟨parse, fun _ _ => false, false⟩ payload operations) (serialize s)),
  op "JWS.validate" do pure (outcome (validate (← implementation) (← validator) (← serialization) (← text))),
  op "detach" do
    let (s, t) := (← serialization, ← text)
    if s matches .compact then pure (result (JWS.ofCompact t >>= detachCompact) fun s => [showText s])
    else pure [showJson (.object (detachJSON (← (parse t).bind Json.object?)))],
  op "reinsert" do
    let (s, t, payload) := (← serialization, ← text, ← bytes)
    if s matches .compact then pure (result (reinsertCompact t payload) (serialize s))
    else pure [showJson (.object (reinsertJSON (← (parse t).bind Json.object?) payload))]]

end Run.Rfc7515
