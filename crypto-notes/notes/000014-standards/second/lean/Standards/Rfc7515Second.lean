import Standards.Fips180.Fast

/-!
# RFC 7515, JSON Web Signature (May 2015), second text

Every representation is a `Format`: a way to write values, with the partial function that reads them. Formats
compose, so that a serialization is defined once for both directions. Base64 is a change of base, from 256 to 64.
JSON is any type with a parser and with formats for strings, integers, arrays and objects.
`Theorems/Rfc7515Second` states the same with Mathlib's digits, partial equivalences and relations.
-/
namespace Standards.Rfc7515Second

variable {R S α V : Type} {w : Nat}

/-! ## 1.1 Notation -/

/-- 1.1: a representation of values of `α` in `R`. -/
structure Format (R α : Type) where
  write : α → R
  read : R → Option α

namespace Format

/-- 1.1: `f ≫ g` writes by `g` and then `f`, and reads by `f` and then `g`. -/
def comp (f : Format R S) (g : Format S α) : Format R α := ⟨f.write ∘ g.write, fun r => f.read r >>= g.read⟩

/-- 1.1: the format that reads only what `f` writes. -/
def exact [DecidableEq R] (f : Format R α) : Format R α := ⟨f.write, fun r => (f.read r).filter (f.write · = r)⟩

def each (f : Format R α) : Format (List R) (List α) := ⟨List.map f.write, List.mapM f.read⟩

/-- 1.1: a table, the values with a property, and the strings of one length. -/
def among [DecidableEq R] (write : α → R) (all : List α) : Format R α := ⟨write, fun r => all.find? (write · = r)⟩

def only (p : α → Prop) [DecidablePred p] : Format α {a // p a} :=
  ⟨(·.val), fun a => if h : p a then some ⟨a, h⟩ else none⟩

def length (n : Nat) : Format (List α) (Vector α n) :=
  ⟨(·.toList), fun X => if h : X.length = n then some (first n X) else none⟩

end Format

@[inherit_doc] scoped infixr:80 " ≫ " => Format.comp

/-- 1.1. -/
def utf8 : Format Bytes String where
  write s := s.toByteArray.data.toList.map (·.toBitVec)
  read X := String.fromUTF8? ⟨(X.map .ofBitVec).toArray⟩

abbrev UTF8 : String → Bytes := utf8.write

/-- 1.1: a sequence of ASCII characters, given by their codes. -/
abbrev Ascii := List (Fin 128)

def code (c : Char) (h : c.toNat < 128 := by decide) : Fin 128 := ⟨c.toNat, h⟩

def ascii : Format String Ascii where
  write s := .ofList (s.map fun c => .ofNat c.val)
  read s := s.toList.mapM fun c => if h : c.toNat < 128 then some (code c h) else none

def ASCII (s : Ascii) : Bytes := s.map fun c => .ofNatLT c.val (by omega)

/-! ## 2 Terminology -/

/-- 2: the number with the digits `X` in base `2^w`, and the last `k` digits of `N`, the most significant first. -/
def number (X : List (BitVec w)) : Nat := X.foldl (fun N x => 2 ^ w * N + x.toNat) 0

def digits (w k N : Nat) : Vector (BitVec w) k := .ofFn fun i => .ofNat w (N / 2 ^ (w * i.rev.val))

/-- 2: the 6-bit groups of RFC 4648, 4. The `n` octets, followed by `6 m - 8 n` pad bits, are one number. -/
def groups : Format (List (BitVec 6)) Bytes where
  write X :=
    let n := X.length
    let m := ceilDiv (8 * n) 6
    digits 6 m (number X * 2 ^ (6 * m - 8 * n))
  read G :=
    let m := G.length
    let n := 6 * m / 8
    if m % 4 = 1 then none else some (digits 8 n (number G / 2 ^ (6 * m - 8 * n)))

/-- 2: Tables 1 and 2 of RFC 4648, which differ in the last two characters. -/
def alphabet (c₆₂ c₆₃ : Fin 128) : Format (Fin 128) (BitVec 6) :=
  .among (all := (List.finRange 64).map .ofFin) fun v =>
    if h : v.toNat < 26 then ⟨code 'A' + v.toNat, by simp [code]; omega⟩
    else if h : v.toNat < 52 then ⟨code 'a' + (v.toNat - 26), by simp [code]; omega⟩
    else if h : v.toNat < 62 then ⟨code '0' + (v.toNat - 52), by simp [code]; omega⟩
    else if v = 62 then c₆₂ else c₆₃

/-- 2: base64url, read by a decoder that ignores the pad bits, and by one that refuses them unless they are zero. -/
def base64url.lenient : Format Ascii Bytes := (alphabet (code '-') (code '_')).each ≫ groups

def base64url : Format Ascii Bytes := base64url.lenient.exact

abbrev BASE64URL : Bytes → Ascii := base64url.write

/-- 2. -/
def StringOrURI (IsURI : String → Prop) (s : String) : Prop := ':' ∈ s.toList → IsURI s

/-- 2: JSON. `text` is the parser, and `members` lists the members of an object as the parser returns them. -/
class Json (V : Type) where
  text : String → Option V
  string : Format V String
  integer : Format V Int
  array : Format V (List V)
  members : Format V (List (String × V))

open Json

abbrev Members (V : Type) := List (String × V)

abbrev Unique (m : Members V) : Prop := (m.map (·.1)).Nodup

/-- 2: an object whose names are unique. -/
abbrev Object (V : Type) := {m : Members V // Unique m}

def Object.empty : Object V := ⟨[], .nil⟩

/-- 2: a member that must be present, and one that may be absent. Other members are not read. -/
def required (name : String) (f : Format V α) : Format (Members V) α :=
  ⟨fun a => [(name, f.write a)], fun m => m.lookup name >>= f.read⟩

def optional (name : String) (f : Format V α) : Format (Members V) (Option α) :=
  ⟨fun a => a.toList.flatMap (required name f).write, fun m => (m.lookup name).mapM f.read⟩

variable [Json V]

def object : Format V (Object V) := members ≫ .only Unique

/-- 2: `members`, read from objects whose names are unique. -/
def record : Format V (Members V) := ⟨members.write, fun v => (·.val) <$> object.read v⟩

/-- 2: octets as a JSON string. -/
def encoded : Format V Bytes := string ≫ ascii ≫ base64url

/-- 2: why an operation stops. -/
inductive Refusal
  | malformed | notObject | duplicate | notUnderstood | noKey | invalid | tooLong | noRandomness
  deriving DecidableEq

abbrev Result := Except Refusal

def require (r : Refusal) (a : Option α) : Result α := a.elim (throw r) pure

def ensure (r : Refusal) (p : Prop) [Decidable p] : Result Unit := if p then pure () else throw r

/-! ## 3 Overview -/

/-- 3: the Protected Header is given as its text, if it is present. -/
structure Headers (V : Type) where
  protectedHeader : Option String
  unprotectedHeader : Object V

structure Signed (V : Type) extends Headers V where
  signature : Bytes

structure JWS (V : Type) where
  payload : Bytes
  signatures : List (Signed V)

/-- 3: the period. -/
def period : Fin 128 := code '.'

/-- 2. -/
def encodedHeader (protectedHeader : Option String) : Ascii := protectedHeader.elim [] fun P => BASE64URL (UTF8 P)

def signingInput (protectedHeader : Option String) (payload : Bytes) : Bytes :=
  ASCII (encodedHeader protectedHeader ++ [period] ++ BASE64URL payload)

/-! ## 4 JOSE Header -/

/-- 4: the members of a Protected Header. -/
def parse : (protectedHeader : Option String) → Result (Members V)
  | none => pure []
  | some P => do
    let m ← require .notObject (text P >>= members.read)
    ensure .malformed (¬m.isEmpty)
    return m

/-- 4: the union of the members. -/
def joseHeader (protectedHeader : Option String) (unprotected : List (Object V)) : Result (Object V) := do
  let m ← parse protectedHeader
  require .duplicate ((Format.only Unique).read (m ++ unprotected.flatMap (·.val)))

/-- 4.1. -/
def registered : List String := ["alg", "jku", "jwk", "kid", "x5u", "x5c", "x5t", "x5t#S256", "typ", "cty", "crit"]

/-- 4.1.1: the value of "alg", or of another parameter that names an algorithm. -/
def algorithm (h : Object V) (name : String := "alg") : Result Ascii :=
  require .notUnderstood ((required name (string ≫ ascii)).read h.val)

/-- 4.1.6: base64 of RFC 4648, 4, with its padding. -/
def padding : Format Ascii Ascii where
  write s := s ++ .replicate (-s.length mod 4) (code '=')
  read s := some (s.takeWhile (· ≠ code '='))

def base64 : Format Ascii Bytes := (padding ≫ (alphabet (code '+') (code '/')).each ≫ groups).exact

def x5c : Format V {chain : List Bytes // chain ≠ []} := array ≫ (string ≫ ascii ≫ base64).each ≫ .only _

/-- 4.1.7. -/
def x5t (certificate : Bytes) (h : certificate.length < 2 ^ 61 := by bound) : Ascii :=
  BASE64URL (Fips180.SHA1.bytes certificate h)

/-- 4.1.8. -/
def x5t_S256 (certificate : Bytes) (h : certificate.length < 2 ^ 61 := by bound) : Ascii :=
  BASE64URL (Fips180.SHA256.bytes certificate h)

/-- 4.1.9 and 4.1.10: a media type as a value of "typ" or "cty". -/
def mediaType : Format String String where
  write t :=
    let subtype := t.toList.drop "application/".length
    if "application/".toList <+: t.toList ∧ '/' ∉ subtype then .ofList subtype else t
  read s := some (if '/' ∈ s.toList then s else "application/" ++ s)

/-- 4.1.11. -/
def crit : Format V (List String) := array ≫ string.each

/-- 4.1.11: the constraints on a producer, where `defined` are the names that the specifications define. -/
def Proper (defined : List String) (unprotected : List (Object V)) (h : Object V) (names : List String) : Prop :=
  names ≠ [] ∧ names.Nodup ∧ (∀ n ∈ names, n ∉ defined ∧ (h.val.lookup n).isSome) ∧ ∀ u ∈ unprotected, (u.val.lookup "crit").isNone

instance (d u) (h : Object V) (n) : Decidable (Proper d u h n) := by unfold Proper; infer_instance

/-- 4.1.11: the extensions that a party supports in a header, and whether it enforces the constraints. -/
structure Support (V : Type) where
  extension : Object V → String → Bool
  strict : Bool

def Support.producer : Support V := ⟨fun _ _ => true, true⟩

def Support.check (S : Support V) (defined : List String) (unprotected : List (Object V)) (h : Object V) :
    Result Unit := do
  let names ← require .notUnderstood ((optional "crit" crit).read h.val)
  ensure .notUnderstood (∀ l ∈ names, (∀ n ∈ l, n ∈ defined ∨ S.extension h n) ∧ (S.strict → Proper defined unprotected h l))

/-- 4: the JOSE Header, if the party can process it. -/
def Headers.accept (H : Headers V) (S : Support V) : Result (Object V) := do
  let h ← joseHeader H.protectedHeader [H.unprotectedHeader]
  S.check registered [H.unprotectedHeader] h
  return h

/-! ## 7 Serializations -/

/-- 7.1: strings separated by periods, and `n` octet strings so represented. -/
def periods : Format Ascii (List Ascii) := ⟨[period].intercalate, fun s => some (s.splitOn period)⟩

def segments (n : Nat) : Format String (Vector Bytes n) := ascii ≫ periods ≫ base64url.each ≫ .length n

/-- 7.1: a JWS with one signature and no Unprotected Header. -/
structure Compact where
  protectedHeader : String
  (payload signature : Bytes)

def Compact.signed (c : Compact) : Signed V := ⟨⟨c.protectedHeader, .empty⟩, c.signature⟩

def compact : Format String Compact := segments 3 ≫ {
  write c := #v[UTF8 c.protectedHeader, c.payload, c.signature]
  read v := do return ⟨← utf8.read v[0], v[1], v[2]⟩}

/-- 7.2.1: a member that is present if and only if its value is not empty. -/
def unlessEmpty (name : String) (f : Format V α) (empty : α) (isEmpty : α → Bool) : Format (Members V) α :=
  optional name f ≫ {
    write a := if isEmpty a then none else some a
    read a := a.elim (some empty) (Option.guard (¬isEmpty ·))}

def unprotected (name : String) : Format (Members V) (Object V) := unlessEmpty name object .empty (·.val.isEmpty)

def «protected» : Format (Members V) (Option String) := optional "protected" (encoded ≫ utf8)

/-- 7.2.1: the members for one signature. -/
def Headers.members : Format (Members V) (Headers V) where
  write H := «protected».write H.protectedHeader ++ (unprotected "header").write H.unprotectedHeader
  read m := do return ⟨← «protected».read m, ← (unprotected "header").read m⟩

def Signed.members : Format (Members V) (Signed V) where
  write s := Headers.members.write s.toHeaders ++ (required "signature" encoded).write s.signature
  read m := do return ⟨← Headers.members.read m, ← (required "signature" encoded).read m⟩

def general (j : JWS V) : V :=
  record.write ((required "payload" encoded).write j.payload ++
    (required "signatures" (array ≫ (record ≫ Signed.members).each)).write j.signatures)

/-- 7.2.2. -/
def flattened (payload : Bytes) (s : Signed V) : V :=
  record.write ((required "payload" encoded).write payload ++ Signed.members.write s)

/-- 7.2.2: the elements of the array `name`, or the top-level object itself if it has no such member. -/
def elements (name : String) (m : Members V) : Option (List (Members V)) :=
  (·.elim [m] id) <$> (optional name (array ≫ record.each)).read m

/-! ## 5 Producing and consuming JWSs -/

/-- 5.1: a computation that may refuse, and may not end. -/
abbrev Signing := ExceptT Refusal IfEnds

/-- 5.1: the algorithm and key that a producer uses for a header. -/
abbrev Signer (V : Type) := (alg : Ascii) → Object V → (signingInput : Bytes) → Signing Bytes

def Headers.sign (H : Headers V) (signer : Signer V) (payload : Bytes) : Signing (Signed V) := do
  -- 3.
  let h ← H.accept .producer
  -- 2., 4., 5.
  return ⟨H, ← signer (← algorithm h) h (signingInput H.protectedHeader payload)⟩

/-- 5.1: the logical values, which `general` and `flattened` serialize. -/
def create (payload : Bytes) (signers : List (Headers V × Signer V)) : Signing (JWS V) := do
  -- 1., 7.
  return ⟨payload, ← signers.mapM fun (H, signer) => H.sign signer payload⟩

def createCompact (protectedHeader : String) (payload : Bytes) (signer : Signer V) : Signing String := do
  let s ← Headers.sign ⟨protectedHeader, .empty⟩ signer payload
  -- 6., 8.
  return compact.write ⟨protectedHeader, payload, s.signature⟩

/-- 5.2: the algorithm and key that a recipient uses for a header, if the application accepts it. -/
abbrev Validator (V : Type) := (alg : Ascii) → Object V → (signingInput signature : Bytes) → Result Unit

section
variable (S : Support V) (validator : Validator V)

def Signed.validate (payload : Bytes) (s : Signed V) : Result Unit := do
  -- 3., 4., 5.
  let h ← s.accept S
  -- 8.
  validator (← algorithm h) h (signingInput s.protectedHeader payload) s.signature

/-- 5.2: the payload of a valid JWS. -/
def validateCompact (representation : String) : Result Bytes := do
  -- 1., 2., 6., 7.
  let c ← require .malformed (compact.read representation)
  c.signed.validate S validator c.payload
  return c.payload

/-- 5.2: what an element has to pass for the JWS to be processed at all. -/
def admit (element : Members V) : Result Unit := do
  discard (require .malformed ((required "signature" string).read element))
  discard ((← require .malformed (Headers.members.read element)).accept S)

/-- 5.2: the payload, and the outcome for each signature. -/
def validateJSON (representation : String) : Result (Bytes × List (Result Unit)) := do
  let m ← require .malformed (text representation >>= record.read)
  let payload ← require .malformed ((required "payload" encoded).read m)
  let signatures ← require .malformed (elements "signatures" m)
  discard (signatures.mapM (admit S))
  -- 9.
  let outcomes := signatures.map fun e => require .malformed (Signed.members.read e) >>= Signed.validate S validator payload
  -- 10.
  ensure .invalid (outcomes.any (·.isOk))
  return (payload, outcomes)

end

/-! ## Appendices -/

/-- C: the number of padding characters for a string of `length` characters. -/
def padCharacters (length : Nat) : Option Nat :=
  match length % 4 with
  | 0 => some 0
  | 2 => some 2
  | 3 => some 1
  | _ => none

/-- F: the compact representation with another second field. -/
def withPayload (field : Ascii) (representation : Ascii) : Ascii :=
  periods.write ((representation.splitOn period).set 1 field)

def detach : Ascii → Ascii := withPayload []
def attach (payload : Bytes) : Ascii → Ascii := withPayload (BASE64URL payload)

def detachJSON (m : Members V) : Members V := m.filter (·.1 ≠ "payload")
def attachJSON (payload : Bytes) (m : Members V) : Members V := (required "payload" encoded).write payload ++ m

end Standards.Rfc7515Second
