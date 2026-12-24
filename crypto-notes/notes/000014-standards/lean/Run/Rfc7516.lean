import Run.Rfc7515

/-! Values are written as in `Run.Rfc7515`. DEFLATE is given by one pair of a plaintext and its compressed form, and
"REV", which reverses the plaintext, stands for another algorithm. "NOIV" and "IV1" are A128GCM with an IV
of no or one octet, which is followed by zeros. -/
namespace Run.Rfc7516
open Standards Standards.Rfc7515 Standards.Rfc7516 Run.Domain Run.Rfc4648 Run.Rfc7515

abbrev GCM := Rfc7518.AES_GCM.contentEncryption .A128

def algorithms : Reader Algorithms := do
  let (plain, compressed) := (← bytes, ← bytes)
  pure {
    enc name := if name = "NOIV" then some ⟨16, 0, fun K _ => GCM.encrypt K (.replicate 12 0), fun K _ => GCM.decrypt K (.replicate 12 0)⟩
      else if name = "IV1" then
        some ⟨16, 1, fun K IV => GCM.encrypt K (IV ++ Vector.replicate 11 (0 : Byte)), fun K IV => GCM.decrypt K (IV ++ Vector.replicate 11 (0 : Byte))⟩
      else Rfc7518.encryptions.lookup name
    DEFLATE := ⟨fun M => if M = plain then compressed else [], fun M => if M = compressed then plain else none⟩
    otherZip z := if z = "REV" then some ⟨List.reverse, fun M => M.reverse⟩ else none }

def serialize (s : Serialization) (jwe : JWE) : List Value :=
  result (match s with
    | .compact => jwe.compact
    | .general => print (.object jwe.general)
    | .flattened => (print <| .object ·) <$> jwe.flattened) fun t => [showText t]

def read (s : Serialization) (t : String) : Option JWE :=
  match s with
  | .compact => JWE.ofCompact t
  | .general => parse t >>= Json.object? >>= JWE.ofGeneral
  | .flattened => parse t >>= Json.object? >>= JWE.ofFlattened

def padding (random : Bytes) (n : Nat) : Rfc7518.RSA1_5.Padding n :=
  if h : _ then ⟨sized n random, h⟩ else ⟨none, nofun⟩

/-- A JWK, and the padding string, the seed or the ephemeral private key. -/
def producer : Reader KeyManagement := do
  let (jwk, random) := (← object, ← bytes)
  pure fun header alg n => do
    Rfc7518.encryptKey (← Rfc7518.Public.ofJWK jwk) (padding random) (sized · random) (scalar (natOfBytesBE random))
      header alg n

/-- The only algorithm that is acceptable or the empty string, and JWKs, of which the first that fits is used. -/
def recipient (f : Object → KeyManagement) : Reader KeyManagement := do
  let (only, keys) := (← text, ← list object)
  pure fun header alg n => do
    guard (only = "" ∨ only = alg)
    keys.findSome? (f · header alg n)

def encryptOp (name : String) (producer : Reader KeyManagement) : Op := op name do
  let (s, A, «protected», unprotected) := (← serialization, ← algorithms, ← maybe text, ← object)
  let recipients ← list do pure (← object, ← producer)
  let (aad, plaintext, CEK, IV) := (← bytes, ← bytes, ← bytes, ← bytes)
  pure (result (encrypt ⟨parse, fun _ _ => false, false⟩ A «protected» unprotected recipients aad plaintext
    (sized · CEK) (sized · IV)) (serialize s))

/-- The substituted CEKs for the recipients are concatenated. -/
def decryptOp (name : String) (f : Object → KeyManagement) : Op := op name do
  let (I, A, K, substitute) := (← implementation, ← algorithms, ← recipient f, ← bytes)
  pure (outcome (decrypt I A K (fun n i => sized n ((substitute.drop (n * i)).take n)) (← serialization) (← text)))

def kind (k : Option Kind) : List Value := result k fun k => [showText (if k = .JWS then "JWS" else "JWE")]

instance (a b) : Decidable (RecommendedSizes a b) := by unfold RecommendedSizes; infer_instance
instance (a : Bool) (h) : Decidable (PermittedEnc (fun _ => a) h) := by unfold PermittedEnc; infer_instance

def ops : List Op := Rfc7515.ops ++ [
  op "JWE.registered" do pure (Rfc7516.registered.map showText),
  op "JWE.mustUnderstand" do pure (Rfc7516.mustUnderstand.map showText),
  op "PermittedEnc" do
    let isURI ← flag
    pure [truth (PermittedEnc (fun _ => isURI) (← object))],
  op "effectiveSecurity" do pure [.int (effectiveSecurity (← nat) (← nat))],
  op "RecommendedSizes" do pure [truth (RecommendedSizes (← text) (← text))],
  op "enc" do pure (result (enc (← object)) fun s => [showText s]),
  op "AAD" do pure [.bytes (AAD (← maybe text) (← maybe bytes))],
  op "JWE.convert" do
    let («from», to) := (← serialization, ← serialization)
    pure (result (read «from» (← text)) (serialize to)),
  encryptOp "JWE.encrypt" producer,
  decryptOp "JWE.decrypt" fun jwk header alg n => do Rfc7518.decryptKey (← Rfc7518.Private.ofJWK jwk) header alg n,
  op "Kind.ofSegments" do pure (kind (Kind.ofSegments (← text))),
  op "Kind.ofMembers" do pure (kind (Kind.ofMembers (← object))),
  op "Kind.ofAlg" do
    pure (kind (Kind.ofAlg
      ((Rfc7518.JWS.algorithms.map (·.1)).erase "none") (Rfc7518.JWE.algorithms.map (·.1)) (← object))),
  op "Kind.ofEnc" do pure (kind (Kind.ofEnc (← object)))]

end Run.Rfc7516
