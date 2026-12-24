import Run.Rfc7518
import Standards.Rfc8037

/-! Values are written as in `Run.Rfc7515`. The operations on JWEs make the check for the all-zero value. -/
namespace Run.Rfc8037
open Standards Standards.Rfc7515 Standards.Rfc8037 Run.Domain Run.Rfc4648 Run.Rfc7515

def equation : Reader Rfc8032.Equation := do pure (if ← flag then .multiplied else .plain)
def plain : Implementation := ⟨parse, fun _ _ => false, false⟩

def recipientOp (name : String) (checks : Bool) : Op := op name do
  let (jwk, epk) := (← object, ← object)
  pure (one do
    let K ← Private.ofJWK jwk
    Rfc7518.secret (recipient checks K) epk K.crv.size)

instance (a b) : Decidable (RecommendedKeyLength a b) := by unfold RecommendedKeyLength; infer_instance
instance (a) : Decidable (RecommendedEpk a) := by unfold RecommendedEpk; infer_instance

def ops : List Op := Rfc7518.ops ++ [
  op "RecommendedKeyLength" do pure [truth (RecommendedKeyLength (← readPublic (← object)).crv (← nat))],
  op "OKP.RecommendedEpk" do pure [truth (RecommendedEpk (← object))],
  op "strength" do pure (result (← readPublic (← object)).crv.strength fun n => [.int n]),
  op "OKP.classes" do pure (Rfc7518.showLists (publicParameters ++ privateParameters)),
  op "OKP.requirements" do pure (Rfc7518.showPairs requirements),
  op "OKP.Public" do pure (result (Public.ofJWK (← object)) fun K => [showJson (.object K.toJWK)]),
  op "OKP.Private" do pure (result (Private.ofJWK (← object)) fun K => [showJson (.object K.toJWK)]),
  op "thumbprint" do
    let K ← readPublic (← object)
    if h : _ then pure [showText K.canonical, showText (BASE64URL (K.thumbprint Fips180.SHA256.bytes h))] else failure,
  op "EdDSA.sign" do pure (one (sign (← Private.ofJWK (← object)) (← text) (← bytes))),
  op "EdDSA.validate" do pure [truth (validate (← equation) (← Public.ofJWK (← object)) (← text) (← bytes) (← bytes))],
  op "EdDSA.create" do
    let (K, header, payload) := (← Private.ofJWK (← object), ← text, ← bytes)
    pure (result (← create plain payload [⟨header, [], fun alg M => pure (sign K alg M)⟩]) (serialize .compact)),
  op "EdDSA.validateCompact" do
    let (e, K) := (← equation, ← Public.ofJWK (← object))
    pure (outcome (Rfc7515.validate plain (fun _ => validate e K) .compact (← text))),
  op "ephemeralPublic" do
    let K ← Public.ofJWK (← object)
    pure (result (ephemeralPublic K.crv (← Rfc7518.vector _)) fun K => [showJson (.object K.toJWK)]),
  op "producer.Z" do
    let (checks, K) := (← flag, ← Public.ofJWK (← object))
    pure (one (Rfc7518.secret (producer checks K (← Rfc7518.vector _)) (← object) K.crv.size)),
  recipientOp "recipient.Z" false,
  recipientOp "recipient.Z.checked" true,
  Rfc7516.encryptOp "OKP.encrypt" do
    let K ← Public.ofJWK (← object)
    pure (encryptKey true K (← Rfc7518.vector _)),
  Rfc7516.decryptOp "OKP.decrypt" fun jwk header alg n => do decryptKey true (← Private.ofJWK jwk) header alg n]

end Run.Rfc8037
