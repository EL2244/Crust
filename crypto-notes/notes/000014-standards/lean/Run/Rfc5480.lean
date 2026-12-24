import Run.Pkix
import Standards.Rfc5480

/-! The forms are those of `Run.Pkix`. An algorithm is given by its place in 2.1. -/
namespace Run.Rfc5480
open Standards Standards.X690 Standards.Pkix Standards.Rfc5480 Run.Pkix Rfc8017

def algorithm? (n : Nat) : Option Algorithm := [Algorithm.ecPublicKey, .ecDH, .ecMQV][n]?
def readPublic (x : Bytes) : Option Rfc5480.PublicKey := decode x >>= publicKey

def reads (name : String) {α : Type} [Syntax α] (f : α → List Value) : Op :=
  (name, fun | [.bytes x] => some (orFail (f <$> decode x)) | _ => none)

/-- The identifiers of Appendix A, in order. -/
def identifiers : List OID := [id_md2, id_md5, id_sha1, rsaEncryption, id_dsa, dhpublicnumber, id_keyExchangeAlgorithm,
  id_ecPublicKey, id_ecDH, id_ecMQV, md2WithRSAEncryption, md5WithRSAEncryption, sha1WithRSAEncryption,
  id_dsa_with_sha1, id_dsa_with_sha224, id_dsa_with_sha256, ecdsa_with_SHA1, ecdsa_with_SHA224, ecdsa_with_SHA256,
  ecdsa_with_SHA384, ecdsa_with_SHA512] ++ namedCurves.map (·.1)

def ops : List Op := [
  ("identifiers", fun _ => some (identifiers.map oid)),
  ("public", fun
    | [.bytes x] => some (orFail do
      let P ← readPublic x
      some <| [oid P.algorithm.id, der P.parameters, .bytes P.key, truth (encode P.subjectPublicKeyInfo = x)])
    | _ => none),
  -- The order of the base point and the coordinates.
  ("point", fun
    | [.bytes x] => some (orFail do
      let ⟨_, T, Q⟩ ← (← readPublic x).point
      let (x, y) ← Q.val
      some <| [.int T.n, .int x, .int y])
    | _ => none),
  -- The key has to be valid and on the curve with the given identifier.
  ("ecdh", fun
    | [.bytes id, .int (.ofNat d), .bytes x] => some (orFail do
      let P ← readPublic x
      let ⟨_, T, Q⟩ ← P.point
      guard (encode P.parameters = id ∧ Sec1.validatePublicKey T Q.val)
      if h : _ then some [.bytes (Sec1.elementToOctets (← Sec1.DH T ⟨d, h⟩ Q))] else none)
    | _ => none),
  ("usage", fun | [.int (.ofNat a), .int cA] => do some (table (keyUsage (← algorithm? a) (cA = 1))) | _ => none),
  ("usage-8813", fun
    | [.int (.ofNat a), .int cA] => do some (table (Rfc8813.keyUsage (← algorithm? a) (cA = 1)))
    | [.int (.ofNat a), .int cA, .bytes x] => do some (allowed (Rfc8813.keyUsage (← algorithm? a) (cA = 1)) x)
    | _ => none),
  ("recommended", fun _ => some (table recommended)),
  ("comparable", fun _ => some (comparable.flatMap fun r =>
    [.int r.security, .int r.least, r.greatest.elim .fail (.int ·)] ++ (r.digests ++ r.curves).map oid)),
  ("choices", fun _ => some (choices.flatMap fun (s, size, digest, curve) => [.int s, .int size, oid digest, oid curve])),
  ("use", fun
    | [.int (.ofNat a)] => do
      let a ← algorithm? a
      some ([Use.ECDSA, .ECDH, .ECMQV, .other].map fun u => truth (PermittedUse a u))
    | _ => none),
  ("support", fun
    | .bytes forms :: l => do
      let l ← l.mapM fun | .int (.ofNat a) => algorithm? a | _ => none
      some [truth (PermittedSupport (l.map (·.id)) forms)]
    | _ => none),
  ("choice", fun
    | [.int (.ofNat size), .bytes digest, .bytes curve] => do
      let (.oid digest, .oid curve) := (← X690.Value.decode digest, ← X690.Value.decode curve) | none
      some [truth (RecommendedChoice size digest curve)]
    | _ => none),
  ("digest", fun
    | [.bytes digest] => do
      let .oid digest ← X690.Value.decode digest | none
      some [truth (RecommendedDigest digest false), truth (RecommendedDigest digest true)]
    | _ => none),
  reads "parameters" fun a : AlgorithmIdentifier => [truth (parametersAllowed a)],
  reads "preferred" fun a : AlgorithmIdentifier => [truth (RecommendedParameters a)],
  reads "dsa-key" fun k : DSAPublicKey => [.int k.y],
  reads "dss-parms" fun P : DSS_Parms => [.int P.p, .int P.q, .int P.g],
  reads "domain-parameters" fun D : DomainParameters => [.int D.p, .int D.g, .int D.q, D.j.elim .fail .int] ++
    D.validationParms.elim [] fun V => [.bits V.seed, .int V.pgenCounter],
  reads "sig-value" fun S : ECDSA_Sig_Value => [.int S.r, .int S.s]]

end Run.Rfc5480
