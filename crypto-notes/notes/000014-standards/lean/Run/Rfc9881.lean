import Run.Pkix
import Standards.Rfc9881

/-! The forms are those of `Run.Pkix`. A failure of the random bit generator is given as `fail`. -/
namespace Run.Rfc9881
open Standards Standards.X690 Standards.Pkix Standards.Rfc9881 Run.Pkix

def random? : Value → Option (RBG 32)
  | .bytes x => some <$> vector? 32 x
  | _ => some none

def ops : List Op := formatOps Algorithm ++ [
  ("module", fun _ => some [oid id_mod_x509_ml_dsa_2025]),
  ("algorithms", fun _ => some (SignatureAlgorithms.flatMap showSignature)),
  ("usage", fun
    | [.int cA] => some (table (keyUsage (cA = 1)))
    | [.int cA, .bytes x] => some (allowed (keyUsage (cA = 1)) x)
    | _ => none),
  -- The results of the two checks: 1 or the public key.
  ("key-pair", fun
    | [.bytes x] => do
      let K ← readPrivate Algorithm x
      let _ := K.algorithm.parameters
      let some sk ← expand K.privateKey | some [.fail]
      some <| [.int 1, (← regenerate sk).elim .fail fun pk => der (PublicKey.mk K.algorithm pk).subjectPublicKeyInfo]
    | _ => none),
  ("consistent", fun | [.bytes x] => do some [truth (← consistent (← readPrivate _ x))] | _ => none),
  -- The seed, and 32 octets of SHAKE256 of each key.
  ("keygen", fun
    | [.int (.ofNat a), ξ] => do
      let _ := (← (KeyFormat.set (A := Algorithm))[a]?).parameters
      let some (ξ, pk, sk) ← KeyGen (← random? ξ) | some [.fail]
      some <| [.bytes ξ, .bytes (Fips204.H pk 32), .bytes (Fips204.H sk 32)]
    | _ => none),
  ("sign", fun
    | [.bytes k, .bytes M, rnd] => do some [(← sign (← readPrivate _ k) (← decode M) (← random? rnd)).elim .fail der]
    | _ => none),
  ("verify", fun
    | .bytes P :: .bytes S :: more => do some [truth (← verify (← readPublic _ P) (← signed? S more))]
    | _ => none),
  ("lengths", fun _ => some (lengths (fun (_ : ML_DSA_44_PublicKey) (_ : ML_DSA_44_PrivateKey) => ()) ++
    lengths (fun (_ : ML_DSA_65_PublicKey) (_ : ML_DSA_65_PrivateKey) => ()) ++
    lengths fun (_ : ML_DSA_87_PublicKey) (_ : ML_DSA_87_PrivateKey) => ())),
  ("compute-mu", fun
    | .bytes P :: .bytes M :: ctx => do
      let P ← readPublic Algorithm P
      let _ := P.algorithm.parameters
      let M := bitsOfBytesLsb M
      some <| [.bytes (if let [.bytes ctx] := ctx then Computeμ P.key M ctx else Computeμ P.key M)]
    | _ => none),
  ("sign-mu", fun
    | [.bytes k, .bytes μ, rnd] => do
      let K ← readPrivate Algorithm k
      let _ := K.algorithm.parameters
      some <| [(← Signμ (← ← expand K.privateKey) μ (← random? rnd)).elim .fail (.bytes ·)]
    | _ => none),
  ("sign-internal", fun
    | [.bytes k, .bytes M', rnd] => do
      let K ← readPrivate Algorithm k
      let _ := K.algorithm.parameters
      some <| [.bytes (← Signμ_internal (← ← expand K.privateKey) false (bitsOfBytesLsb M') (← ← random? rnd))]
    | _ => none)]

end Run.Rfc9881
