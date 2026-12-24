import Run.Rfc9881
import Standards.Rfc9935

/-! The forms are those of `Run.Pkix` and `Run.Rfc9881`, which checks the signatures on certificates. -/
namespace Run.Rfc9935
open Standards Standards.X690 Standards.Pkix Standards.Rfc9935 Run.Pkix

def ops : List Op := formatOps Algorithm ++ [
  ("module", fun _ => some [oid id_mod_x509_ml_kem_2025]),
  ("usage", fun | [.bytes x] => some (allowed keyUsage x) | _ => some (table keyUsage)),
  ("lengths", fun _ => some (lengths (fun (_ : ML_KEM_512_PublicKey) (_ : ML_KEM_512_PrivateKey) => ()) ++
    lengths (fun (_ : ML_KEM_768_PublicKey) (_ : ML_KEM_768_PrivateKey) => ()) ++
    lengths fun (_ : ML_KEM_1024_PublicKey) (_ : ML_KEM_1024_PrivateKey) => ())),
  ("key-pair", fun
    | [.bytes x] => do
      let K ← readPrivate Algorithm x
      let _ := K.algorithm.parameters
      let some dk ← expand K.privateKey | some [.fail]
      some <| [der (PublicKey.mk K.algorithm (extract dk)).subjectPublicKeyInfo]
    | _ => none),
  ("consistent", fun | [.bytes x] => do some [truth (← consistent (← readPrivate _ x))] | _ => none),
  -- The pair-wise consistency check of FIPS 203, 7.1.
  ("pairwise", fun
    | [.bytes x] => do
      let K ← readPrivate Algorithm x
      let _ := K.algorithm.parameters
      let dk ← match K.privateKey with | .seed _ => none | .expandedKey dk | .both _ dk => some dk
      some <| [truth (← Fips203.KeyPairCheck (extract dk) dk none (.replicate 32 0)).isSome]
    | _ => none),
  ("generate", fun
    | [.int (.ofNat a), seed] => do
      let _ := (← (KeyFormat.set (A := Algorithm))[a]?).parameters
      let seed : RBG 64 ← match seed with | .bytes x => some <$> vector? 64 x | _ => some none
      let some (seed, ek) ← generate seed | some [.fail]
      some <| [.bytes seed, .bytes ek]
    | _ => none),
  ("decapsulate", fun
    | [.bytes x, .bytes c] => do
      let K ← readPrivate Algorithm x
      let _ := K.algorithm.parameters
      let (some dk, some c) := (← expand K.privateKey, Fips203.CiphertextCheck c) | some [.fail]
      if h : _ then some [.bytes (← Fips203.ML_KEM.Decaps dk c h)] else some [.fail]
    | _ => none),
  ("keygen-19b", fun
    | [.int (.ofNat a), d, z] => do
      let _ := (← (KeyFormat.set (A := Algorithm))[a]?).parameters
      let some (ek, dk, d, z) ← KeyGen19b (← Rfc9881.random? d) (← Rfc9881.random? z) | some [.fail]
      some <| [.bytes ek, .bytes dk, .bytes d, .bytes z]
    | _ => none)] ++ Rfc9881.ops.filter (·.1 = "verify")

end Run.Rfc9935
