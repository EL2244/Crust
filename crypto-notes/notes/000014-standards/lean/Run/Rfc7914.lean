import Run.Rfc8018
import Standards.Rfc7914.Fast

namespace Run.Rfc7914
open Standards Standards.Rfc7914
open Standards.Rfc8018 (PBES2_Encryption PBES2_Decryption)
open Run.Rfc8018 (pbes2 pbmac1 fields optional der positive?)

def word (x : Int) : Word := .ofInt 32 x

instance (x) : Decidable (RecommendedSalts x) := by unfold RecommendedSalts; infer_instance
instance (r p) : Decidable (RecommendedParameters r p) := by unfold RecommendedParameters; infer_instance

def ops : List Op := [
  ("RecommendedSalts", fun salts => do
    some [.bits [RecommendedSalts (← salts.mapM fun | .bytes S => some S | _ => none)]]),
  ("RecommendedParameters", fun
    | [.int (.ofNat r), .int (.ofNat p)] => some [.bits [RecommendedParameters r p]]
    | _ => none),
  ("core", fun args => do
    let x ← vector? 16 (← args.mapM fun | .int a => some (word a) | _ => none)
    some ((core x).toList.map (.int ·.toNat))),
  ("Salsa", fun | [.bytes T] => do some [.bytes (Salsa (← vector? 64 T))] | _ => none),
  ("scryptBlockMix", fun
    | [.int (.ofNat r), .bytes B] => do
      let B ← vector? _ B
      some (if h : 0 < r then (blocks r (scryptBlockMix r B h)).toList.map fun x => .bytes (Vector.toList x) else [.fail])
    | _ => none),
  ("Integerify", fun
    | [.int (.ofNat r), .bytes B] => do
      let B ← vector? _ B
      some [if h : _ then .int (Integerify r B h) else .fail]
    | _ => none),
  ("scryptROMix", fun
    | [.int (.ofNat r), .bytes B, .int (.ofNat N)] => do
      let B ← vector? _ B
      some [if h : _ then .bytes (scryptROMix r B N h) else .fail]
    | _ => none),
  ("PBKDF2-HMAC-SHA256", fun
    | [.bytes P, .bytes S, .int (.ofNat c), .int (.ofNat dkLen)] =>
      some [if h : _ then .bytes (PBKDF2_HMAC_SHA256 P S c dkLen h) else .fail]
    | _ => none),
  ("Parameters", fun
    | [.int (.ofNat N), .int (.ofNat r), .int (.ofNat p), .int (.ofNat dkLen)] =>
      some [if Parameters N r p dkLen then .int 1 else .fail]
    | _ => none),
  ("scrypt", fun
    | [.bytes P, .bytes S, .int (.ofNat N), .int (.ofNat r), .int (.ofNat p), .int (.ofNat dkLen)] =>
      some [if h : _ ∧ _ then .bytes (scrypt P S N r p dkLen h.1 h.2) else .fail]
    | _ => none),
  ("Scrypt-params", fields Scrypt_params fun p => [.bytes p.salt, .int p.costParameter.val, .int p.blockSize.val,
    .int p.parallelizationParameter.val, optional p.keyLength]),
  ("Scrypt-params-default", fun
    | [.bytes salt, .int (.ofNat N), .int (.ofNat r), .int (.ofNat p)] => do
      let (costParameter, blockSize, parallelizationParameter) := (← positive? N, ← positive? r, ← positive? p)
      some [der ({salt, costParameter, blockSize, parallelizationParameter} : Scrypt_params)]
    | _ => none),
  ("PBES2-Encryption", pbes2 PBES2_KDFs PBES2_Encryption), ("PBES2-Decryption", pbes2 PBES2_KDFs PBES2_Decryption),
  ("PBMAC1", pbmac1 PBES2_KDFs)]

end Run.Rfc7914
