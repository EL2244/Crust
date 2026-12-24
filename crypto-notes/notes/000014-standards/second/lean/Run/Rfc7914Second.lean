import Run.Rfc8018Second
import Standards.Rfc7914Second

namespace Run.Rfc7914Second
open Standards Standards.Rfc8018Second Standards.Rfc7914Second Run.Rfc8018Second

def ops : List Op := named "id-pbes2" (Algorithm.pbes2 PBES2_KDFs derivation) ++
  Rfc8018Second.ops.filter (·.1 = "aes-cbc-pad") ++ [
  ("salsa", fun
    | [.bytes X] => some [.bytes (bytesLE (n := 64) (Salsa (.ofNat 512 (natOfBytesLE X))))]
    | _ => none),
  ("blockmix", fun
    | [.int (.ofNat r), .bytes B] => do
      let B ← vector? (128 * r) B
      if h : _ then some [.bytes (scryptBlockMix (.ofOctets B) h).octets] else some [.fail]
    | _ => none),
  ("integerify", fun
    | [.int (.ofNat r), .bytes B] => do
      let B ← vector? (128 * r) B
      if h : _ then some [.int (Integerify (.ofOctets B) h)] else some [.fail]
    | _ => none),
  ("romix", fun
    | [.int (.ofNat r), .bytes B, .int (.ofNat N)] => do
      let some x := Parameters.of N r 1 1 | some [.fail]
      some [.bytes (scryptROMix x.cost (.ofOctets (← vector? (128 * x.r) B))).octets]
    | _ => none),
  ("parameters", fun
    | [.int (.ofNat N), .int (.ofNat r), .int (.ofNat p), .int (.ofNat dkLen)] =>
      some ((Parameters.of N r p dkLen).elim [.fail] fun x => [.int x.cost.N, .int x.r, .int x.p, .int x.dkLen])
    | _ => none),
  ("pbkdf2", kdf PBKDF2_HMAC_SHA256),
  ("scrypt", fun
    | [.bytes P, .bytes S, .int (.ofNat N), .int (.ofNat r), .int (.ofNat p), .int (.ofNat dkLen)] => do
      let some x := Parameters.of N r p dkLen | some [.fail]
      some (result (.bytes ·) (scrypt x S P))
    | _ => none),
  reader "scrypt-params" scrypt_params.read fun s => [.bytes s.salt, .int s.costParameter, .int s.blockSize,
    .int s.parallelizationParameter, optional (.int ·) s.keyLength],
  reader "PBES2-KDFs" (AlgorithmIdentifier PBES2_KDFs) algorithm]

end Run.Rfc7914Second
