import Run.Value
import Run.Fips180
import Standards.Fips202.Fast
import Standards.Rfc2104.Requirements

namespace Run.Rfc2104
open Standards Standards.Fips180 Standards.Fips202 Standards.Rfc2104

def hashes : List (String × Hash) := [
  ("SHA-1", SHA1.bytes), ("SHA-224", SHA224.bytes), ("SHA-256", SHA256.bytes), ("SHA-384", SHA384.bytes),
  ("SHA-512", SHA512.bytes), ("SHA-512/224", SHA512_224.bytes), ("SHA-512/256", SHA512_256.bytes),
  ("SHA3-224", .ofBitsLsb SHA3_224.B 28 (2 ^ 64) fun M _ => SHA3_224 M),
  ("SHA3-256", .ofBitsLsb SHA3_256.B 32 (2 ^ 64) fun M _ => SHA3_256 M),
  ("SHA3-384", .ofBitsLsb SHA3_384.B 48 (2 ^ 64) fun M _ => SHA3_384 M),
  ("SHA3-512", .ofBitsLsb SHA3_512.B 64 (2 ^ 64) fun M _ => SHA3_512 M)]

/-- A hash function given by pairs of a message and its digest, and zero on other messages. It stands for
functions that the library does not define, and for limits that a test can reach. -/
def table (B L max : Nat) : List Value → Option Hash
  | [] => if h : _ then some ⟨B, L, max, fun _ _ => .replicate L 0, h⟩ else none
  | .bytes m :: .bytes d :: rest => do
    let d ← vector? L d
    let H ← table B L max rest
    if h : H.L = L ∧ H.max = max ∧ H.B = B then
      some ⟨B, L, max, fun M _ => if M = m then d else (H M (by omega)).cast h.1, by have := H.sizes; omega⟩
    else none
  | _ => none

/-- The operation `name-H` for each hash function `H`, and `name-table B L max n`, whose last arguments,
after the first `n`, are the pairs. -/
def family (name : String) (f : Hash → List Value → Option (List Value)) : List Op :=
  (name ++ "-table", fun
    | .int (.ofNat B) :: .int (.ofNat L) :: .int (.ofNat max) :: .int (.ofNat n) :: args => do
      f (← table B L max (args.drop n)) (args.take n)
    | _ => none) :: hashes.map fun (s, H) => (name ++ "-" ++ s, f H)

instance (H K) : Decidable (RecommendedKey H K) := by unfold RecommendedKey; infer_instance
instance (H t) : Decidable (RecommendedLength H t) := by unfold RecommendedLength; infer_instance

def ops : List Op :=
  family "HMAC" (fun H => fun
    | [.bytes K, .bytes text] => if h : _ then some [.bytes (HMAC H K text h)] else some [.fail]
    | [.bytes K, .bytes text, .int (.ofNat t)] =>
      if h : _ ∧ _ then some [Fips180.output (HMAC_t H t K text h.1 h.2)] else some [.fail]
    -- A tag of `t` bits is accepted or refused.
    | [.bytes K, .bytes text, .int (.ofNat t), .bytes tag] =>
      if h : _ ∧ _ then some [if HMAC_t H t K text h.1 h.2 = bitsOfBytesMsb tag then .int 1 else .fail] else none
    | _ => none) ++
  family "HMAC-short" (fun H => fun
    | [.bytes K, .bytes text] => if h : _ then some [.bytes (HMAC.short H K text h)] else some [.fail]
    | _ => none) ++
  family "RecommendedKey" (fun H => fun | [.bytes K] => some [.bits [RecommendedKey H K]] | _ => none) ++
  family "RecommendedLength" (fun H => fun | [.int (.ofNat t)] => some [.bits [RecommendedLength H t]] | _ => none) ++
  [("HMAC_SHA1", fun
    | [.bytes K, .bytes text] => if h : _ then some [.bytes (HMAC_SHA1 K text h)] else some [.fail]
    | _ => none),
  ("HMAC_SHA1_80", fun
    | [.bytes K, .bytes text] => if h : _ then some [Fips180.output (HMAC_SHA1_80 K text h)] else some [.fail]
    | _ => none)]

end Run.Rfc2104
