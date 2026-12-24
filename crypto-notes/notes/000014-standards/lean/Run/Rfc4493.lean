import Run.Basic
import Run.Modes
import Standards.Rfc4493

namespace Run.Rfc4493
open Standards Standards.Rfc4493

instance (x) : Decidable (PermittedMacLengths x) := by unfold PermittedMacLengths; infer_instance
instance (t) : Decidable (RecommendedLength t) := by unfold RecommendedLength; infer_instance

def ops : List Op := Basic.ops ++ [
  ("rfc4493-shift", fun | [.bytes x] => do some [.bytes (shiftLeft (← vector? x.length x))] | _ => none),
  ("rfc4493-MSB", fun
    | [.bytes x] => do if h : _ then some [.bits [Rfc4493.MSB (← vector? x.length x) h]] else some [.fail]
    | _ => none),
  ("rfc4493-AES-128", fun
    | [.bytes K, .bytes M] => do some [.bytes (AES_128 (← vector? 16 K) (← vector? 16 M))]
    | _ => none),
  ("rfc4493-padding", fun | [.bytes x] => if h : _ then some [.bytes (padding x h)] else some [.fail] | _ => none),
  ("rfc4493-lengths", fun x => do some [.bits [PermittedMacLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  ("rfc4493-length", fun | [.int (.ofNat n)] => some [.bits [RecommendedLength n]] | _ => none),
  ("Generate_Subkey", fun
    | [.bytes K] => do
      let (K1, K2) := Generate_Subkey (← vector? 16 K)
      some [.bytes K1, .bytes K2]
    | _ => none),
  -- The MAC truncated to t bits, as bytes if t is a multiple of 8.
  ("AES-CMAC", fun
    | [.bytes K, .bytes M, .int (.ofNat t)] => do
      let T := AES_CMAC (← vector? 16 K) (← vector? M.length M)
      if h : _ then some [← Modes.like (if 8 ∣ t then .bytes [] else .bits []) (truncate t T h)] else some [.fail]
    | _ => none),
  ("Verify_MAC", fun
    | [.bytes K, .bytes M, .bytes T'] => do
      some [.bits [Verify_MAC (← vector? 16 K) (← vector? M.length M) T']]
    | [.bytes K, .int (.ofNat t), .bytes M, T'] => do
      let (K, M, T') := (← vector? 16 K, ← vector? M.length M, ← Modes.bits T')
      if h : _ then some [.bits [Verify_MAC.truncated t K M T' h]] else some [.fail]
    | _ => none)]

end Run.Rfc4493
