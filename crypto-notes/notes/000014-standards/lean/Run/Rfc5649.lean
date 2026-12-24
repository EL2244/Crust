import Run.Pkix
import Run.Rfc3394
import Standards.Rfc5649

namespace Run.Rfc5649
open Standards Standards.Rfc5649
open Rfc3394 (withKey blocks showBlocks oid sizes)

instance (x y) : Decidable (PermittedStrength x y) := by unfold PermittedStrength; infer_instance

def ops : List Op := Rfc3394.ops ++ [
  ("AIV", fun
    | [.int (.ofNat m)] => some [if h : _ then showBlocks [AIV m h] else .fail]
    | _ => none),
  ("checkAIV", fun
    | [.bytes a, .bytes x] => do
      some [(checkAIV (← vector? 64 (bitsOfBytesMsb a)) (← blocks (x.length / 8) x)).elim .fail (.int ·.val)]
    | _ => none),
  ("kwp-r", fun | [.int (.ofNat m)] => some [.int (r m)] | _ => none),
  ("extendedWrap", fun
    | [.bytes k, .bytes x] => withKey k fun K => [if h : _ then showBlocks (extendedWrap K x h) else .fail]
    | _ => none),
  ("extendedUnwrap", fun
    | [.bytes k, .bytes x] => withKey k fun K =>
      let Q := do if h : _ then extendedUnwrap K (← blocks (x.length / 8 - 1 + 1) x) h else none
      [Q.elim .fail .bytes]
    | _ => none),
  oid "id-aes128-wrap-pad" id_aes128_wrap_pad, oid "id-aes192-wrap-pad" id_aes192_wrap_pad,
  oid "id-aes256-wrap-pad" id_aes256_wrap_pad, sizes "kwp-sizes" sizesOfKEK,
  ("kw-identifiers", fun | [] => some (identifiers.map Pkix.der) | _ => none),
  ("kwp-strength", fun
    | .int (.ofNat KEK) :: x => do
      some [.bits [PermittedStrength KEK (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]
    | _ => none),
  ("kwp-effective", fun
    | [.int (.ofNat KEK), .int (.ofNat wrapped)] => some [.int (effectiveSecurity KEK wrapped)]
    | _ => none)]

end Run.Rfc5649
