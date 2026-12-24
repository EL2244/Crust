import Run.Value
import Standards.Sp80038e

namespace Run.Sp80038e
open Standards Standards.Sp80038e

instance (len : Nat) : Decidable (PossibleLength len) := by unfold PossibleLength; infer_instance
instance (len : Nat) : Decidable (PermittedLength len) := by unfold PermittedLength; infer_instance
instance (x) : Decidable (PermittedUnitLengths x) := by unfold PermittedUnitLengths; infer_instance
instance (e d) : Decidable (PossibleProcedures e d) := by unfold PossibleProcedures; infer_instance
instance (x) : Decidable (PermittedSupport x) := by unfold PermittedSupport; infer_instance
instance (len : Nat) : Decidable (KeySize len) := by unfold KeySize; infer_instance

def ops : List Op := [
  ("PossibleLength", fun | [.int (.ofNat len)] => some [.bits [decide (PossibleLength len)]] | _ => none),
  ("PermittedLength", fun | [.int (.ofNat len)] => some [.bits [decide (PermittedLength len)]] | _ => none),
  ("PermittedUnitLengths", fun x => do
    some [.bits [decide (PermittedUnitLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none))]]),
  ("PossibleProcedures", fun | [.bits [e, d]] => some [.bits [decide (PossibleProcedures e d)]] | _ => none),
  ("xts-support", fun x => do
    some [.bits [decide (PermittedSupport (← x.mapM fun | .int (.ofNat n) => some n | _ => none))]]),
  ("xts-variants", fun | [] => some (variants.flatMap fun (n, k) => [.int n, .int k]) | _ => none),
  ("retrieve", fun
    | [.int (.ofNat m), .int (.ofNat u), .bits X] => do
      let X ← vector? _ X
      if h : _ then some [.bits (retrieve m u X h)] else some [.fail]
    | _ => none),
  ("KeySize", fun | [.int (.ofNat len)] => some [.bits [decide (KeySize len)]] | _ => none),
  -- The partial block and the complete blocks, in both orderings.
  ("alternative", fun
    | .bits last :: complete => do
      let complete ← complete.mapM fun | .bytes x => vector? 128 (bitsOfBytesMsb x) | _ => none
      let complete ← vector? complete.length complete
      let last ← vector? last.length last
      if sizes : _ then
        let C := Sp80038a.Blocks.mk (n := _ + 1) complete last sizes
        if h : _ then some [.bits C.toBits, .bits (alternative C h)] else some [.fail]
      else some [.fail]
    | _ => none)]

end Run.Sp80038e
