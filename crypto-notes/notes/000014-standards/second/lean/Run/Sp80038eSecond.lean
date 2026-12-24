import Run.Basic
import Standards.Sp80038eSecond

/-! Each name begins with `second.`. -/
namespace Run.Sp80038eSecond
open Standards Standards.Sp80038eSecond

def ops : List Op := Basic.ops ++ [
  -- The bits and blocks of a data unit, and whether its length is allowed.
  ("second.length", fun
    | [.int (.ofNat complete), .int (.ofNat rest)] =>
      if h : rest < 128 ∧ 1 ≤ complete then
        let l : Length := ⟨complete, ⟨rest, h.1⟩, h.2⟩
        some [.int l.bits, .int l.blocks, .bits [@decide l.Allowed (Nat.decLe ..)]]
      else some [.fail]
    | _ => none),
  -- The partial block, the last complete block and the blocks before it, in both orders.
  ("second.orders", fun
    | .bits part :: .bytes last :: leading => do
      let block (x : Bytes) := vector? 128 (bitsOfBytesMsb x)
      let leading ← leading.mapM fun | .bytes x => block x | _ => none
      if h : 0 < part.length ∧ part.length < 128 then
        let C : Stealing leading.length part.length := ⟨← vector? _ leading, ← block last, ← vector? _ part, h⟩
        some [.bits C.standard, .bits C.alternative]
      else some [.fail]
    | _ => none)]

end Run.Sp80038eSecond
