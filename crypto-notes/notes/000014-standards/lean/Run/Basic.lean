import Run.Value

namespace Run.Basic
open Standards

def ops : List Op := [
  ("bits", fun
    | [.int (.ofNat s)] => some [.bits [0, 1], .bits (zeros s)]
    | _ => none),
  ("mod", fun
    | [.int m, .int (.ofNat (n + 1))] => some [.int (m mod (n + 1))]
    | _ => none),
  ("ceilDiv", fun
    | [.int (.ofNat m), .int (.ofNat (n + 1))] => some [.int (ceilDiv m (n + 1))]
    | _ => none),
  ("fromTo", fun
    | [.int a, .int b] => some ((fromTo a b).map .int)
    | _ => none),
  ("between", fun
    | [.int (.ofNat a), .int (.ofNat b)] => some ((between a b).map (.int ·.val))
    | _ => none),
  ("blocks", fun
    | [.int (.ofNat r), .bytes x] => some ((List.finRange _).map fun i => .bytes (block r x i))
    | _ => none),
  ("xor", fun
    | [.bits x, .bits y] => do some [.bits ((← vector? x.length x) ^^^ (← vector? x.length y)).toList]
    | [.bytes x, .bytes y] => do some [.bytes ((← vector? x.length x) ^^^ (← vector? x.length y)).toList]
    | _ => none),
  -- In the operations below, the least significant end comes first in the first result.
  ("natOf", fun
    | [.bits x] => some [.int (natOfBitsLsb x), .int (natOfBitsMsb x)]
    | [.bytes x] => some [.int (natOfBytesLE x), .int (natOfBytesBE x)]
    | _ => none),
  ("bitsOfNat", fun
    | [.int (.ofNat n), .int (.ofNat x)] =>
      some [.bits (bitsLsb (.ofNat n x)), .bits (bitsMsb (.ofNat n x))]
    | _ => none),
  ("bytesOfNat", fun
    | [.int (.ofNat n), .int (.ofNat x)] =>
      some [.bytes (bytesLE (n := n) (.ofNat _ x)), .bytes (bytesBE (n := n) (.ofNat _ x))]
    | _ => none),
  -- A function on bits that puts 1 before the first seven bits, applied to bytes.
  ("ofBits", fun
    | [.bytes x] =>
      let H (M : Bits) (_ : M.length < 8 * 9) : Vector Bool (8 * 1) := first 8 (1 :: M ++ zeros 7)
      if h : x.length < 9 then
        some [.bytes ((Hash.ofBitsLsb 1 1 9 H).hash x h), .bytes ((Hash.ofBitsMsb 1 1 9 H).hash x h)]
      else none
    | _ => none),
  ("bitsOfBytes", fun
    | [.bytes x] => some [.bits (bitsOfBytesLsb x), .bits (bitsOfBytesMsb x)]
    | _ => none),
  ("bytesOfBits", fun
    | [.bits x] => do
      let v ← vector? (8 * (x.length / 8)) x
      some [.bytes (bytesOfBitsLsb v), .bytes (bytesOfBitsMsb v)]
    | _ => none)]

end Run.Basic
