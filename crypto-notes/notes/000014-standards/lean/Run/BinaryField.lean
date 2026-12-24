import Run.Value
import Standards.BinaryField

/-! The first two arguments of each operation are `m` and the reduction polynomial without its leading term. -/
namespace Run.BinaryField
open Standards

def elem {m r} (x : GF2 m r) : Value := .int x.val

def ops : List Op := [
  ("gf2", fun
    | [.int (.ofNat m), .int (.ofNat r), .int (.ofNat a), .int (.ofNat b)] => do
      let (x, y) := (← GF2.ofNat? (.ofNat m r) a, ← GF2.ofNat? (.ofNat m r) b)
      some ([x + y, x - y, -x, x * y, x⁻¹, x / y, x ^ b, 0, 1].map elem ++ [.bits [x = y]])
    | _ => none),
  ("gf2-of", fun
    | [.int (.ofNat m), .int (.ofNat r), .int (.ofNat n)] =>
      some [elem (GF2.reduce (.ofNat m r) n), (GF2.ofNat? (.ofNat m r) n).elim .fail elem]
    | _ => none),
  ("gf2-elements", fun | [.int (.ofNat m)] => some ((GF2.elements 0#m).map elem) | _ => none)]

end Run.BinaryField
