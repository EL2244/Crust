import Run.Value
import Standards.Pseudocode

namespace Run.Pseudocode
open Standards

def ops : List Op := [
  ("slice", fun
    | [.bytes x, .int (.ofNat k), .int (.ofNat m)] => do
      if h : _ then some [.bytes (slice (← vector? x.length x) k m (s := m - k) h)] else none
    | _ => none),
  -- for (i ← a; i < b; i ← i + s + 1)
  ("loop", fun
    | [.int (.ofNat a), .int (.ofNat b), .int (.ofNat s)] =>
      some ((loop a (· < b) (· + s + 1) (b - ·) (h := ⟨trivial, fun _ _ _ => ⟨trivial, by omega⟩⟩)).map fun i : Nat => .int i)
    | _ => none),
  ("sum", fun | [.bytes x] => some [.int (sum x.length fun j => x[j].toNat : Nat)] | _ => none)]

end Run.Pseudocode
