import Run.Value
import Standards.Rfc3526Second

/-! A group is given by its number. Each name begins with `second.`. -/
namespace Run.Rfc3526Second
open Standards Standards.Rfc3526Second

def ops : List Op := [
  ("second.group", fun
    | [.int id] => some <| (estimates.find? (·.1.id = id)).elim [.fail] fun (G, s₁, s₂) =>
      [G.b, G.prime, generator, s₁, exponentSize s₁, s₂, exponentSize s₂].map fun n : Nat => .int n
    | _ => none),
  ("second.ids", fun _ => some (groups.map (.int ·.id))),
  ("second.floorPi", fun | [.int (.ofNat k)] => some [.int (floorPi k)] | _ => none),
  ("second.arctan", fun
    | [.int (.ofNat x), .int (.ofNat u), .int (.ofNat n)] => if h : _ then some [.int (arctanSeries x u n h)] else none
    | _ => none),
  -- Fermat's test of `(p - 1) / 2` to the base `a`.
  ("second.fermat", fun
    | [.int id, .int (.ofNat a)] => do
      let n := (← groups.find? (·.id = id)).prime / 2 - 1
      some [.bits [powMod a n (n + 1) = 1]]
    | _ => none)]

end Run.Rfc3526Second
