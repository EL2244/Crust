import Theorems.Rfc9496.Ristretto255
import Theorems.Rfc9496.Decaf448
import Standards.Rfc9496.Kernel

namespace Standards.Rfc9496
open Rfc7748

namespace ristretto255

/-- 6: the internal representations that an implementation should construct. -/
inductive Constructed : Element → Prop
  | identity : Constructed identity
  | generator : Constructed generator
  | Decode {b r} : Decode b = some r → Constructed r
  | Derive b : Constructed (Derive b)
  | add {r s} : Constructed r → Constructed s → Constructed (add r s)
  | neg {r} : Constructed r → Constructed (neg r)
  | mul {r} k : Constructed r → Constructed (mul k r)

/-- 6, 8: the invariant. -/
theorem Constructed.valid {r : Element} (h : Constructed r) : Valid edwards25519 r := by
  induction h with
  | identity => exact valid_generator.1
  | generator => exact valid_generator.2
  | Decode h => exact valid_Decode h
  | Derive b => exact valid_Derive b
  | add _ _ hr hs => exact hr.add hs
  | neg _ hr => exact hr.neg
  | mul _ _ hr => exact hr.mul _

end ristretto255

namespace decaf448

/-- 6: the internal representations that an implementation should construct. -/
inductive Constructed : Element → Prop
  | identity : Constructed identity
  | generator : Constructed generator
  | Decode {b r} : Decode b = some r → Constructed r
  | Derive b : Constructed (Derive b)
  | add {r s} : Constructed r → Constructed s → Constructed (add r s)
  | neg {r} : Constructed r → Constructed (neg r)
  | mul {r} k : Constructed r → Constructed (mul k r)

/-- 6, 8: the invariant. -/
theorem Constructed.valid {r : Element} (h : Constructed r) : Valid edwards448 r := by
  induction h with
  | identity => exact valid_generator.1
  | generator => exact valid_generator.2
  | Decode h => exact valid_Decode h
  | Derive b => exact valid_Derive b
  | add _ _ hr hs => exact hr.add hs
  | neg _ hr => exact hr.neg
  | mul _ _ hr => exact hr.mul _

end decaf448
end Standards.Rfc9496
