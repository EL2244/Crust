import Isa.Kernel.Eval
import Isa.Found
/-!
# What a search finds, in the kernel

A goal `foundOk search p = true`: compiled code runs the search, its result is written out, and `p` of it is proved in the kernel.
For `searchOk` the premise `@searched = @searched.chosen` is proved by `Eq.refl`, which holds in the build where `searched` has the value of
`searched.chosen` (`kernelx values` of note 000002 puts it there); in the default build the kernel refuses it.
-/
set_option autoImplicit true
namespace Isa.Kernel
open Lean Meta Isa

unsafe def foundHandler : Handler := fun prove g e => do
  let #[α, s, p] := e.getAppArgs | return false
  let o ← evalObj α (mkApp s (mkConst ``Unit.unit))
  let (q, holes) ← quoteValue α o
  unless holes.isEmpty do return false
  let q ← if q.isConst || q.isLit then pure q else addValue (← freshName "found") α q o
  let h ← mkFreshExprMVar (← mkEq (mkApp p q) (mkConst ``true))
  prove h.mvarId!
  g.assign <| ← if e.isAppOf ``foundOk then do pure (mkAppN (mkConst ``foundOk_of) #[α, s, p, q, ← instantiateMVars h])
    else do pure (mkAppN (mkConst ``searchOk_of) #[α, s, p, ← mkEqRefl (mkConst ``searched), q, ← instantiateMVars h])
  return true

initialize handlers.modify fun m => (m.insert ``foundOk (unsafe foundHandler)).insert ``searchOk (unsafe foundHandler)

end Isa.Kernel
