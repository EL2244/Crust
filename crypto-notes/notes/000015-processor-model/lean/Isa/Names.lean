import Lean
/-! A table of the constructors without arguments of an enumeration, by name. -/
namespace Isa.Core
open Lean Elab Term Meta

elab "ctor_table% " t:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let info ← getConstInfoInduct n
  let ty := Lean.mkConst n
  let mut xs := #[]
  for c in info.ctors do
    let ci ← getConstInfoCtor c
    if ci.numFields == 0 then
      xs := xs.push (← mkAppM ``Prod.mk #[toExpr c.getString!, Lean.mkConst c])
  mkListLit (← mkAppM ``Prod #[Lean.mkConst ``String, ty]) xs.toList

end Isa.Core
