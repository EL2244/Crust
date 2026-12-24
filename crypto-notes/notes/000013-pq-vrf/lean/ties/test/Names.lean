import Lean
/-! Names MODULE...: prints each constant that a compiled module uses, after the module's name. -/
open Lean

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for m in modules do
    let (data, _) ← readModuleData (← findOLean m.toName)
    let used := data.constants.foldl (fun s c => s.union c.getUsedConstantsAsSet) NameSet.empty
    for n in used do IO.println s!"{m} {n.toString (escape := false)}"
