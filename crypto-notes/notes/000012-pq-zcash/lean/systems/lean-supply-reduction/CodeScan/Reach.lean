import Validator.Statement
/-! What the claim reaches. Stops at constants outside the definitions of the statement. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf := fun n => (env.getModuleIdxFor? n).map fun i => mods[i.toNat]!
  let read := [``ByteValidator.H, ``ByteValidator.Cfg, ``ByteValidator.Validator, ``ByteValidator.Supply].filterMap modOf
  let mut work := [``ByteValidator.Supply, ``ByteValidator.Level]
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut lib : Array Name := #[]
  while !work.isEmpty do
    let n := work.head!; work := work.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let m := (modOf n).getD .anonymous
    if read.contains m then
      if c.isTheorem then continue
      work := c.getUsedConstantsAsSet.toList ++ work
      if let .inductInfo i := c then work := i.ctors ++ work
    else if [`Init, `Std, `Lean, `Mathlib, `Batteries, `Standards].contains m.getRoot then lib := lib.push n
    else out := out.push n
  logInfo m!"outside the files of the statement and the libraries: {out.map fun n => (n, modOf n)}"
  logInfo m!"choice in data: {lib.filter fun n => [`Classical.choice, `Classical.choose, `Exists.choose, `Classical.epsilon, `Classical.indefiniteDescription, `Nonempty.some].contains n}"
  logInfo m!"library constants {lib.size}"
  let unused := env.constants.map₁.toList.filterMap fun (n, c) => if read.contains ((modOf n).getD .anonymous) && !seen.contains n && !n.isInternalDetail && c.isDefinition && !(isAuxRecursor env n) && !(isNoConfusion env n) then some n else none
  logInfo m!"defined there but not reached: {unused}"
