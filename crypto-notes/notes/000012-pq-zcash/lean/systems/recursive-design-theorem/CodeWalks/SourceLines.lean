import Validator.Validator
/-! Distinct source lines under verifier, rows, codes, kids; with more and the chain's run; under all of theR (Mathlib and the Lean core not counted). -/
open Lean Elab Command Meta
def walk (env : Environment) (q : List Name) : CommandElabM (Std.HashMap Name Name) := do
  let cs := (Compiler.CSimp.ext.getState env).map; let mut seen : Std.HashMap Name Name := {}; let mut q := q.map (·, Name.anonymous)
  while !q.isEmpty do
    let (n, p) := q.head!; q := q.tail
    if seen.contains n then continue
    let some c := env.find? n | continue
    if c.isTheorem || (← liftTermElabM (try isProp c.type <||> forallTelescopeReducing c.type (fun _ b => pure b.isProp) catch _ => pure false)) then continue
    seen := seen.insert n p
    let m := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous; if [`Init, `Lean, `Std].contains m.getRoot then continue
    q := (((c.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD [] ++ ((cs.find? n).map (·.toDeclName)).toList ++ (Compiler.getImplementedBy? env n).toList).map (·, n) ++ q
  pure seen
run_cmd do
  let env ← getEnv; let md := fun n => ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous
  let A := [``ReadStatement.dec, ``ReadStatement.accN, ``ReadStatement.rowsN, ``ReadStatement.codeN, ``ReadStatement.passN, ``ReadStatement.accI, ``ReadStatement.rowsI, ``ReadStatement.lanesI, ``ReadStatement.codeI, ``ReadStatement.passI, ``ReadStatement.adv, ``ReadStatement.kidsN, ``ReadStatement.kidsI]
  for f in [A, A ++ [``ReadStatement.moreN, ``ReadStatement.moreI, ``ReadStatement.chain], [``ReadStatement.theR]] do
    let t ← walk env f; let mut s : Std.HashSet (Name × Nat) := {}
    for x in t.toList do if ! [`Init, `Lean, `Std, `Mathlib, `Batteries].contains (md x.1).getRoot then if let some r ← findDeclarationRanges? x.1 then s := s.insertMany ((List.range' r.range.pos.line (r.range.endPos.line + 1 - r.range.pos.line)).map (md x.1, ·))
    logInfo m!"{f.length} fields: lines {s.size}, modules {(Std.HashSet.ofList (s.toList.map (·.1))).size}"
