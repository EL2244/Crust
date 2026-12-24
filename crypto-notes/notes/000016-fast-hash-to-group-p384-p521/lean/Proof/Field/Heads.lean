import Gen.Field
import Gen.P384
import Gen.P521
import Gen.P384Runs
import Gen.P521Runs
/-! # A routine that one text leaves open has the parameters of its definition in another

C compares the types of a declaration and a definition, but not the lengths of arrays. -/
open Lean Elab Command Isa HashToGroup.ReadC

run_cmd do
  let read (path : String) : CommandElabM (List Func) := do
    let ts := (tokens ('\n' :: (← readSource path).toList) #[]).filter (!·.startsWith "#")
    pure (← ofExcept (((file #[] #[]).run ts).run 0)).1.2.toList
  let head (f : Func) := (f.ret, f.params.map fun p => (p.ty, p.len, p.const))
  let field ← read "../../../code/c/field/portable.c"
  for (c, n) in [(384, 17), (521, 17)] do
    let (maps, runs) := (← read s!"../../Gen/p{c}.c", ← read s!"../../Gen/p{c}Runs.c")
    let pairs := [(maps, field), (maps, runs.filter (·.name.startsWith "p")), (runs, field)].flatMap fun (fs, gs) =>
      fs.flatMap fun f => (gs.filter (·.name == f.name)).map (f, ·)
    unless pairs.length == n do throwError "{pairs.length} routines"
    for (f, g) in pairs do unless head f == head g do throwError "{f.name}: the parameters differ"
