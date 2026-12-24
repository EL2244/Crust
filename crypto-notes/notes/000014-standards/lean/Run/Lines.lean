import Run.Value

/-! `run FILE…` runs the vectors in the files and fails if any line fails or a file has none. With `--stop`
first, it prints the first line that fails and stops. -/
namespace Run
variable (ops : List Op)

/-- `none` if the line passes, and otherwise what went wrong. -/
def runLine (line : String) : Option String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | [] => some "empty line"
  | op :: rest =>
    let (args, want) := rest.span (· ≠ "=>")
    match ops.lookup op, args.mapM Value.parse, (want.drop 1).mapM Value.parse with
    | some f, some args, some want' =>
      match f args with
      | some got => if want.head? = some "=>" ∧ got == want' then none else some s!"got {" ".intercalate (got.map (·.show))}"
      | none => some "arguments of the wrong form"
    | none, _, _ => some "unknown operation"
    | _, _, _ => some "unreadable value"

def run (args : List String) : IO UInt32 := do
  let mut ok := true
  for file in args.erase "--stop" do
    let lines := (← IO.FS.lines file).toList.zipIdx.filter fun (l, _) => l ≠ "" ∧ !l.startsWith "#"
    let tasks := lines.map fun (l, i) => (i + 1, Task.spawn fun _ => runLine ops l)
    if args.contains "--stop" then
      if let some ((l, _), _) := (lines.zip tasks).find? (·.2.2.get.isSome) then
        IO.println l; (← IO.getStdout).flush; IO.Process.forceExit 1
    let failed := tasks.filterMap fun (i, t) => t.get.map (i, ·)
    for (i, why) in failed.take 3 do IO.println s!"{file}:{i}: {why}"
    IO.println s!"{file}: {lines.length - failed.length} of {lines.length} pass"
    if failed ≠ [] ∨ lines = [] then ok := false
  return if ok then 0 else 1

end Run
