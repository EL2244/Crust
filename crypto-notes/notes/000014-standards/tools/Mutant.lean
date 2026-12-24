import Lean
/-!
`lean --run Mutant.lean MODULE` elaborates the file of the module once and keeps the state before each command. Each
line of input is `POSITION DIR`, where DIR holds a copy of the file that is changed from this byte on. The copy is
elaborated from the command at that position. The answer is its first error, or `ok` once the compiled files are in DIR.
-/
open Lean Elab Frontend

def firstError (s : Command.State) : IO (Option String) := do
  let later := s.snapshotTasks.flatMap fun t => t.get.getAll.flatMap (·.diagnostics.msgLog.toArray)
  let some m := (s.messages.toArray ++ later).find? (·.severity == .error) | return none
  return some ((← m.data.toString).replace "\n" " ")

/-- Elaborates the commands up to the first error, and gives the state before each. -/
partial def commands (before : Array State) : FrontendM (Array State × Option String) := do
  modify fun s => {s with commands := #[], commandState.messages := {}, commandState.snapshotTasks := #[],
                          commandState.infoState := {enabled := false}}
  let before := before.push (← get)
  let s ← get
  let scope := s.commandState.scopes.head!
  let context := {env := s.commandState.env, options := scope.opts, currNamespace := scope.currNamespace,
                  openDecls := scope.openDecls}
  if (Parser.parseCommand (← read).inputCtx context s.parserState {}).2.2.hasErrors then return (before, some "syntax")
  let done ← processCommand
  if let some e ← firstError (← getCommandState) then return (before, some e)
  if done then return (before, none) else commands before

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let file := args[0]!
  let name := (file.replace "/" ".").toName
  let input (dir : String) := return Parser.mkInputContext (← IO.FS.readFile s!"{dir}/{file}.lean") s!"{file}.lean"
  let inputCtx ← input "."
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Options.empty.setBool `autoImplicit false
  let (env, _) ← processHeader header opts messages inputCtx (trustLevel := 1024) (mainModule := name)
  let start : State := {commandState := Command.mkState env {} opts, parserState, cmdPos := parserState.pos}
  let ((before, none), _) ← (commands #[] {inputCtx}).run start | throw (.userError "the file has an error")
  let stdout ← IO.getStdout
  repeat
    let [position, dir] := (← (← IO.getStdin).getLine).trimAscii.toString.splitOn " " | break
    let some s := before.findRev? (·.parserState.pos.byteIdx ≤ position.toNat!) | break
    let ((_, error), s) ← (commands #[] {inputCtx := ← input dir}).run s
    if error.isNone then
      let env := s.commandState.env
      writeModule env s!"{dir}/{file}.olean"
      IO.FS.writeFile s!"{dir}/{file}.c"
        (← (Compiler.LCNF.emitC name).toIO' {fileName := file, fileMap := default} {env})
    stdout.putStrLn (error.getD "ok"); stdout.flush
