import Isa.Text
import Isa.Sem
/-! `shown x86|a64 FORMS`: for each form, the rules that show something of it and the locations that it leaves unspecified, or why it has no meaning. -/
open Isa Isa.Core

def main (args : List String) : IO Unit := do
  for f in ← IO.FS.lines args[1]! do
    let i := do (← if args[0]! == "a64" then A64.parseRaw f.toList A64.anyVl else X86.parseRaw true f.toList).resolve fun _ => pure (Sym.code 1, 0)
    match i with
    | .error e => IO.println s!"{f}\tNOT READ {e}"
    | .ok i => match Instr.effect i with
      | none => IO.println s!"{f}\tNO MEANING"
      | some μ => IO.println s!"{f}\t{" ".intercalate ((LeakRule.all.filter fun r => !(r.shows i μ).isEmpty).map fun r => ((reprStr r).splitOn ".").getLast!)}\t{μ.undef}"
