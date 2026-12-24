import Lean
import Isa.Text
import Isa.Sem
/-! With X86 and A64 naming lists of forms: fails if a mnemonic or a kind of operand of the model occurs in no form that has a meaning (apart from traps,
and from cntd and rev32 of vectors, which the parser does not read). -/
open Isa Isa.Core Lean
run_meta do
  let mut seen : Std.HashSet String := {"Isa.X86.SMn.ud", "Isa.A64.Ins.udf", "Isa.A64.Ins.cntd", "Isa.A64.VUnary.rev32"}
  for (list, a64) in [("X86", false), ("A64", true)] do
    for f in ← IO.FS.lines (← IO.getEnv list).get! do
      let i := do (← if a64 then A64.parseRaw f.toList 256 else X86.parseRaw true f.toList).resolve fun _ => pure (Sym.code 1, 0)
      if let .ok i := i then if (sem i).isSome then
        for w in (reprStr i.mn).split (fun c : Char => [' ', '(', ')', ',', '\n'].contains c) do seen := seen.insert w.toString
  for (t, c) in (← getEnv).constants.map₁.toList do
    if let .inductInfo v := c then if [`Isa.X86, `Isa.A64].contains t.getPrefix && ![``A64.Tok, ``X86.Shift].contains t && v.ctors.length > 1 then
      for k in v.ctors do unless seen.contains k.toString do logError m!"not reached: {k}"
