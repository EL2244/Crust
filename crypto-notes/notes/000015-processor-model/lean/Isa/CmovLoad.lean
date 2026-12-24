import Isa.Fetch
/-!
# Conditional moves from memory

In the model a `cmov` from memory always loads.  A processor that skips the load of an untaken one would show the condition, so code for secrets keeps to
`cmov` between registers.  These are the tests for a text and for the events of a run on bytes.
-/
namespace Isa
open Core

def Core.Instr.cmovLoad (i : Instr) : Bool := (i.mn matches .s (.cmov _)) && i.ops.any (· matches .mem _)

def Core.Program.noCmovLoad (p : Program) : Bool := p.code.all (!·.cmovLoad)

def NoCmovLoad (m : Mem) (es : List Event) : Prop := ∀ e ∈ es, ∀ x, (X86.fetch m).code e.rip = some x → x.1.cmovLoad = false

example : Instr.cmovLoad { mn := .s (.cmov .b), ops := [.r 0 64, .mem { base := some 6, size := 8 }] } ∧
    !Instr.cmovLoad { mn := .s (.cmov .b), ops := [.r 0 64, .r 1 64] } := by decide

end Isa
