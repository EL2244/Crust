import Isa.Sym.Rel
import Isa.Text
/-!
# Controls for the discipline of the stack, in `check` and `checkR`

A word below the line (128 bytes under `rsp`) may have been overwritten by a signal.  Both executors forget a word that
has been stored and has then come below the line, and, since `Guard.init` counts every byte below the line at the start as
lost, a word that the precondition names below the line: the case of a saved register across the cut between the two parts
of a function.  What the contract then says of `rbx`, which the code reloads, shows it; the control is the same load of a
word that stays in the red zone.  The loads go through an index register (zero), so that the word is not observed.
-/
namespace Isa.Sym.GuardTest
open Isa Core X86

/-- `f_x` saves `rbx` at the bottom of a frame, moves `rsp` back up past it, down again, and reloads it; `g_x` moves
`rsp` down and reloads the word 1024 bytes below where `rsp` began, `h_x` the word 56 bytes below. -/
def prog : Program := Program.ofText ["#include \"fastp_asm.h\"\nFASTP_TEXT t_x\n" ++
  "FASTP_FUNC f_x\n  leaq -1024(%rsp), %rsp\n  movq %rbx, (%rsp)\n  leaq 1024(%rsp), %rsp\n  leaq -1024(%rsp), %rsp\n  xorl %ecx, %ecx\n  movq (%rsp,%rcx,1), %rbx\n  leaq 1024(%rsp), %rsp\n  retq\nFASTP_END f_x\n" ++
  "FASTP_FUNC g_x\n  leaq -1024(%rsp), %rsp\n  xorl %ecx, %ecx\n  movq (%rsp,%rcx,1), %rbx\n  leaq 1024(%rsp), %rsp\n  retq\nFASTP_END g_x\n" ++
  "FASTP_FUNC h_x\n  xorl %ecx, %ecx\n  movq -56(%rsp,%rcx,1), %rbx\n  retq\nFASTP_END h_x\n"]

/-- A job from the label: the stack from base 0, `rsp` at offset 2048 with the return address there (input 1), and
`rbx` input 0, or the word at offset `o` input 0 and `rbx` zero.  Both inputs are only moved, as saved registers are. -/
def job (name : String) (steps : Nat) (below : Option Nat := none) : Job :=
  { entry := (prog.labels.lookup name).getD 0, regions := [⟨0, 0, 2048, true⟩, ⟨0, 2048, 2056, false⟩], aligns := [(0, 16, 0)],
    pre := [(.reg 4, .ptr 0 2048), (.cell 0 256, .inp 1)] ++
      (match below with | some o => [(.cell 0 (o / 8), .inp 0), (.reg 3, .c 0)] | none => [(.reg 3, .inp 0)]),
    nArg := 0, pub := [], outs := [], steps, uses := [] }

/-- What the contract says of `rbx` afterwards. -/
def rbx (r : Option (Contract × Fn)) : Option Val := r.bind fun r => r.1.post.lookup (.reg 3)

-- a word stored, come below the line and reloaded within one job: forgotten by both
#guard rbx (check prog (job "f_x" 9)) == some .any
#guard rbx (checkR prog (job "f_x" 9) []) == some .any
-- a word named below the line at the start (the other side of a cut): forgotten by both
#guard rbx (check prog (job "g_x" 6 (some 1024))) == some .any
#guard rbx (checkR prog (job "g_x" 6 (some 1024)) []) == some .any
-- control: a word in the red zone at the start is kept by both
#guard rbx (check prog (job "h_x" 4 (some 1992))) == some (.inp 0)
#guard rbx (checkR prog (job "h_x" 4 (some 1992)) []) == some (.inp 0)

end Isa.Sym.GuardTest
