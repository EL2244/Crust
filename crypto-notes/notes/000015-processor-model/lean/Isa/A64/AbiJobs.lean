import Isa.AbiJobs
import Isa.A64.AbiCheck
/-!
# Checking an AArch64 function for every alignment of the stack

As for x86 (`AbiJobs.lean`, whose `Entry` and `Entry.jobs` serve here too): the two parts of the function are
executed symbolically once for each residue of sp modulo `m` (a multiple of 16, since sp is a multiple of 16 at a
call).  The soundness of the check is in `AbiJobsSound.lean`.
-/
namespace Isa.A64
open Isa Core X86 Sym

def checkAt (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (r : Nat) : Bool :=
  match Sym.check p (e.jobs p.data.length r).1, Sym.check p (e.jobs p.data.length r).2 with
  | some (c1, g1), some (c2, g2) =>
    decide (g1 = f1) && decide (g2 = f2) && abiCheck e.sig p.data.length e.m r c1 c2 &&
      decide (wiring e.sig p.data.length c1 c2 f2.nIn = w)
  | _, _ => false

/-- The residues `16 i` for `i` from `a` to `a + n - 1`. -/
def checkFrom (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkAt p e f1 f2 w (16 * (a + n)) && checkFrom p e f1 f2 w a n

def check (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) : Bool :=
  e.m % 16 == 0 && 0 < e.m && checkFrom p e f1 f2 w 0 (e.m / 16)

end Isa.A64
