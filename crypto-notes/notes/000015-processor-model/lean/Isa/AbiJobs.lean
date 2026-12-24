import Isa.Abi
import Isa.Sym.Exec
/-!
# Checking a System V function for every alignment of the stack

The two parts of the function are executed symbolically once for each residue of the stack pointer.
The jobs are those of one residue with the frame moved.  Where outputs may lie on inputs (the public functions),
no byte of a buffer is read or written twice.
-/
namespace Isa
open Core X86 Sym

/-- Moves what lies below offset `top` of the stack up by `d` bytes. -/
structure Move where
  nD : Nat
  top : Nat
  d : Nat

def Move.place (v : Move) : Place → Place
  | .cell b k => if b = v.nD ∧ 8 * k < v.top then .cell b (k + v.d / 8) else .cell b k
  | pl => pl

def Move.val (v : Move) : Val → Val
  | .ptr b o => if b = v.nD ∧ o.toNat < v.top then .ptr b (o + BitVec.ofNat 64 v.d) else .ptr b o
  | x => x

def Move.job (v : Move) (al : Nat × Nat × Nat) (j : Job) : Job :=
  { j with aligns := [al], pre := j.pre.map fun e => (v.place e.1, v.val e.2), outs := j.outs.map v.place }

/-- The jobs of both parts for the residue `r0` modulo `m` at which the frame lies lowest. -/
structure Entry where
  sig : Sig
  m : Nat
  r0 : Nat
  top : Nat
  first : Job
  second : Job
  deriving Repr, Inhabited

def Entry.jobs (e : Entry) (nD r : Nat) : Job × Job :=
  let v : Move := ⟨nD, e.top, (e.r0 + e.m - r) % e.m⟩
  let al := (nD, e.m, (r + e.m - e.sig.stack % e.m) % e.m)
  ({ v.job al e.first with once := e.sig.alias }, { v.job al e.second with once := e.sig.alias })

def Entry.checkAt (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (r : Nat) : Bool :=
  match check p (e.jobs p.data.length r).1, check p (e.jobs p.data.length r).2 with
  | some (c1, g1), some (c2, g2) =>
    decide (g1 = f1) && decide (g2 = f2) && abiCheck e.sig p.data.length e.m r c1 c2 &&
      decide (wiring e.sig p.data.length c1 c2 f2.nIn = w)
  | _, _ => false

/-- The residues `16 i + 8` for `i` from `a` to `a + n - 1`. -/
def Entry.checkFrom (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => e.checkAt p f1 f2 w (16 * (a + n) + 8) && e.checkFrom p f1 f2 w a n

def Entry.check (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) : Bool :=
  e.m % 16 == 0 && 0 < e.m && e.checkFrom p f1 f2 w 0 (e.m / 16)

end Isa
