import Isa.A64.AbiJobs
import Isa.A64.Layer
import Isa.AbiJoin
/-!
# AArch64 functions of public data

The counterpart of `SysVPublic` and of the checks of `AbiJoin.lean`.  The proofs are in `AbiPublicSound.lean`.
-/
namespace Isa.A64
open Isa Core X86 Sym

/-- `Aapcs` without the statements on time and on clearing. -/
def AapcsPublic (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∀ s u, Pre env p g s →
    ∃ n s' tr, run env n u s = some (s', tr) ∧ Post g s s' ∧
      spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧ ∀ e ∈ tr, Safe env p g s.reg e

def checkAtR (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (tail : Nat) (r : Nat) : Bool :=
  match Sym.check p (e.jobs p.data.length r).1, Sym.checkR p (e.jobs p.data.length r).2 [tail] with
  | some (c1, g1), some (c2, g2) =>
    decide (g1 = f1) && decide (g2 = f2) && abiCheck e.sig p.data.length e.m r { c1 with pub := [] } { c2 with pub := [] } &&
      decide (wiring e.sig p.data.length { c1 with pub := [] } { c2 with pub := [] } f2.nIn = w)
  | _, _ => false

/-- The second part calls `tail` once, and otherwise the listed functions. -/
def checkR (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (tail : Nat) (ids : List Nat) : Bool :=
  e.m % 16 == 0 && 0 < e.m && (List.range (e.m / 16)).all (fun i => checkAtR p e f1 f2 w tail (16 * i)) &&
  callsIn ids f1.body && (Isa.atCall tail f2.body).any fun x => callsIn ids x.1 && callsIn ids x.2.2.2

def relAt (p : Program) (e : Entry) (f2 : Fn) (rel : List Nat) (r : Nat) : Bool :=
  match Sym.check p (e.jobs p.data.length r).1, Sym.checkR p (e.jobs p.data.length r).2 rel with
  | some (c1, g1), some (c2, g2) =>
    g1.body.isEmpty && decide (g2 = f2) && abiCheck e.sig p.data.length e.m r c1 c2 &&
      (wiring e.sig p.data.length c1 c2 f2.nIn).plain true f2.nIn f2.outs.length
  | _, _ => false

/-- A function on words, with a status, whose callees in `rel` are known by relations. -/
def rel (p : Program) (e : Entry) (f2 : Fn) (rel : List Nat) : Bool :=
  e.m % 16 == 0 && 0 < e.m && (List.range (e.m / 16)).all (fun i => relAt p e f2 rel (16 * i)) &&
  e.first.uses.isEmpty && f2.body.all (!isAssert ·) && onWords e.sig && (e.sig.places p.data.length false).length == f2.nIn

end Isa.A64
