import Isa.AbiJobs
import Isa.AbiPublic
import Isa.Layer
import Isa.Routine
import Isa.Sym.Merge
import Isa.Sym.Rel
/-!
# A public function with one branch, inside which a routine is called that is known by a relation only
-/
namespace Isa
open Core X86 Sym

/-- All calls go to the listed functions. -/
def callsIn (ids : List Nat) (l : List Stmt) : Bool := l.all fun | .app g _ _ => ids.contains g | _ => true

/-- The statements before the first call of `f`, its arguments and results, and the statements after it. -/
def atCall (f : Nat) : List Stmt → Option (List Stmt × List Atom × Nat × List Stmt)
  | [] => none
  | s :: r => match s with
    | .app g a k => if g = f then some ([], a, k, r) else (atCall f r).map fun x => (s :: x.1, x.2)
    | _ => (atCall f r).map fun x => (s :: x.1, x.2)

/-- The two outcomes `ja`, `jb` of the branch join to `M`; the functions `rel` are called after the branch only. -/
def joinCheckL (p : Program) (rel : List Nat) (ids : List Nat) (ja jb : Job) (c : Contract) (T E M : Fn) (t e : Nat) : Bool :=
  match checkR p ja rel, checkR p jb rel with
  | some (ca, A), some (cb, B) =>
    joinOk ca cb c A B T E M t e && callsIn (rel ++ ids) A.body && callsIn (rel ++ ids) B.body &&
      (atAssert A.body).any fun x => callsIn ids x.1
  | _, _ => false

def joinCheck (p : Program) (J : Nat) := joinCheckL p [J]

def Entry.checkAtR (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (tail : Nat) (low : Bool) (r : Nat) : Bool :=
  match Sym.check p (e.jobs p.data.length r).1, checkR p (e.jobs p.data.length r).2 [tail] with
  | some (c1, g1), some (c2, g2) =>
    decide (g1 = f1) && decide (g2 = f2) &&
      (if low then abiCheckP else abiCheck) e.sig p.data.length e.m r { c1 with pub := [] } { c2 with pub := [] } &&
      decide (wiring e.sig p.data.length { c1 with pub := [] } { c2 with pub := [] } f2.nIn = w)
  | _, _ => false

/-- The second part calls `tail` once, and otherwise the listed functions. -/
def Entry.checkR (p : Program) (e : Entry) (f1 f2 : Fn) (w : Wiring) (tail : Nat) (ids : List Nat) (low := false) : Bool :=
  e.m % 16 == 0 && 0 < e.m && (List.range (e.m / 16)).all (fun i => e.checkAtR p f1 f2 w tail low (16 * i + 8)) &&
  callsIn ids f1.body && (atCall tail f2.body).any fun x => callsIn ids x.1 && callsIn ids x.2.2.2

def Entry.relAt (p : Program) (e : Entry) (f2 : Fn) (rel : List Nat) (r : Nat) : Bool :=
  match Sym.check p (e.jobs p.data.length r).1, Sym.checkR p (e.jobs p.data.length r).2 rel with
  | some (c1, g1), some (c2, g2) =>
    g1.body.isEmpty && decide (g2 = f2) && abiCheck e.sig p.data.length e.m r c1 c2 &&
      (wiring e.sig p.data.length c1 c2 f2.nIn).plain true f2.nIn f2.outs.length
  | _, _ => false

/-- A function on words, with a status, whose callees in `rel` are known by relations. -/
def Entry.rel (p : Program) (e : Entry) (f2 : Fn) (rel : List Nat) : Bool :=
  e.m % 16 == 0 && 0 < e.m && (List.range (e.m / 16)).all (fun i => e.relAt p f2 rel (16 * i + 8)) &&
  e.first.uses.isEmpty && f2.body.all (!isAssert ·) && e.sig.onWords && (e.sig.places p.data.length false).length == f2.nIn

end Isa
