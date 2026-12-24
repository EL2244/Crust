import LedgerRules.Wallet
import ChainedChange.DummySlotDef
/-! Parts of the device rule for logs, executable; off switches a check or a hash input off for negative tests.
    The words under a seed are free (a device that fixes them from vr tests more, so the theorems cover it). -/
namespace LedgerRules.ChainCircuits.LineRules
variable {W : Type} [DecidableEq W] (o : Ops W) (off : Nat → Bool) (ι : Bool) (cf : List W → Bool)
abbrev tk := 240   -- the memo's key tag: change seeds and the inner hash of padL
abbrev tl := 140
structure Ev (W : Type) where (tau r be n psi x : W)
def Ev.pk (e : Ev W) (au : W) : W := o.H DomainTagNumber.pk [o.H DomainTagNumber.ow [au, e.be], e.n]
def Ev.g (e : Ev W) (au : W) : W := o.H DomainTagNumber.cm [o.H DomainTagNumber.k [e.r, e.pk o au], e.psi, e.x]
def rcmOf (s : Nat × List W) (psi : W) : W := o.H DomainTagNumber.rcm [o.H s.1 s.2, psi]
def padL (rho : W) (xs : List W) (D : W) : W := o.H DomainTagNumber.pad [rho, o.H tk (xs ++ [if off 161 then zero o else D])]
def req (au : W) (q : SReq W) : List (W × U) := q.cells.flatMap fun y => y.acts.zipIdx.filterMap fun t => t.1.vr.map fun r =>
  (DummySlotRows.key (val o) ι r (owOf (val o) au (y.blinds.getD t.2 au)), DummySlotRows.b (val o) r)
/-- cf: the words of a change seed of the line. Other outputs: voids, or seeds that are no such change seed. -/
def other (sds : List (Nat × List W)) (m : Note W) : Bool := m.pk == zero o || sds.any fun s => (off 162 || !(s.1 == tk && cf s.2)) && m.rcm == rcmOf o s m.psi
def whole (q : SReq W) : Bool := q.lo == 0 && q.hi == q.hd.As.length
/-- what a press off the line tests -/
def offLine (q : SReq W) (sds : List (Nat × List W)) : Bool := whole q && (q.acts false).all (other o off cf sds)
def pass (l : List (Nat × Bool)) : Bool := l.all fun c => off c.1 || c.2
end LedgerRules.ChainCircuits.LineRules
