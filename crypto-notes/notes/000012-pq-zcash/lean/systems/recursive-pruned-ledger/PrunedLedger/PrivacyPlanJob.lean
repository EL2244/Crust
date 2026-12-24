import PrunedLedger.CoinPlans
import PrunedLedger.HidingMoves
/-! A plan of the privacy game as a Job -/
namespace PrunedLedger
open M
variable {U : Nat} (P : Rows) (S : Setup) (ω : Hide.K Tag Nat → Nat)
/-- P and S hold the row r under the branch number of ext -/
def Match (T : Table) (r : Row) (ext : List Nat) : Prop := T.par r = P.of ext ∧ r.file = S.file (ext.getD 0 0) ∧
  r.lam = S.lam (ext.getD 0 0)
def jobOf (r : Row) (e : Entry U Nat) : Job :=
  let E : Env U Nat := envR S ω; let x := S.acct e.a; let at' := fun i => ω (.atom i); let sg := S.sg e.a (e.q.text.getD 0 0)
  ⟨r, ⟨x.thr, x.mem.map fun i => (S.pub (E.r i), S.tk E.H at' i), E.vr e.a⟩,
    sg.zipIdx.map fun π => let i := x.mem.getD π.1 0
      ⟨π.1, E.r i, E.H .prf [S.kid E.H at' i 2, (S.key i).2.1, (S.key i).2.2], e.co E 7 (3 + 2 * π.2)⟩,
    default, 0, e.q, e.co E, e.q.text.tail⟩
/-- the effecting data that Release shows -/
def released (e : Entry U Nat) : Eff Nat := let E : Env U Nat := envR S ω
  { e.eff P E with memo := e.q.text.tail ++ (ccCalls (e.ots P E)).map (·.val E.H) }
end PrunedLedger
