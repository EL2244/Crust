import Acceptance.AcceptanceProofs.Goes
import Acceptance.AcceptanceProofs.Made
import Acceptance.Spec
/-! Words of the join: branch 0, step 0; one form, one group, one seat. -/
namespace ByteValidator
def Sa (p : Pt) : Prop := p[0]! = 1 ∨ p[0]! = 2
def Sq (p : Pt) : Prop := p[0]! = 4
def Sg (p : Pt) : Prop := ¬ p[0]! < 32
def Sr (p : Pt) : Prop := Sg p ∧ p[5]! = 2
def Stmt.fill (x : Stmt) (stub as : Str) : Stmt := {x with stub := stub, as := as}
/-- The ledger's part of V on blocks of branch 0. -/
def lm (c : Cfg) (nf : Nets Lib) (g : Log) : LS → MS → List Str → Option (List Blk)
  | _, _, [] => some []
  | s, m, b :: bs => (s.step c nf.net g b).bind fun r => if r.2.br = 0 then
    (more c nf.net nf.k0.rules g s r.1 m b r.2).toOption.bind fun m' => (lm c nf g r.1 m' bs).map (r.2 :: ·) else none
def Shape (c : Cfg) (fl : Files Lib) (x : Stmt) : Prop := (x.fill (zero 420) []).Fits ∧ x.pid = c.pid ∧ x.K = fl.tb.K ∧ x.step = 0 ∧ x.g = 0 ∧ 0 < x.R ∧
  (x.n + 1) / 2 = 1 ∧ x.recs.flatten.length < 2 ^ 32 ∧ x.br = 0
/-- On g the ledger takes the blocks bl with any stub, approval and seal; they parse to ch. -/
def Blocks (c : Cfg) (nf : Nets Lib) (L : ℕ) (ch : Chain) (x : Stmt) (bl : Str → Str → Str → List Str) (g : Log) : Prop :=
  ∀ st as sl : Str, st.length = 420 → as.length = 180 → sl.length ≤ L → ∃ s ks k, LS.init c g = some s ∧ lm c nf g s .init (bl st as sl) = some (ks ++ [k]) ∧
    (∀ q ∈ ks, q.ys = [] ∧ rlog q.cols = none) ∧ k.ys.map (·.st) = [[x.fill st as]] ∧ (rlog k.cols).map (·.1) = some [([0], sl)] ∧ parse c (bl st as sl) = some ch
end ByteValidator
