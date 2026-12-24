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
def Shape (c : Cfg) (fl : Files Lib) (x : Stmt) : Prop := (x.fill (zero 420) []).Fits ∧ x.pid = c.pid ∧ x.K = fl.tb.K ∧ x.step = 0 ∧ x.g = 0 ∧ 0 < x.R ∧
  (x.n + 1) / 2 = 1 ∧ x.recs.flatten.length < 2 ^ 32 ∧ x.br = 0
end ByteValidator
