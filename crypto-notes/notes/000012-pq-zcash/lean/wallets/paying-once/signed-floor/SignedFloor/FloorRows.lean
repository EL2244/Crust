import LedgerRules.Facts
/-! FLOOR: two further rows of V where a cell clears rho. No height in tau, no test of the bits. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.fl := 144
structure FRow (W B : Type) where (t x : W) (on : B) (p : Path W B)
variable {W N B : Type} (A : Alg W N B)
/-- right siblings read as 0 -/
def FRow.X (r : FRow W B) : W := A.sel r.on (A.climb DomainTagNumber.nd r.x (r.p.map fun s => (s.1, A.sel s.1 s.2 A.z))) A.z
def flr (x : VPub W N B) (w : VWit W N B) (r : FRow W B) : Cks W N B :=
  [(.slot 40, .eqW (w.clr A x) w.tr (A.H DomainTagNumber.fl [r.t, r.X A])), (.slot 41, .eqW (A.and (w.clr A x) r.on) w.rt (A.climb DomainTagNumber.nd r.x r.p))]
end LedgerRules.ChainCircuits
