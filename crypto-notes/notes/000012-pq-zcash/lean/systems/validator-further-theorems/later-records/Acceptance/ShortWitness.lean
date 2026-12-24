import Acceptance.Spec
import Hiding.Code.ProverSimulator
/-! On files that V takes, rows force the last clause of the relation: some key of 32 bytes opens the ports to a short witness of their words. Paths and reads
are not tied to the rows here (they exist by counting; Bounds covers them). Its words reach the relation, the loaders, tbOf, Tables.inner and Wit.
No game, no chance; not joined to Bounds. That ke lies at its fixed cells is tested at load, not stated. Nothing on quantum readers. -/
namespace ByteValidator
def RowsEncrypt : Prop := ∀ c fl r g bs, theN.run c fl r g bs ≠ none → ∀ b ≤ c.brs.length, ∀ i < ((Raws.of fl).load.net.steps.getD b []).length,
  let T := Mk.tbOf fl b i; ∃ k : T.Ok, ∀ x po v, Stmt.Fits {x with stub := zero 420} → x.pid = c.pid → x.K = T.K → po < 2 ^ 14464 →
    (x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0) → (Tables.inner x po k).Wit v → ∃ w s z, RelFull c (theN.hm fl) x po w s z
end ByteValidator
