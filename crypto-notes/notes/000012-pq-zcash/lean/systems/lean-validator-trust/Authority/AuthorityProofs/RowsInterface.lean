import Validator.ValidatorProofs.RowsIface
import Authority.AuthorityProofs.LedgerInterface
import Authority.ApprovalTables.Census
/-! Rows = the whole relation: the statement, proved as rowsWhole. -/
open Polynomial
namespace ByteValidator
def RowsRelCensus : Prop := ∀ (T : Tables) (k : T.Ok) (c : Cfg) (x : Stmt) (po : ℕ) (w : Fin T.nw → Fin 64 → F2[X]) (hm : Str), T.census = true →
  T.censusFacts hm = true → Stmt.Fits {x with stub := zero 420} → x.pid = c.pid → x.K = T.K → (Tables.inner x po k).Wit w →
  ∃ v s, RelSeat c (fun s => ∀ a ∈ (sponge s).1, IsRow T w (mid a 0)) (fun k Y pc => pc = lk hm k Y) x (portsOf po) (le 112 (po / 2 ^ 13568)) v s
end ByteValidator
