import Validator.ValidatorProofs.Arith
import Validator.ValidatorProofs.LedIface
import Validator.ValidatorParts.Census
/-! Rows = relation: the statement (proved as ByteValidator.rows). -/
open Polynomial
namespace ByteValidator
/-- The ports that the ledger reads, from the words of 16 bytes po (y0 0-7, y1 8-15, B 16-19, B' 20-23). -/
def portsOf (po : ℕ) : Ports := ⟨fun j => le 64 (po / 2 ^ (512 * j)), fun j => le 64 (po / 2 ^ (1024 + 512 * j)), le 64 (po / 2 ^ 2048), le 64 (po / 2 ^ 2560)⟩
/-- a is one of the bit rows w. -/
def IsRow (T : Tables) (w : Fin T.nw → Fin 64 → F2[X]) (a : St) : Prop :=
  ∃ (j : Fin T.nw) (b : Fin 64), j.1 < 56 + T.g.size ∧ ∀ n < 1600, b2 (ubit a[n / 64]! (n % 64)) = cf F2 (if n < 1560 then n + 64 else n - 1539) (w j b)
def RowsRel : Prop := ∀ (T : Tables) (k : T.Ok) (c : Cfg) (x : Stmt) (po : ℕ) (w : Fin T.nw → Fin 64 → F2[X]), T.census = true →
  Stmt.Fits {x with stub := zero 420} → x.pid = c.pid → x.K = T.K → (Tables.inner x po k).Wit w →
  ∃ v, Rel c (fun s => ∀ a ∈ (sponge s).1, IsRow T w (mid a 0)) x (portsOf po) v
end ByteValidator
