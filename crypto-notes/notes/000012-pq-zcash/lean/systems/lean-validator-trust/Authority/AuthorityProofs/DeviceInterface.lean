import Authority.ApprovalTables.Device
import Validator.ValidatorProofs.Coin
/-! What the device gives (proved as z1 : Adj → Z1), and what it takes. -/
namespace ByteValidator.ApprovalWords
def Adj : Prop := ∀ (T : ApTab) (r th t : V), Ok T → r.size = 4 → (∀ g : ℕ, t[g]! ∈ Sub 16) →
  (wts T r th).2 + dot (des th) (parts T t r) 136 = dot (wts T r th).1 t 4320
/-- For all coins and wires that meet the table, a bijection of tapes turns the core's messages and opened columns into expand's. -/
def Z1 : Prop := ∀ (T : ApTab) (v pc c1 c2 : Str) (pl : List ℕ), Ok T → 2176 ≤ v.length → Holds T (bytesV v) (ckw pc) →
  pl.Nodup → pl.length = 37 → (∀ p ∈ pl, p < 1024) → ∃ e : Wd 24426 ≃ Wd 24426, ∀ s, let D := core T v s.1
    (D.m2 c1, D.m3 c1 c2, pl.map D.col) = expand T pc c1 c2 pl (e s).1
end ByteValidator.ApprovalWords
