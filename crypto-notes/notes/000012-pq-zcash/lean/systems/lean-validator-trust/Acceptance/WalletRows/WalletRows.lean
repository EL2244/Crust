import Acceptance.WalletRows.PaymentStatement
import Acceptance.WalletRows.HonestProver
/-! The rows of a wallet's group, as bits. -/
namespace ByteValidator
def Tables.bits (T : Tables) (X : Array (Array BRow)) (j b i : Nat) : Bool :=
  let g := T.g[j - 56]!; 56 ≤ j && j - 56 < T.g.size && cellOf X (b, g % 32, g / 32) (ie i) = 1
def bitOf (c : Cfg) (fl : Files Lib) (W : Wal) (x : Stmt) : Nat → Nat → Nat → Bool :=
  fl.tb.bits (fill fl.tb.K c x (W.po c fl.x.ap.hm) (W.wit c) (W.seat c) (W.more c))
end ByteValidator
