import Acceptance.WalletRows.Calls
import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.Full
/-! What is held of an item. -/
namespace ByteValidator
open ReferenceRows
/-- What the prover holds of an item: statement, coins, the group's strings, the device's reply (read only if g < R). -/
structure Held where
  (x : Stmt) (co : Str) (b : GS) (y : List Str)
end ByteValidator
