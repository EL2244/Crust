import Acceptance.WalletRows.Calls
import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.Full
/-! What is held of an item; tests of files. -/
namespace ByteValidator
open ReferenceRows
/-- What the prover holds of an item: statement, coins, the group's strings, the device's reply (read only if g < R). -/
structure Held where
  (x : Stmt) (co : Str) (b : GS) (y : List Str)
/-- Covers and places for all lists on both steps. -/
def Files.coversBoth (fl : Files Lib) : Bool := SealFront.covers [fl.x.pair, fl.x.full, fl.x.pair1, fl.x.full1]
/-- The tests that only the honest side needs, at every step. -/
def Files.testHonest (fl : Files Lib) (r : Coin) : Bool := fl.coversBoth && (List.range (fl.x.two.toNat + 1)).all fun s =>
  ((fl.at s).tb.full fl.x.ap.hm && (fl.on s).fixedCoins) && (fl.on s).agree3 (xR r) (wR r)
end ByteValidator
