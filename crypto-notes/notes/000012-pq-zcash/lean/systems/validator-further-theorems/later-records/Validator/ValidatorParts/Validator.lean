import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.CensusEquations
import Hiding.Code.HidingLoadTest
/-! The validator of stage 1. -/
namespace ByteValidator
open ReferenceRows
/-- Covers and places for all lists on both steps. -/
def Files.coversBoth (fl : Files Lib) : Bool := SealFront.covers [fl.x.pair, fl.x.full, fl.x.pair1, fl.x.full1]
/-- The tests that only the honest side needs, at every step. -/
def Files.testHonest (fl : Files Lib) (r : Coin) : Bool := fl.coversBoth && (List.range (fl.x.two.toNat + 1)).all fun s =>
  ((fl.at s).tb.full fl.x.ap.hm && (fl.on s).fixedCoins) && (fl.on s).agree3 (xR r) (wR r)
/-- Those tests, and the masks. -/
def Files.armed (fl : Files Lib) (r : Coin) : Bool := fl.testHonest r && (List.range (fl.x.two.toNat + 1)).all fun s => let T := (fl.at s).tb; T.blind && T.NPW = 113 && T.censusWide
def theM : Mods Lib where
  ok _ fl r := fl.fixedCan && (fl.on 0).tests r && (!fl.x.two || (fl.on 1).tests r) && fl.armed r
  entry fl l := SealLevels.entry (SealFront.sites (fl.groups l))
  ver := Files.ver
  pass := SealLevels.pass
  keep fl := fl.tb.keep
def theV : Validator := mkV theM
end ByteValidator
