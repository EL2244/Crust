import Acceptance.WalletRows.WalletRows
import Acceptance.WalletRows.Calls
import Acceptance.WalletRows.LoadTests
import Authority.ApprovalTables.Plain
/-! The payer from its parts; the validator with device and payer. -/
namespace ByteValidator
/-- Tables, statement, port, the blocks by stub, approval and seal; stub, coins and strings of the group. -/
structure PX where
  (T : Tables) (x : Stmt) (pc : Str) (bl : Str → Str → Str → List Str) (u : Str × Str × GS)
def wdOf (n : Nat) (s : Str) : Wd n := ⟨SealLevels.fit n s, by simp [SealLevels.fit, zero]⟩
def PX.st (z : PX × List Str) : Stmt := {z.1.x with stub := z.1.u.1, as := asOf z.1.pc z.1.x z.2}
def PX.wrap (z : PX × List Str) : Str → List Str := z.1.bl z.1.u.1 (PX.st z).as
def PX.calls (z : PX × List Str) : List St := .replicate 25 0 :: (callsR z.1.T (PX.st z).cut z.1.u.2.1 z.1.u.2.2 z.2).map (mid · 3)
def payQ (c : Cfg) (nf : Nets Lib) (w : Wallet) : Q (PX × Req 1) := let W := w.wal; let fl := nf.k0; let hm := fl.x.ap.hm
  (W.led c nf.net).bind fun z => let po := W.po c hm; let X := fill fl.tb.K c z.1 po (W.wit c) (W.seat c) (W.more c); (grpQ fl.tb z.1 (fl.tb.bits X) po).bind fun u =>
    .done (⟨fl.tb, z.1, lk hm W.k W.Y, z.2, u⟩, ⟨0, 0, wdOf 32 fl.aty, wdOf 32 W.k, wdOf 32 z.1.m, wdOf 96 []⟩)
/-- The tests that only the honest side needs. -/
def ready (c : Cfg) (nf : Nets Lib) (r : Coin) : Option (Nat × Nat) := let fl := nf.k0
  if fl.tb.full fl.x.ap.hm && fl.fixedCoins && fl.agree3 (xR r) (wR r) then rdy c nf else none
def theP : Payer := ⟨PX, (ready · ·.load), (payQ · ·.load), PX.calls, PX.wrap⟩
def theZ : Warden := plainZ theP
end ByteValidator
