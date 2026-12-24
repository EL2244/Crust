import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.Calls
import Acceptance.AcceptanceProofs.Made
import Authority.AuthorityProofs.ApprovalEquations
import Acceptance.AcceptanceProofs.BackInterface
/-! The tests of files, as functions. -/
namespace ByteValidator
variable (fl : Files Lib)
/-- All tests of files hold, those on coins as functions. -/
def Files.Full : Prop := (fl.fixed ∧ fl.fixedCoins) ∧
  (fl.x.pair.P.fixedOk fl.x.pair.fw fl.fa fl.tb ∧ fl.x.full.P.fixedOk fl.x.full.fw fl.fa fl.tb ∧ fl.x.pair.P.fixedA fl.x.pair.fw fl.fa fl.tb) ∧
  (fl.x.pair.P.Agree fl.x.pair.fw fl.tb ∧ fl.x.full.P.Agree fl.x.full.fw fl.tb ∧ fl.x.pair.P.AgreeA fl.x.pair.fw fl.fa fl.tb) ∧ ∀ x w, fl.agree3 x w
/-- Files that pass at a uniform coin are Full but for 5/2^125. -/
def FullA : Prop := ∀ fl : Files Lib, Pr (fun r => (fl.tests r ∧ fl.fixedCoins ∧ fl.agree3 (xR r) (wR r)) ∧ ¬ fl.Full) ≤ 5 / 2 ^ 125
def ProgCalls : Prop := ∀ (fl : Files Lib) i b a, fl.Full → i.pair → MadeBy fl i b a →
  ∃ In, SealFront.Item0 fl.W fl.x.pair i In 0 ∧ ∀ m < fl.x.pair.P.ncall, In m ∈ callsOf fl i b a
/-- One pair item, at either step. -/
def FrontDone : Prop := ∀ (f0 : Files Lib) i In, let fl := f0.on i.st.step; fl.Full → i.st.step < 2 → i.pair → SealFront.Item0 fl.W fl.x.pair i In 0 → let gs := f0.groups [i]
  SealFront.sites gs = fl.x.pair.P.ncall ∧ SealFront.sites gs ≤ 4096 ∧ FrontC (SealFront.sites gs) (SealFront.front (fun i => (f0.on i.st.step).wd (if i.st.step = 0 then f0.tb.pre else f0.tb1.pre) i) gs)
    fun s => if s < SealFront.sites gs then In s else padIn
end ByteValidator
