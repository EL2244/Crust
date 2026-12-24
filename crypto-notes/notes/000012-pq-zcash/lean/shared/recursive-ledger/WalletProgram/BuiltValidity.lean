import WalletProgram.BundleValidity
import WalletProgram.BuiltChainLaw
import WalletProgram.BuiltPlanLaw
import LedgerRules.BuiltFamilyEnd
/-! LawV on the dials that are built. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open LedgerRules.ChainCircuits LedgerRules.Safe
theorem QuadSetup.law {S sp net chid pk Kp v} (x : QuadSetup S sp net chid pk Kp v) (n) (h : (br S n).par.C ≤ (v n).m) : Nonempty (ChainCircuits.Law S.o (x.fam.at' n) (upH S.Hs (x.fam.h n))) := by
  rw [x.tie.par] at h; obtain ⟨_, o, _, _, _, Hs⟩ := S; obtain ⟨e1, e2, k, r⟩ := x; dsimp only at e1 e2; subst e1 e2; exact ⟨lawQuad k n h⟩
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames List
variable {cf : Conf} {X : Xt} {pk h} (b : Built cf X pk h) (st : Bool)
def Built.validC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := let sp (_ : Nat) := cf.d.sp != 0
  .join [heldC cf X st b.quadSetup.fam sp Y, planC cf X st b.quadSetup.fam sp Y, sentC cf X st b.quadSetup.fam Y, tmpCs cf X st G Y, leaveC cf X st Y]
theorem lawV_built (nb : cf.d.nb (cf.d.sel false).P.branch = false) (row : ∀ n, cf.tb.at? (OnceLinks.br (setup cf X) n).par.branch = some (OnceLinks.br (setup cf X) n)) (eo : cf.d.eo = false)
    (m : ∀ c, (cf.d.sel c).P.C ≤ (h c).2.1) :
    OnceLinks.Gives (b.validC st) fun G U => (∀ c, U.ch c → c.length + 1 < 2 ^ cf.d.P.dH) → Tmp cf X st G U → ConsentProgram.LawV (linkK cf X st) (readK cf X st) U G fun _ => True := have t := b.fitH nb
  ⟨fun G Y => .join (by simp [heldC_wf t, planC_wf b.fitP, sentC_wf t, tmpCs_wf, leaveC_wf]), fun G ms _ _ s g r tm => lawV t b.fitP
    ⟨row, eo, fun n => by rw [← b.quadSetup.tie.par, b.par, b.vt]; rfl, fun n => b.quadSetup.law n (b.par n ▸ m _)⟩ (of_in G ms) (s.of_join (by simp)) (s.of_join (by simp)) (s.of_join (by simp)) (s.of_join (by simp)) g (s.of_join (by simp)) r tm⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawV_built
