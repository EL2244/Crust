import WalletProgram.TxidLaw
import WalletProgram.SetupClosedTerms
import WalletProgram.UnconditionalLinkLaws
/-! The whole of LawC on the dials that are built; its extra test holds of the closed instance. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames List
variable {cf : Conf} {X : Xt} {pk h} (b : Built cf X pk h) (nb : cf.d.nb (cf.d.sel false).P.branch = false) (st : Bool)
def Built.chainC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs := let sp (_ : Nat) := cf.d.sp != 0
  .join [callsC cf X st G Y, .join [heldC cf X st b.quadSetup.fam sp Y, planC cf X st b.quadSetup.fam sp Y]]
include nb
theorem Built.fitH : FitH cf X b.quadSetup.fam (fun _ => cf.d.sp != 0) := ⟨b.toFit, b.quadSetup.tie, b.lane, nb⟩
/-- act numbers below 2^32: act_lt and the bound of Meets -/
theorem lawC_built : OnceLinks.Gives (b.chainC st) fun _ U => (∀ i a, U.act i a → i < 2 ^ 32) → ConsentProgram.LawC (linkK cf X st) (readK cf X st) U :=
  have t := b.fitH nb; have x := (gives_read (st := st) b.toFit).and (txid_gives t ⟨b.toFit, b.quadSetup.tie, b.lane.1, by rw [b.o]; show numW 0 = _; decide +kernel,
    by unfold Dial.hi; cases e : cf.d.up with | none => rfl | some u => have := (b.two u e).1; simp; omega⟩)
  ⟨x.1, fun G ms a w s g n => have ⟨r, y⟩ := x.2 G ms a w s g; have z := (held_gives t).2 G ms a w ((s.of_join (.tail _ (.head _))).of_join (.head _)) g
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun u => law_aid (n _ _ u), rfl, law_gap, rfl, law_work, fun u _ => law_hd b.toFit u, fun _ => r.read, r.kid, z.thin, z.held, z.sent, y⟩⟩
omit nb
/-- the closed instance -/
theorem fitClosed (u sp as p) : let cf := confOf (dQuad u sp) as p; cf.d.nb (cf.d.sel false).P.branch = false := rfl
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.fitClosed
#print axioms WalletNet.PlanLaws.lawC_built
