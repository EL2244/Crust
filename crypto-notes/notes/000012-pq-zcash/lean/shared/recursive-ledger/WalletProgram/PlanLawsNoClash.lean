import WalletProgram.UnconditionalLinkLaws
import WalletProgram.PlanLaws
/-! Plan-side laws that need no clash: acts and mints. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.ConsentProgram List
variable {cf : Conf} {X : Xt} {st : Bool}
theorem is_core {k i y ln lg v x} (h : Is (linkK cf X st) k i y ln lg v x) : ∃ z, actK cf X k i y ln lg v = some z ∧ x.core = z.core ∧ x.most = z.most ∧ x.oldest = z.oldest := by
  induction h with
  | act h => exact ⟨_, h, rfl, rfl, rfl⟩
  | redo _ b r i => cases built_act b; rw [(redo_spec r).2]; exact i
  | same _ _ _ _ i => exact i
theorem law_eqv {k i y ln lg v x x' g a ch ins pl co p} (h : Is (linkK cf X st) k i y ln lg v x) (h' : Is (linkK cf X st) k i y ln lg v x')
    (b : ((linkK cf X st).fn g).build a k ch x ins pl co = some p) : (env cf st).eqv p x' = true := by
  obtain ⟨z, u, e, -⟩ := is_core h; obtain ⟨_, u', e', -⟩ := is_core h'; cases u.symm.trans u'; exact beq_iff_eq.2 (by rw [built_act b, e, e'])
/-- a mint goes to no delegate -/
theorem lend_mint {o P au vr m y a} (h : cf.tb.m.minted o P au vr m = some y) : lend cf (.note a y.j y.nt) = false := by
  cases (Option.filter_eq_some_iff.1 h).1; simp only [lend, PS.mint, PS.inner, PS.inn, PS.idx, Bool.not_eq_false', beq_iff_eq]; omega
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_eqv
#print axioms WalletNet.PlanLaws.lend_mint
