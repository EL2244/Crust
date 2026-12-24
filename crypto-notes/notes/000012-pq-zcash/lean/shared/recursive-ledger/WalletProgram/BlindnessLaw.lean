import WalletProgram.ServerBlindness
import WalletProgram.ProgramOnNet
/-! LawB holds of the wallet program, with no premise. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules
def lawB (cf X st) : ConsentProgram.LawB (linkK cf X st) where
  Ep := Eg; ε := id; start := (linkK cf X st).start; lane := (linkK cf X st).lane; boot := (linkK cf X st).boot
  hint _ _ := rfl; st _ _ _ := rfl; ln _ _ _ := rfl; bt _ _ := rfl; asks _ _ _ _ := nofun; serv _ := rfl; gen := rfl
  work e _ _ _ _ := by show (oraK ..).work _ = _; unfold oraK; cases e.lie <;> rfl
  full _ _ _ _ := by cases st <;> rfl
  thin s _ _ _ _ _ _ _ l := by cases st; cases s; show (readS ..).isSome = (readS ..).isSome; unfold readS; rw [l]; rfl
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawB
