import TowerChecks.VerifierChecks
import TowerChecks.LeafCircuits
import TowerBytes.EveryAdviceEnd
import TowerBytes.ReleaseTest
/-! The one test of the circuit files, imageBase, implies the hypotheses of CoinFreeTower and VerifierChecks. TowerBytes.ReleaseTest supplies the side test tie. The advice μ places the history proof's verifier in the circuit of V. -/
namespace Kit
open LedgerRules.ChainCircuits CompiledCircuits CompiledCircuits.Cfg TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} {m : ByteArray} {d : AdTop} {μ : HiddenVerifierText.Map} {g : Prog × Lay} {a : ListProofImage.Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {row : ℕ → ℕ} {pin : TowerProofs.Rows.D} (o : c4.imageBase m d μ g a f aL row pin = true)
include o
theorem tests : okBase (opn m) a f aL row pin = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).2
/-- the test refuses a file without a top -/
theorem has_top : (opn m).ns < (opn m).nf := by
  have h : 12 < hw m 14 := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).1).1).1).1).2
  have k := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Im.okDisj_ok (Bool.and_eq_true_iff.1 (tests o)).2).1).1).2
  simp only [hdLanes, Bool.and_eq_true, decide_eq_true_eq] at k
  have e := k.1.1.1.1.1.2.2.2.2.2.2
  change min (hw m 12) 32 < min (hw m 12) 32 + min (hw m 13) 16
  change (if hw m 13 = 0 then hw m 11 + hw m 14 + hw m 26 + hw m 27 = 0 else _) at e
  split at e <;> omega
#print axioms tests
#print axioms has_top
end Kit
