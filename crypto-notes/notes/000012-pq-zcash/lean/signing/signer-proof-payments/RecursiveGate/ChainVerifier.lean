import RecursiveGate.RowRegistryGate
import LedgerRules.ServiceFreeDevice
/-! The mechanical check that recU_chainO assumes: the table of branches and, for each branch, the 15 circuit files. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.BackendDecider CompiledCircuits.PaymentCircuits
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (z : TowerProofs.Rows.D → PaymentCircuits.Fs) (ct : TowerProofs.Rows.D → ℕ → CarryBlocks.Ct)
  (sv : TowerProofs.Rows.D → AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC)
def allU : Bool := (uRows b l ex m cap cbLn L z ct && (b :: l).all fun x => svOk x.2.1.c (z x.2.1.pin) (sv x.2.1.pin)) && (b :: l).all fun x => let p := x.2.1.pin; RecursiveGate.NodeGate.gateU x.2.1.c (z p) (ct p) (ad p) (rgU p)
end CompiledCircuits.Cfg
