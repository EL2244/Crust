import FeeChannel.NodeTale
import FeeChannel.DayDials
/-! A mint that funds the account on the byte node (BLAKE3, 2-of-3). -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
variable (o : Ops W4) (F : Fam o P0 H0)
def XM : FeePay W4 := { X o with mv := ps1 (kem o) }
def secM : (readsGap o).Sec := let n := ((XM o).mv.mint o P0 (au o) (vr o) (2 ^ 96 + 5, 0, .z, 0)).nt; (100, [2], [], [(kOf (val o) n.rcm n.pk, 100)])
def mtM := (readsGap o).mints ((readsGap o).dig (secM o)) 0 (secM o)
def msM : Ms W4 := (mtM o).map fun m => (0, 2 ^ 96 + 5, m)
end LedgerRules.Safe.Node
