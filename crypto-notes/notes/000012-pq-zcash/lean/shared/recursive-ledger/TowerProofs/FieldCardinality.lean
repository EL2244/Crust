import TowerProofs.SuccinctForms
import TowerProofs.ProgramField
namespace TowerProofs
noncomputable instance : Fintype Q := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
theorem card_Q : Fintype.card Q = 2 ^ 128 := (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
end TowerProofs
