import Join.WideFourUsedRows
import Join.WideOneSlotNode
/-! The wide one-slot node: every position that pc and row1 place lands in a used row (Used1, used1). -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
namespace Rig
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] (T : Rig B K' C.K ι)
def Used1 (i : Fin 9 × Fin 68) : Prop := 68 * i.1.1 + i.2.1 < 68 * 9 - 4 ∧ ¬ 568 ≤ back 9 (68 * i.1.1 + i.2.1)
theorem used1 (z : (Cell 35 × Fin 4) ⊕ Fin 128) : Used1 (row1 (pc (z.map id some))).1.1 := by
  have k : (pc (z.map id some)).2.1 < 142 := by
    rcases z with x | x; exacts [show 4 * _ + _ < _ by omega, show 4 * 35 + _ / 64 < _ by omega]
  simp only [Used1, row1, Fin.val_ofNat]
  generalize pc (z.map id some) = a at *
  have l : 4 * a.2.1 + a.1.1 / 16 < 568 := by omega
  generalize 4 * a.2.1 + a.1.1 / 16 = y at *
  obtain ⟨a1, a2⟩ := back_spot (n := 9) (y := y) (by omega)
  rw [show 68 * (spot 9 y / 68 % 9) + spot 9 y % 68 = spot 9 y by omega, a2]
  unfold spot; split_ifs <;> omega
end Rig
end LoggedLedger.WideNodeRig
