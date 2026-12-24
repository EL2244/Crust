import Join.WideCensus
import Join.ByteDevice
/-! The four-slot node: polynomials as sums of their components (Splits), and the rows that its slots use (Used, used). -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ClaimLayer.LayerProofs LoggedLedger.Frame TapeTheorems.NodeRounds.Sys
section
variable {B E : Type} [Field B] [Field E] [Algebra B E] {w n : ℕ} [NeZero w] (κ : Basis (Fin w) B E) {bas : ℕ → E[X]} {P : E[X]}
variable [Algebra F2 B] {J : Type} [Fintype J] {μ k : ℕ} (β : Basis J F2 B) (y : ClaimLayer.Layout F2 B (J × Fin μ) μ k)
/-- Every polynomial is the sum of its components. -/
def Splits : Prop := ∀ f : B[X], f = ∑ j : J × Fin μ, C (β j.1) * X ^ (j.2 : ℕ) * y.lift (y.cmp f j)
end
namespace Rig
variable {B K' ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] (T : Rig B K' C.K ι)
def Used (i : Fin 17 × Fin 68) : Prop := 68 * i.1.1 + i.2.1 < 68 * 17 - 4 ∧ ¬ 1136 ≤ back 17 (68 * i.1.1 + i.2.1)
theorem used (z : Fin 4 × ((Cell 35 × Fin 4) ⊕ Fin 128)) : Used (row (z.1, pc (z.2.map id some))).1.1 := by
  have k : (pc (z.2.map id some)).2.1 < 142 := by
    rcases z.2 with x | x; exacts [show 4 * _ + _ < _ by omega, show 4 * 35 + _ / 64 < _ by omega]
  simp only [Used, row, Fin.val_ofNat]
  generalize pc (z.2.map id some) = a at *
  have l : 4 * ((142 * z.1.1 + a.2.1) / 2) + a.1.1 / 16 < 1136 := by omega
  generalize 4 * ((142 * z.1.1 + a.2.1) / 2) + a.1.1 / 16 = y at *
  obtain ⟨a1, a2⟩ := back_spot (n := 17) (y := y) (by omega)
  rw [show 68 * (spot 17 y / 68 % 17) + spot 17 y % 68 = spot 17 y by omega, a2]
  unfold spot; split_ifs <;> omega
end Rig
end LoggedLedger.WideNodeRig
