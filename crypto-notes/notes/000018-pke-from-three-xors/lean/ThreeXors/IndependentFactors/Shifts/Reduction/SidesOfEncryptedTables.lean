import ThreeXors.IndependentFactors.Shifts.NoiseFactors.TablesBlindToWindows
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables
import ThreeXors.IndependentFactors.Shifts.Reduction.NoiseProductsOfBatches

/-! # The tables of a leaf are blind to its window (Lemma 26.45) -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

/-- The setting for the noise factors meets its conditions. -/
theorem Whole.lanes_good (S : Whole) : S.lanes.Good := S.D.good S.numbered S.τ_good S.ν_good

/-- Both tables of a leaf are blind to its window. -/
theorem Maps.sides_mem {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) (y : S.Open) {l : Leaf S.toSetting}
    (h : S.IsLeaf l) (e : F2) : μ.sides ω y l e ∈ Bl (S.leafWin l) := by
  cases l with
  | tree i β => exact Bl.mono (S.ev_sym_mem ω.1 _) (S.win_twin h.1.chain.1 h.2.le e).ge
  | fin s g x =>
    simp only [Maps.sides]
    split_ifs with hφ
    exacts [add_mem (ω.2.2.2 ⟨_, hφ⟩).2 (Submodule.smul_mem _ _ (μ.final_mem _ _ _ _ _ ⟨_, hφ⟩)), zero_mem _]
  | lane c v lam a =>
    simp only [Maps.sides]
    split_ifs with hc
    exacts [μ.lane.item_mem S.lanes_good _ (⟨c, hc⟩, v) e lam a, zero_mem _]

end Pke.IndependentFactors.Shift
