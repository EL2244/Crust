import Vrf.Symmetric.Rows.Statement.QuantumKeys
import Vrf.Symmetric.Rows.Statement.QuantumSum
/-! # The reduction to AES lifts, for the player in the bound of the AES-sum row -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom
open Common hiding right

/-- **The distinguisher of SumQuantum** keeps q and l, with one oracle call for a query. It adds 3 n + 2 classical calls, and its
permutation is not among the oracles. Each test of B costs it two runs of AES, in superposition. -/
def SumLifts : Prop := ∀ (In : Type) Γ c z co sa H dg n₀, let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K
  let D := R.told Γ C 15 c z co sa H dg n₀ (0 : Blk)
  ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q l h n, Played Sum.isLeft Sum.isLeft 1 q l h A → Sends Sum.isLeft A n →
  let S := sumSetting In; let B : S.keyed.tested.Player Prop := fun pk => apart Pt.law (D.reduce μ A pk)
  Played S.keyed.tested.mark (· matches .inr (.peek _)) 1 q l h B ∧ Played Sum.isLeft Sum.isLeft 1 q l (h + 3 * n + 2) (S.prober.run B)
end Vrf.Symmetric.Rows
