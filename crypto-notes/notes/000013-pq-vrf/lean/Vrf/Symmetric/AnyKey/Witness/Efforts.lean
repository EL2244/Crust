import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Ideal.Witness.Sums
/-! # An effort counts what it names -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Common Vrf.Core Function Ideal.Witness
/-- Deutsch's algorithm on two bits fits one query in one layer, and fits neither one classical call nor queries with no layer.
One call fits a classical effort if and only if the effort allows it. -/
def Efforts : Prop := let p := sums (R := fun _ : Fin 2 => Math.F2) id fun _ => id
  (Effort.quantum 1 1 0).Fits Qrom.all p ∧ ¬ (Effort.classical 1).Fits Qrom.all p ∧ (∀ q, ¬ (Effort.quantum q 0 1).Fits Qrom.all p) ∧
  ∀ (Q : Type) (R : Q → Type) a (c : Q) h, (Effort.classical h).Fits a (call (R := R) c) ↔ (a c → 1 ≤ h)
theorem efforts : Efforts := by
  have no := (sums_holds _ (fun _ : Fin 2 => Math.F2) Qrom.all Qrom.all id fun _ => id).2 (fun _ => ⟨0⟩) (by simp) fun _ => ⟨rfl, surjective_id⟩
  refine ⟨(sums_holds ..).1 fun _ => rfl, fun h => no _ _ _ (.inr rfl) (.classical h), fun q => no _ _ _ (.inr rfl), fun Q R a c h => ?_⟩
  show ((a c).toNat ≤ h ∧ ∀ _, True) ↔ _
  cases a c <;> simp
end Vrf.Symmetric.AnyKey.Witness
