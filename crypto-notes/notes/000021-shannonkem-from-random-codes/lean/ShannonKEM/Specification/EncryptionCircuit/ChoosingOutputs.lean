import ShannonKEM.Background.Circuits.CircuitsOnWires
import ShannonKEM.GeneralForm.Bounds
/-! This file proves `remap`: the outputs of a program with at least one output can be rearranged,
so that each new output is one of the old outputs or the constant 0. This costs one more gate, and a
circuit remains a circuit. -/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum Scheme
variable {X K C J ι A B O O' : Type} {lm h d d' n e p : ℕ} {H : X → Hash lm} {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {P : Encryption lm} {dig : P.Digest}
/-- At the cost of one more gate, the program `N` becomes a program `M` whose outputs are chosen by
`π` among the outputs of `N` and the constant 0. -/
theorem remap (o : O) (π : O' → Option O) (N : Program A B O ι) : ∃ M : Program A B O' ι, (IsCircuit N → IsCircuit M) ∧ M.cost h = N.cost h + 1 ∧ ∀ H x m, M.run H x m = fun i => (π i).elim 0 (N.run H x m) := by
  induction N with
  | out σ => exact ⟨.gate (fun _ _ => 0) (σ o) (σ o) (.out fun i => (π i).map σ), id, rfl, fun _ _ _ => funext fun i => by show Option.elim (Option.map σ (π i)) _ _ = _; cases π i <;> rfl⟩
  | gate op a b _ ih => exact ih.elim fun M q => ⟨.gate op a b M, q.1, congrArg (· + 1) q.2.1, fun _ _ _ => q.2.2 ..⟩
  | load r a w _ ih => exact ih.elim fun M q => ⟨.load r a w M, False.elim, (congrArg (· + _) q.2.1).trans (Nat.add_right_comm ..), fun _ _ _ => q.2.2 ..⟩
  | store r a w _ ih => exact ih.elim fun M q => ⟨.store r a w M, False.elim, (congrArg (· + _) q.2.1).trans (Nat.add_right_comm ..), fun _ _ _ => q.2.2 ..⟩
  | hash σ _ ih => exact ih.elim fun M q => ⟨.hash σ M, q.1, (congrArg (· + _) q.2.1).trans (Nat.add_right_comm ..), fun _ _ _ => q.2.2 ..⟩
end ShannonKEM.Transform
