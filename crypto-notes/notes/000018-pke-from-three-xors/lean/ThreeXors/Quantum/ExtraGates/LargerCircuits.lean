import ThreeXors.Quantum.ExtraGates.EquivalentCircuitModels

/-! # Larger circuits

The command that copies the classical proofs uses this lemma in place of `Alt.hc_mono`. Only other papers need it. -/

open scoped Classical

/-- A bound on the cost of a circuit with extra gates may be increased. -/
theorem WithGates.Alt.hc_mono (G : ExtraGates.Gates) {ι κ : Type} {f : ThreeXors.Bits ι → ThreeXors.Bits κ} {S T : Nat}
    (h : ExtraGates.HasCircuit G f S) (le : S ≤ T) : ExtraGates.HasCircuit G f T := hoc_mono h le
