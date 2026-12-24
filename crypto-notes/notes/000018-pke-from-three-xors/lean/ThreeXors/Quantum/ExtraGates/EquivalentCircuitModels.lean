import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.Quantum.ExtraGates.CircuitsWithExtraGates

/-! # Two lemmas for the copied proofs

The command that copies the classical proofs looks these lemmas up by name (see `CircuitsWithExtraGates`). -/

open scoped Classical

open ExtraGates
namespace WithGates

/-- With extra gates too, lists of gates and sets of wires give the same cost. -/
theorem ThreeXors.Split.circ_iff (G : Gates) {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ]
    {f : (ι → _root_.Pke.F2) → κ → _root_.Pke.F2} {S : Nat} :
    ExtraGates.HasCircuit G (ι := ι) (κ := κ) f S ↔ Pke.HasCirc G f S := Pke.hasCircuit_iff G
end WithGates

namespace Alt

/-- A bound on the size of an ordinary circuit may be increased. The counterpart with extra gates is in
`LargerCircuits`. -/
theorem hc_mono {ι κ : Type} {f : ThreeXors.Bits ι → ThreeXors.Bits κ} {S T : Nat} (h : ThreeXors.HasCircuit f S)
    (le : S ≤ T) : ThreeXors.HasCircuit f T :=
  let ⟨s, a, b⟩ := h; ⟨s, Nat.le_trans a le, b⟩
end Alt
