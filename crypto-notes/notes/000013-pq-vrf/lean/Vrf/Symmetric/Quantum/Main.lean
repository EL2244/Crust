import Vrf.Symmetric.Quantum.Proof.Named
import Vrf.Symmetric.Quantum.Witness.Controls
import Vrf.Symmetric.Ideal.Main
import Vrf.Vole.QuantumHide.Main
/-! # Secrecy against quantum queries (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.Quantum.Main
theorem values : Values := Symmetric.values
theorem outputs : Outputs := Symmetric.outputs
theorem tested : Tested := Symmetric.tested
theorem tellerLifts : TellerLifts := Symmetric.tellerLifts
theorem holderLifts : HolderLifts := Symmetric.holderLifts
theorem hashed : Hashed := hashedForms
theorem reduction : AsconVrf.Reduction := AsconVrf.reduction
theorem runs : AsconVrf.Runs := AsconVrf.runs Vole.leanRuns
theorem digests : AsconVrf.Digests := AsconVrf.digested Vole.leanSalted
theorem idealGame : AsconVrf.IdealGame :=
  AsconVrf.idealGame Ideal.Main.atAscon Ideal.Main.asconTelling Ideal.Main.asconTelling128 Ideal.Main.thin
theorem namedValues : NamedValues := Symmetric.namedValues
theorem namedOutputs : NamedOutputs := Symmetric.namedOutputs
theorem named : AsconVrf.Named := AsconVrf.namedHolds Ideal.Main.atAscon Ideal.Main.asconTelling Ideal.Main.asconTelling128
  Vole.leanSalted Ideal.Main.thin
theorem meets : Witness.Meets := Witness.meets
theorem meetsRuns : Witness.MeetsRuns := Witness.meetsRuns
theorem needed : Witness.Needed := Witness.needed
end Vrf.Symmetric.Quantum.Main
