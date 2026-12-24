import Vrf.Symmetric.ManyQuantum.Witness.Controls
import Vrf.Symmetric.ManyQuantum.Proof.Tested
import Vrf.Symmetric.ManyIdeal.Main
import Vrf.Symmetric.ManyPredict.Main
import Vrf.Symmetric.Ideal.Main
import Vrf.Vole.QuantumHide.Main
/-! # Secrecy against quantum queries, for many owners (designs/d-symmetric/proofs.md, section 8) -/
namespace Vrf.Symmetric.ManyQuantum.Main
theorem values : Many.Values := Many.values
theorem outputs : Many.Outputs := Many.outputs
theorem tested : Many.Tested := Many.tested
theorem tellerLifts : Many.TellerLifts := Many.tellerLifts
theorem holderLifts : Many.HolderLifts := Many.holderLifts
theorem namedValues : Many.NamedValues := Many.namedValues
theorem namedOutputs : Many.NamedOutputs := Many.namedOutputs
theorem namedTested : Many.NamedTested := Many.namedTested
theorem hashed : Many.Hashed := Many.hashed
theorem ideal : AsconVrf.Many.Ideal :=
  ⟨ManyIdeal.Main.atAscon, ManyIdeal.Main.asconTelling, ManyIdeal.Main.asconTelling128, Ideal.Main.thin, ManyIdeal.Main.flawed⟩
theorem reduction : AsconVrf.Many.Reduction := AsconVrf.Many.reduction ideal
theorem runs : AsconVrf.Many.Runs := AsconVrf.Many.runs ideal Vole.leanRuns
theorem digests : AsconVrf.Many.Digests := AsconVrf.Many.digested ideal Vole.leanSalted
theorem named : AsconVrf.Many.Named := AsconVrf.Many.namedAny ideal Vole.leanSalted
theorem derived : AsconVrf.Many.Derived := AsconVrf.Many.derived ManyIdeal.Main.flawed Vole.anewStep Vole.derivedPaths
theorem derivedLifts : AsconVrf.Many.DerivedLifts := AsconVrf.Many.derivedLifts
theorem derivedIdeal : AsconVrf.Many.DerivedIdeal := AsconVrf.Many.derivedIdeal ManyPredict.Main.predicting128 Ideal.Main.thin
theorem derivedTested : AsconVrf.Many.DerivedTested := AsconVrf.Many.derivedTested
theorem meets : Witness.Meets := Witness.meets
theorem needed : Witness.Needed := Witness.needed
theorem pins : Witness.Pins := Witness.pins
end Vrf.Symmetric.ManyQuantum.Main
