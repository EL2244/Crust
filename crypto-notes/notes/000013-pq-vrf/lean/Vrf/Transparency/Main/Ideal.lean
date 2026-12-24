import Vrf.Transparency.Proof.Generation
import Vrf.Transparency.Proof.Sums
/-! # The assumptions for an ideal permutation -/
namespace Vrf.Transparency
theorem ascon_sized : Ideal.AsconSized := Ideal.asconSized
theorem ideal_binding : Ideal.Binding := Ideal.binding
theorem ideal_few : Ideal.Few := Ideal.few
theorem ideal_sums : Ideal.Sums := Ideal.sums
theorem inverse_sums : Ideal.InverseSums := Ideal.inverseSums
end Vrf.Transparency
