import Vrf.Transparency.Proof.IdealCipher
/-! # The assumptions on the AES form, for an ideal cipher -/
namespace Vrf.Transparency
theorem cipher_binding : Block.Binding := Block.binding
theorem cipher_prp : Block.Prp := Block.prp
theorem stray_figures : StrayFigures := strayFigures
end Vrf.Transparency
