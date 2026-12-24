import Faest.Spec.AES
import Standards.Fips197.Kernel
/-! # The AES specification on a published vector -/
namespace Vrf.Transparency.Witness
open Standards.Fips197
/-- FIPS 197, appendix C.1. The first byte is the lowest. -/
theorem aes_vector : Faest.aes 128 0x0f0e0d0c0b0a09080706050403020100#128 0xffeeddccbbaa99887766554433221100#128 =
    0x5ac5b47080b7cdd830047b6ad8e0c469#128 := by unfold Faest.aes; evaluate_aes
end Vrf.Transparency.Witness
