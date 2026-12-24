import Planted.KernelFacts
/-! H on the pattern 0, 1, .., 250, 0, ..: lengths 17 and 289 are vectors of RFC 9861, the others are those of pycryptodome's TurboSHAKE256.
Every framed string has length 135 mod 136, the one case in which domain byte and final bit share a byte. -/
namespace ByteValidator.Witness
open Kernel
def ptn (n : Nat) : Str := (List.range n).map fun i => Fin.ofNat 256 (i % 251)
def out (n : Nat) : Nat := val (H (ptn n)).reverse
fast out
theorem v17 : out 17 = 0xb3bab0300e6a191fbe6137939835923578794ea54843f5011090fa2f3780a9e5cb22c59d78b40a0fbff9e672c0fbe0970bd2c845091c6044d687054da5d8e9c7 := by fast_decide
theorem v135 : out 135 = 0x5668caf6d93dccbdd324711e3696c5b16b0be1184e3a1c9e0cfe6d0229d7b2428ccc694d4407f1dafb514f50c26f6a6fe8d1a2c09449413f7eeb3579be011e71 := by fast_decide
theorem v136 : out 136 = 0xaf5803695cea12bf3775af89d2d178f8cc846140b4a029ecca85f3ece9f50f30753a6687d226f3db8bf0823cce510553c56832a87240a4b3bfab340a7a5df352 := by fast_decide
theorem v271 : out 271 = 0x26293d733f792b9dd65f9eed9f96ba93fa4e7c3aecb54ae9071b43295ef139b3bf488a0d709e76dffaf6ed004b6d3b75b05569b2aa1c4fb93d6a8228724fab19 := by fast_decide
theorem v289 : out 289 = 0x66b810db8e90780424c0847372fdc95710882fde31c6df75beb9d4cd9305cfcae35e7b83e8b7e6eb4b78605880116316fe2c078a09b94ad7b8213c0a738b65c0 := by fast_decide
theorem frame_len (t i d) : (frame t i d).length % 136 = 135 := by
  have : (le 7 (i + 2 ^ 51 * t)).length = 7 := rfl
  simp only [frame, zero, List.length_append, List.length_replicate, this]; omega
end ByteValidator.Witness
#print axioms ByteValidator.Witness.v135
#print axioms ByteValidator.Witness.v289
