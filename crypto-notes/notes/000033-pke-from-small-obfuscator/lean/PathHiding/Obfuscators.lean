import PathHiding.Obfuscators.LogInputs
import PathHiding.Obfuscators.Powers
import PathHiding.Obfuscators.TruthTable
import PathHiding.Statements

/-!
# How the notions of a small obfuscator are related

Say that an obfuscator has the exponent `γ` if its work is `2 ^ (γ l)` times a polynomial. The truth table has the exponent
1, an obfuscator that runs in polynomial time has the exponent 0, and every exponent below 1 gives a compressing
obfuscator.
-/

namespace PathHiding
open Cryptography

theorem descriptions_are_circuits : DescriptionsAreCircuits :=
  fun _ _ hl => ⟨fun _ => Description.exists_of_hasCirc hl, Description.hasCirc_run⟩

theorem sxio_is_compressing : SXiOIsCompressing := SXiOExists.compressingObfuscatorExists

theorem any_power_above_one_is_free : AnyPowerAboveOneIsFree := fun _ => (truthTable_obfuscator Polynomially).withPower

end PathHiding
