import Common.Oracle
import Common.Dist
/-! # Strings of bits -/
noncomputable section
namespace Vrf.Math
open Common Classical

abbrev F2 := ZMod 2
/-- Strings of `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → F2

end Vrf.Math
