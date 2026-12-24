import X86
/-! # Saturation of bytes, all cases -/
namespace SailX86
open X86.Functions

set_option maxRecDepth 20000
theorem ar_sat : ∀ x y : BitVec 8, (if ((x.setWidth 64 + y.setWidth 64).extractLsb' 8 1).setWidth 64 = 0 then x.setWidth 64 + y.setWidth 64 else 255).setWidth 8 = sat_add_u x y := by decide +kernel

end SailX86
