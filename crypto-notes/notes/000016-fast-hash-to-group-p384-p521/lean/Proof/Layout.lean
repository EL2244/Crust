import Proof.Curve
import Standards.Sec1

/-! # The lengths of an encoded field element -/
namespace HashToGroup.Proof.Curve
open Standards

/-- The bit length of p. -/
def bits (C : Curve) : ℕ := Sec1.clog2 C.p

/-- A number of bytes that holds a field element. -/
class Layout (C : Curve) where
  bytes : ℕ
  bits_le : C.bits ≤ 8 * bytes

variable (C : Curve)

/-- The length in bytes of an encoded field element. -/
abbrev bytes [L : C.Layout] : ℕ := L.bytes

theorem bits_le [L : C.Layout] : C.bits ≤ 8 * C.bytes := L.bits_le

theorem bits_eq : C.bits = (C.p - 1).log2 + 1 := if_neg (by have := C.three_lt_p; omega)

theorem p_upper : C.p < 2 ^ C.bits := by
  have h : C.p ≤ 2 ^ C.bits := Sec1.le_two_pow_clog2 C.p
  have := C.p_mod_four
  rw [bits_eq, pow_succ] at *
  omega

theorem p_lower : 2 ^ (C.bits - 1) < C.p := by
  have := C.three_lt_p
  have := Nat.log2_self_le (n := C.p - 1) (by omega)
  rw [bits_eq, Nat.add_sub_cancel]
  omega

end HashToGroup.Proof.Curve
