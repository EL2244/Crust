import Spec.Distance
import Spec.Points
import Spec.Baselines
import Theorems.Rfc9380.Parameters
/-! # The maps on the expanded bytes are the encodings of the suites -/
namespace HashToGroup.Program
open Standards HashToGroup Baseline Rfc9380
open Rfc8017 (OS2IP)

section
variable {p : ℕ} [NeZero p] {Point : Type} (S : Suite (GF p) Point) (one : ∀ P, S.E.mul S.h_eff P = P) {DST msg : Bytes}
include one

theorem encode_ro (h : S.encoding = .hash_to_curve) {bytes} (e : S.expand_message msg DST (2 * 1 * S.L) = some bytes) :
    S.encode DST msg = some (S.E.add (S.f (.ofNat p (OS2IP (bytes.toList.take S.L))))
      (S.f (.ofNat p (OS2IP (bytes.toList.drop S.L))))) := by
  have : (bytes.toList.drop S.L).take S.L = bytes.toList.drop S.L := List.take_of_length_le (by simp; omega)
  simp [Suite.encode, h, hash_to_curve, hash_to_field, e, clear_cofactor, one, ofVector, substr, first, this]

theorem encode_nu (h : S.encoding = .encode_to_curve) {bytes} (e : S.expand_message msg DST (1 * 1 * S.L) = some bytes) :
    S.encode DST msg = some (S.f (.ofNat p (OS2IP bytes.toList))) := by
  have : bytes.toList.take S.L = bytes.toList := List.take_of_length_le (by simp)
  simp [Suite.encode, h, encode_to_curve, hash_to_field, e, clear_cofactor, one, ofVector, substr, first, this]

end

theorem mul_one {p : ℕ} [NeZero p] (E : Weierstrass (GF p)) (P) : E.mul 1 P = P := by
  simp [Weierstrass.mul, iterate, Weierstrass.add]

/-- The root that the suites take. -/
abbrev sqrt384 (x : P384.F) := sqrt_ts_ct P384.Z x
abbrev sqrt521 (x : P521.F) := sqrt_ts_ct P521.Z x

theorem isSqrt384 : IsSqrt sqrt384 := isSqrt_ts_ct _
theorem isSqrt521 : IsSqrt sqrt521 := isSqrt_ts_ct _

variable {DST msg : Bytes}

theorem suite384_ro {bytes} (e : P384_XMD_SHA384_SSWU_RO.expand_message msg DST (2 * 72) = some bytes) :
    P384_XMD_SHA384_SSWU_RO.encode DST msg = some (sswuTwice E384 sqrt384 P384.Z
      (.ofNat _ (OS2IP (bytes.toList.take 72))) (.ofNat _ (OS2IP (bytes.toList.drop 72)))) := by
  rw [E384, ← curves_eq.2.1]; exact encode_ro _ (mul_one _) rfl e

theorem suite384_nu {bytes} (e : P384_XMD_SHA384_SSWU_NU.expand_message msg DST 72 = some bytes) :
    P384_XMD_SHA384_SSWU_NU.encode DST msg = some (sswu E384 sqrt384 P384.Z (.ofNat _ (OS2IP bytes.toList))) := by
  rw [E384, ← curves_eq.2.1]; exact encode_nu _ (mul_one _) rfl e

theorem suite521_ro {bytes} (e : P521_XMD_SHA512_SSWU_RO.expand_message msg DST (2 * 98) = some bytes) :
    P521_XMD_SHA512_SSWU_RO.encode DST msg = some (sswuTwice E521 sqrt521 P521.Z
      (.ofNat _ (OS2IP (bytes.toList.take 98))) (.ofNat _ (OS2IP (bytes.toList.drop 98)))) := by
  rw [E521, ← curves_eq.2.2.1]; exact encode_ro _ (mul_one _) rfl e

theorem suite521_nu {bytes} (e : P521_XMD_SHA512_SSWU_NU.expand_message msg DST 98 = some bytes) :
    P521_XMD_SHA512_SSWU_NU.encode DST msg = some (sswu E521 sqrt521 P521.Z (.ofNat _ (OS2IP bytes.toList))) := by
  rw [E521, ← curves_eq.2.2.1]; exact encode_nu _ (mul_one _) rfl e

end HashToGroup.Program
