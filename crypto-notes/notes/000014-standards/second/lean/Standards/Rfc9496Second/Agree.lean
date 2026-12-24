import Standards.Rfc9496
import Standards.Rfc9496Second

/-! The two texts of RFC 9496 define the same functions. Each theorem has the name of the second text's
definition, and has the first text on the left. The primes, curves and base points are compared with RFC 7748. -/
namespace Standards.Rfc9496Second.Agree
open Rfc7748 Rfc9496
set_option exponentiation.threshold 448

theorem slice : @Rfc9496.slice Byte = @Rfc9496Second.slice := rfl
theorem IS_NEGATIVE {p} : @Rfc9496.IS_NEGATIVE p = Rfc9496Second.IS_NEGATIVE := rfl
theorem CT_EQ {p} : @Rfc9496.CT_EQ p = Rfc9496Second.CT_EQ := rfl
theorem CT_SELECT {p} : @Rfc9496.CT_SELECT p = Rfc9496Second.CT_SELECT := rfl
theorem CT_ABS {p} [NeZero p] : @Rfc9496.CT_ABS p _ = Rfc9496Second.CT_ABS := rfl

namespace Ristretto255

theorem p : p25519 = Rfc9496Second.Ristretto255.p := rfl
theorem l : ristretto255.l = Rfc9496Second.Ristretto255.l := rfl
theorem Element : ristretto255.Element = Rfc9496Second.Ristretto255.Element := rfl
theorem D : ristretto255.D = Rfc9496Second.Ristretto255.D := rfl
theorem SQRT_M1 : ristretto255.SQRT_M1 = Rfc9496Second.Ristretto255.SQRT_M1 := rfl
theorem SQRT_AD_MINUS_ONE : ristretto255.SQRT_AD_MINUS_ONE = Rfc9496Second.Ristretto255.SQRT_AD_MINUS_ONE := rfl
theorem INVSQRT_A_MINUS_D : ristretto255.INVSQRT_A_MINUS_D = Rfc9496Second.Ristretto255.INVSQRT_A_MINUS_D := rfl
theorem ONE_MINUS_D_SQ : ristretto255.ONE_MINUS_D_SQ = Rfc9496Second.Ristretto255.ONE_MINUS_D_SQ := rfl
theorem D_MINUS_ONE_SQ : ristretto255.D_MINUS_ONE_SQ = Rfc9496Second.Ristretto255.D_MINUS_ONE_SQ := rfl
theorem curve : edwards25519 = Rfc9496Second.Ristretto255.curve := rfl
theorem identity : ristretto255.identity = Rfc9496Second.Ristretto255.identity := rfl
theorem add : ristretto255.add = Rfc9496Second.Ristretto255.add := rfl
theorem neg : ristretto255.neg = Rfc9496Second.Ristretto255.neg := rfl
theorem sub : ristretto255.sub = Rfc9496Second.Ristretto255.sub := rfl
theorem mul : ristretto255.mul = Rfc9496Second.Ristretto255.mul := rfl
theorem multiMul : ristretto255.multiMul = Rfc9496Second.Ristretto255.multiMul := by
  funext terms; rw [ristretto255.multiMul, add, mul]; rfl
theorem generator : ristretto255.generator = Rfc9496Second.Ristretto255.generator := rfl
theorem SQRT_RATIO_M1 : ristretto255.SQRT_RATIO_M1 = Rfc9496Second.Ristretto255.SQRT_RATIO_M1 := rfl
theorem decode : ristretto255.Decode = Rfc9496Second.Ristretto255.decode := by
  funext b
  unfold ristretto255.Decode Rfc9496Second.Ristretto255.decode
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, or_assoc]
  rfl
theorem encode : ristretto255.Encode = Rfc9496Second.Ristretto255.encode := rfl
theorem equals : ristretto255.Equals = Rfc9496Second.Ristretto255.equals := rfl
theorem MAP : ristretto255.MAP = Rfc9496Second.Ristretto255.MAP := rfl
theorem derive : ristretto255.Derive = Rfc9496Second.Ristretto255.derive := rfl
theorem decodeScalar : ristretto255.decodeScalar = Rfc9496Second.Ristretto255.decodeScalar := rfl
theorem encodeScalar : ristretto255.encodeScalar = Rfc9496Second.Ristretto255.encodeScalar := rfl
theorem deriveScalar : ristretto255.scalarOfUniform = Rfc9496Second.Ristretto255.deriveScalar := rfl

end Ristretto255

namespace Decaf448

theorem p : p448 = Rfc9496Second.Decaf448.p := rfl
theorem l : decaf448.l = Rfc9496Second.Decaf448.l := rfl
theorem Element : decaf448.Element = Rfc9496Second.Decaf448.Element := rfl
theorem D : decaf448.D = Rfc9496Second.Decaf448.D := rfl
theorem ONE_MINUS_D : decaf448.ONE_MINUS_D = Rfc9496Second.Decaf448.ONE_MINUS_D := rfl
theorem ONE_MINUS_TWO_D : decaf448.ONE_MINUS_TWO_D = Rfc9496Second.Decaf448.ONE_MINUS_TWO_D := rfl
theorem SQRT_MINUS_D : decaf448.SQRT_MINUS_D = Rfc9496Second.Decaf448.SQRT_MINUS_D := rfl
theorem INVSQRT_MINUS_D : decaf448.INVSQRT_MINUS_D = Rfc9496Second.Decaf448.INVSQRT_MINUS_D := rfl
theorem curve : edwards448 = Rfc9496Second.Decaf448.curve :=
  congrArg (Edwards.mk 1) (by decide +kernel : -39081 = decaf448.D)
theorem identity : decaf448.identity = Rfc9496Second.Decaf448.identity := rfl
theorem add : decaf448.add = Rfc9496Second.Decaf448.add := congrArg Edwards.addExtended curve
theorem neg : decaf448.neg = Rfc9496Second.Decaf448.neg := rfl
theorem sub : decaf448.sub = Rfc9496Second.Decaf448.sub := by funext P Q; rw [decaf448.sub, add]; rfl
theorem mul : decaf448.mul = Rfc9496Second.Decaf448.mul := by funext k P; rw [decaf448.mul, curve]; rfl
theorem multiMul : decaf448.multiMul = Rfc9496Second.Decaf448.multiMul := by
  funext terms; rw [decaf448.multiMul, add, mul]; rfl
theorem B : .ofAffine edwards448.P = Rfc9496Second.Decaf448.B := rfl
theorem generator : decaf448.generator = Rfc9496Second.Decaf448.generator := by
  rw [Rfc9496Second.Decaf448.generator, ← add, ← B]; decide +kernel
theorem SQRT_RATIO_M1 : decaf448.SQRT_RATIO_M1 = Rfc9496Second.Decaf448.SQRT_RATIO_M1 := rfl
theorem decode : decaf448.Decode = Rfc9496Second.Decaf448.decode := by
  funext b
  unfold decaf448.Decode Rfc9496Second.Decaf448.decode
  simp only [Bool.not_eq_true']
  rfl
theorem encode : decaf448.Encode = Rfc9496Second.Decaf448.encode := rfl
theorem equals : decaf448.Equals = Rfc9496Second.Decaf448.equals := rfl
theorem MAP : decaf448.MAP = Rfc9496Second.Decaf448.MAP := rfl
theorem derive : decaf448.Derive = Rfc9496Second.Decaf448.derive := by funext b; rw [decaf448.Derive, add]; rfl
theorem decodeScalar : decaf448.decodeScalar = Rfc9496Second.Decaf448.decodeScalar := rfl
theorem encodeScalar : decaf448.encodeScalar = Rfc9496Second.Decaf448.encodeScalar := rfl
theorem deriveScalar : decaf448.scalarOfUniform = Rfc9496Second.Decaf448.deriveScalar := rfl

end Decaf448
end Standards.Rfc9496Second.Agree
