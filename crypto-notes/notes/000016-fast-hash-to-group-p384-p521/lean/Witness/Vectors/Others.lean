import Spec.InPower
import Witness.CodeSwift
import Witness.Vectors.Sums

namespace HashToGroup.Others
open Standards Sp800186 Baseline Vectors Rfc9380
open Rfc8017 (OS2IP)

variable {p : Nat} [NeZero p]

/-- A map on the two halves of a string, each reduced. -/
def wide (L : Nat) (f : GF p → GF p → Option (GF p × GF p)) : (Nat × Nat) × (Nat × Nat) → Bool
  | (X, out) => out.1 = 2 * L ∧ uncompressed L (f (.ofNat p (X.2 / 256 ^ (X.1 / 2))) (.ofNat p (X.2 % 256 ^ (X.1 / 2)))) = out.2

macro "rows " t:ident : tactic => `(tactic| (simp only [$t:ident, List.forall_mem_cons]; and_intros <;> decide +kernel))

theorem rfc9380_p384 : ∀ row ∈ rfc9380_384, wide 48 (sswuTwice E384 (sqrt_ts_ct P384.Z) P384.Z) row := by rows rfc9380_384
theorem rfc9380_p521 : ∀ row ∈ rfc9380_521, wide 66 (sswuTwice E521 (sqrt_ts_ct P521.Z) P521.Z) row := by rows rfc9380_521
theorem sswuAlmost_384 : ∀ row ∈ sswuAlmost384, wide 48 (sswuTwiceAlmost E384 (sqrt_ts_ct P384.Z) P384.Z) row := by
  rows sswuAlmost384
theorem sswuAlmost_521 : ∀ row ∈ sswuAlmost521, wide 66 (sswuTwiceAlmost E521 (sqrt_ts_ct P521.Z) P521.Z) row := by
  rows sswuAlmost521
theorem twoSymbols_384 : ∀ row ∈ twoSymbols384, evaluates 48 (fun c => twoSymbols E384 c.1 c.2) row := by rows twoSymbols384
theorem twoSymbols_521 : ∀ row ∈ twoSymbols521, evaluates 66 (fun c => twoSymbols E521 c.1 c.2) row := by rows twoSymbols521
theorem swiftec_521 : ∀ row ∈ swiftec521,
    evaluates 66 (fun c => swiftec (swift _ swift521) c.1 c.2 (row.1.2.testBit (8 * 132 - 1)) : GF P521.p × _ → _) row := by
  rows swiftec521
theorem sixthAlmost_384 : ∀ row ∈ sixthAlmost384, evaluates 48 (SixthRoot.ALMOST E384) row := by rows sixthAlmost384

theorem rows : [rfc9380_384, rfc9380_521, sswuAlmost384, sswuAlmost521, twoSymbols384, twoSymbols521, swiftec521,
    sixthAlmost384].map List.length = [17, 17, 13, 13, 15, 15, 15, 15] := by decide +kernel

end HashToGroup.Others
