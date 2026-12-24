import Agree.Curve
import Theorems.Rfc8032.Common

/-! RFC 8032: what the proofs for the two curves share. -/
namespace Agree.Rfc8032
open Standards Standards.Rfc8032

/-- Doubling the point and adding from the least significant bit gives the multiple. -/
theorem double_add {α G : Type} [AddCommMonoid G] (R : α → G → Prop) {add : α → α → α} {e : α} {mul : ℕ → α → α}
    (eq : ∀ s p, mul s p =
      if s = 0 then e else if s % 2 = 0 then mul (s / 2) (add p p) else add (mul (s / 2) (add p p)) p)
    (zero : R e 0) (sum : ∀ {a b P Q}, R a P → R b Q → R (add a b) (P + Q)) (s : ℕ) {p P} (h : R p P) :
    R (mul s p) (s • P) := by
  induction s using Nat.strongRecOn generalizing p P with | _ s ih => ?_
  rw [eq]
  split_ifs with h0 h2
  · rwa [h0, zero_nsmul]
  · have := ih (s / 2) (by omega) (sum h h)
    rwa [← two_nsmul, ← mul_nsmul, show 2 * (s / 2) = s by omega] at this
  · have := sum (ih (s / 2) (by omega) (sum h h)) h
    rwa [← two_nsmul, ← mul_nsmul, ← succ_nsmul, show 2 * (s / 2) + 1 = s by omega] at this

theorem low_bytes_nat {n : ℕ} (X : Vector Byte n) :
    ((List.range n).map fun i => BitVec.ofNat 8 (natOfBytesLE X >>> (8 * i))) = X.toList := by
  rw [Curve.low_bytes, Vector.toList_inj]
  refine natOfBytesLE_inj ?_
  rw [natOfBytesLE_bytesLE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using natOfBytesLE_lt X)]

theorem cross {F : Type} [Field F] {x y z x' y' z' : F} (h : z ≠ 0) (h' : z' ≠ 0) :
    x * z' = x' * z ∧ y * z' = y' * z ↔ (x / z, y / z) = (x' / z', y' / z') := by
  rw [Prod.mk.injEq, div_eq_div_iff h h', div_eq_div_iff h h']

/-- The choice of the sign, from a `Bool` or from a number. -/
theorem choose_sign {p : ℕ} [NeZero p] (x y : GF p) (b : Bool) :
    (if (decide (x = 0) && b) = true then none else some (if (x.val % 2 == 1) == b then x else 0 - x)).map (·, y) =
      if x = 0 ∧ b.toNat = 1 then none else some (if b.toNat ≠ x.val % 2 then -x else x, y) := by
  have := Nat.mod_two_eq_zero_or_one x.val
  cases b <;> rcases this with h | h <;> by_cases x = 0 <;> simp [*] <;> rfl

theorem top_bit {n k : ℕ} (h : n < 2 ^ (k + 1)) : (n / 2 ^ k == 1) = n.testBit k := by
  have : n / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt this]; rfl

end Agree.Rfc8032
