import Mathlib
/-! # The number with given binary digits -/
namespace LargeCoefficients
variable {K : ℕ}

theorem ofBits_eq_sum (digit : Fin K → Bool) : Nat.ofBits digit = ∑ i, 2 ^ i.val * (digit i).toNat := by
  induction K with
  | zero => rfl
  | succ K ih => simp [Nat.ofBits_succ, ih, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', mul_assoc, add_comm]

theorem ofBits_mono : Monotone (Nat.ofBits (n := K)) := fun _ _ h => by
  simp only [ofBits_eq_sum]
  gcongr with i
  exact Bool.toNat_le_toNat (h i)

theorem ofBits_testBit_of_lt {n : ℕ} (h : n < 2 ^ K) : (Nat.ofBits fun i : Fin K => n.testBit i) = n := by
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt h]

end LargeCoefficients
