import LedgerSpec.Primitives
/-! The byte swap is an involution. -/
namespace PrimeDesign
theorem swap_bit (x : W) {i : Nat} (hi : i < 256) : (swap x).getLsbD i = x.getLsbD (i ^^^ 248) := by
  rw [swap, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]; simp [hi]
theorem swap_swap (x : W) : swap (swap x) = x := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [swap_bit _ hi, swap_bit _ (Nat.xor_lt_two_pow (n := 8) hi (by decide)), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem swap_inj {x y : W} (h1 : swap x = swap y) : x = y := by rw [← swap_swap x, h1, swap_swap]
theorem swap_zero : swap 0 = 0 := BitVec.eq_of_getLsbD_eq fun i hi => by rw [swap_bit _ hi]; simp
theorem swap_pos {u : W} (hu : u ≠ 0) : swap 0 < swap u :=
  BitVec.lt_of_le_ne (by rw [swap_zero]; exact BitVec.le_def.mpr (Nat.zero_le _)) fun e => hu (swap_inj e).symm
theorem swap_ones : swap (BitVec.allOnes 256) = BitVec.allOnes 256 := BitVec.eq_of_getLsbD_eq fun i hi => by
  rw [swap_bit _ hi, BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes, decide_eq_true hi, decide_eq_true (Nat.xor_lt_two_pow (n := 8) hi (by decide))]
end PrimeDesign
