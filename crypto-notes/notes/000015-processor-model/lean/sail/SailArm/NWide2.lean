import SailArm.GoVShift
/-! # addhn, addp, uhadd: execution -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem nw_high (x y : BitVec n) (h : n = 2 * k) (hk : k ≤ 32) :
    BitVec.ofInt k (((x.toNat : Int) + y.toNat) / 2 ^ k) = (x.setWidth 64 + y.setWidth 64).extractLsb' k k := by
  rw [show (((x.toNat : Int) + y.toNat) / 2 ^ k) = (((x.toNat + y.toNat) / 2 ^ k : Nat) : Int) by simp, gv_ofNat]
  apply BitVec.eq_of_toNat_eq
  have e (z : BitVec n) : (z.setWidth 64).toNat = z.toNat := BitVec.toNat_setWidth_of_le (by omega)
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_add, e, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : i < k <;> simp [c, show i < k → i + k < 64 by omega]
theorem nw_high64 (x y : W) : BitVec.ofInt 32 (((x.toNat : Int) + y.toNat) / 2 ^ 32) = (x + y).extractLsb' 32 32 := by simpa using nw_high (k := 32) x y rfl (by omega)
theorem xAddhn (d n m : BitVec 5) (k : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow d.toNat 64 (64 / k : Nat) k m.toNat n.toNat 0 false false) []
      (.addhn ⟨k, 64 / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  rcases hk' with rfl | rfl | rfl <;> simp [A64.sem, narrow, Arr.ok, Arr.bits, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have a {n k} (x y : BitVec n) (c : Int) (h : n = 2 * k) (hk : k ≤ 32) (e : c = 2 ^ k) : BitVec.ofInt k (((x.toNat : Int) + y.toNat) / c) = _ := e ▸ nw_high x y h hk
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [Nat.add_zero, a, BitVec.setWidth_eq]

theorem xAddp (d n m : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (h : k ≠ N) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair d.toNat N (N / k : Nat) k m.toNat n.toNat) [] (.v3 .addp ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  rcases hN with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> (try (exact absurd rfl h)) <;>
    simp [A64.sem, vthree, isFloat, Arr.ok, Arr.bits, permute, vwrite, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    lanes_each _ _ [BitVec.setWidth_eq]

theorem nw_half (x y : BitVec k) (hk : k ≤ 32) : (Op.eval .sar (x.setWidth 64 + y.setWidth 64) 1#64 0#64).setWidth k = BitVec.ofInt k (((x.toNat : Int) + y.toNat) / 2) := by
  have e (z : BitVec k) : (z.setWidth 64).toNat = z.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have b (z : BitVec k) : z.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right (by omega) hk)
  have := b x; have := b y
  have t : (x.setWidth 64 + y.setWidth 64).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, e, e]; omega
  have m : (x.setWidth 64 + y.setWidth 64).msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  rw [show (((x.toNat : Int) + y.toNat) / 2) = (((x.toNat + y.toNat) / 2 : Nat) : Int) by simp, gv_ofNat]
  show ((x.setWidth 64 + y.setWidth 64).sshiftRight 1).setWidth k = _
  rw [BitVec.sshiftRight_eq_of_msb_false m]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, t, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
theorem xUhadd (d n m : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating d.toNat N (N / k : Nat) k m.toNat n.toNat true) [] (.v3 .uhadd ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  rcases hN with rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
    simp [A64.sem, vthree, v3el, v3narrow, saturates, isFloat, Arr.ok, Arr.bits, vwrite, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31]
    lanes_each _ _ [nw_half]

end SailArm
