import VrfRefine.LatticeVrf.Proof.PackLe
/-! # Integers modulo 2^256 -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open u256
theorem lt128 (x : U128) : x.val < 2 ^ 128 := x.hBounds
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size128' : UScalar.size .U128 = 2 ^ 128 := by simp [size128]
theorem num_lt (x : U256) : num x < 2 ^ 256 := by
  have := lt128 x.high; have := lt128 x.low; unfold num; omega
theorem num_zero : num U256.ZERO = 0 := by simp [num, U256.ZERO]
theorem num_one : num U256.ONE = 1 := by simp [num, U256.ONE]
@[step] theorem add_spec (a b : U256) : U256.Insts.CoreOpsArithAddU256U256.add a b ⦃ r => num r = (num a + num b) % 2 ^ 256 ⦄ := by
  have h := core.num.U128.overflowing_add_eq a.low b.low
  have := lt128 a.low; have := lt128 b.low
  simp only [U256.Insts.CoreOpsArithAddU256U256.add, lift, bind_tc_ok]
  generalize core.num.U128.overflowing_add a.low b.low = z at *
  obtain ⟨l, c⟩ := z
  have m : UScalar.max .U128 = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  simp only [uncurry_apply_pair, WP.spec_ok, num, core.num.U128.wrapping_add_val_eq, UScalar.cast_fromBool_val_eq, size128', m] at *
  split at h <;> obtain ⟨h, rfl⟩ := h <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
@[step] theorem sub_spec (a b : U256) :
    U256.Insts.CoreOpsArithSubU256U256.sub a b ⦃ r => (num r : ℤ) = (num a - num b) % 2 ^ 256 ⦄ := by
  have h := core.num.U128.overflowing_sub_eq a.low b.low
  have := lt128 a.low; have := lt128 b.low; have := lt128 a.high; have := lt128 b.high
  simp only [U256.Insts.CoreOpsArithSubU256U256.sub, lift, bind_tc_ok]
  generalize core.num.U128.overflowing_sub a.low b.low = z at *
  obtain ⟨l, c⟩ := z
  simp only [uncurry_apply_pair, WP.spec_ok, num, core.num.U128.wrapping_sub_val_eq, UScalar.cast_fromBool_val_eq, size128'] at *
  split at h <;> obtain ⟨h, rfl⟩ := h <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
@[step] theorem shl_spec (a : U256) (n : U32) (h : n.val < 256) :
    U256.Insts.CoreOpsBitShlU32U256.shl a n ⦃ r => num r = num a * 2 ^ n.val % 2 ^ 256 ⦄ := by
  unfold U256.Insts.CoreOpsBitShlU32U256.shl
  have hl := lt128 a.low
  split
  · rename_i e
    rw [WP.spec_ok, e]; exact mod_of (k := 0) (num_lt a) (by simp)
  split
  · step as ⟨i, hi, _⟩
    step as ⟨j, hj, _⟩
    step as ⟨k, hk⟩
    step as ⟨s, hs, _⟩
    step as ⟨t, ht, _⟩
    refine mod_of (k := a.high.val / 2 ^ k.val) (num_lt _) ?_
    have e : 2 ^ 128 = 2 ^ k.val * 2 ^ n.val := by rw [← pow_add]; congr 1; scalar_tac
    rw [Nat.shiftLeft_eq, size128, e, Nat.mul_mod_mul_right] at hi hj
    rw [Nat.shiftRight_eq_div_pow] at hs
    rw [UScalar.val_or, Nat.or_comm, hj, or_up _ (by rw [hs]; exact Nat.div_lt_of_lt_mul (e ▸ hl)), hs] at ht
    simp only [num, ht, hi]
    rw [show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, e]
    conv_lhs => rw [← Nat.div_add_mod a.high.val (2 ^ k.val), ← Nat.div_add_mod a.low.val (2 ^ k.val)]
    ring
  · step as ⟨k, hk⟩
    step as ⟨j, hj, _⟩
    have e : 2 ^ n.val = 2 ^ k.val * 2 ^ 128 := by rw [← pow_add]; congr 1; scalar_tac
    rw [Nat.shiftLeft_eq, size128] at hj
    simp only [num, hj]
    rw [show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, e, ← mul_assoc, Nat.mul_mod_mul_right, add_mul, mul_right_comm,
      Nat.mul_add_mod_self_right]
    exact Nat.add_zero _
@[step] theorem shr_spec (a : U256) (n : U32) (h : n.val < 256) :
    U256.Insts.CoreOpsBitShrU32U256.shr a n ⦃ r => num r = num a / 2 ^ n.val ⦄ := by
  unfold U256.Insts.CoreOpsBitShrU32U256.shr
  have hl := lt128 a.low
  split
  · rename_i e
    rw [WP.spec_ok, e]; simp
  split
  · step as ⟨i, hi, _⟩
    step as ⟨k, hk⟩
    step as ⟨j, hj, _⟩
    step as ⟨t, ht, _⟩
    step as ⟨s, hs, _⟩
    have e : 2 ^ 128 = 2 ^ n.val * 2 ^ k.val := by rw [← pow_add]; congr 1; scalar_tac
    rw [Nat.shiftLeft_eq, size128, e, Nat.mul_mod_mul_right] at hj
    rw [Nat.shiftRight_eq_div_pow] at hs hi
    rw [UScalar.val_or, hj, or_up _ (by rw [hi]; exact Nat.div_lt_of_lt_mul (e ▸ hl)), hi] at ht
    simp only [num, ht, hs]
    rw [e, show a.high.val * (2 ^ n.val * 2 ^ k.val) = 2 ^ n.val * (a.high.val * 2 ^ k.val) by ring, Nat.mul_add_div (by positivity)]
    conv_rhs => rw [← Nat.div_add_mod a.high.val (2 ^ n.val)]
    ring
  · step as ⟨k, hk⟩
    step as ⟨j, hj, _⟩
    have e : 2 ^ n.val = 2 ^ 128 * 2 ^ k.val := by rw [← pow_add]; congr 1; scalar_tac
    rw [Nat.shiftRight_eq_div_pow] at hj
    simp only [num, hj]
    rw [e, ← Nat.div_div_eq_div_mul, show (a.high.val * 2 ^ 128 + a.low.val) / 2 ^ 128 = a.high.val by omega]
    simp
@[step] theorem from_u128_spec (x : U128) : U256.Insts.CoreConvertFromU128.from x ⦃ r => num r = x.val ⦄ := by
  simp [U256.Insts.CoreConvertFromU128.from, num]
@[step] theorem from_u64_spec (x : U64) : U256.Insts.CoreConvertFromU64.from x ⦃ r => num r = x.val ⦄ := by
  simp [U256.Insts.CoreConvertFromU64.from, num, lift]
@[step] theorem from_i64_spec (x : I64) : U256.Insts.CoreConvertFromI64.from x ⦃ r => (num r : ℤ) = x.val % 2 ^ 256 ⦄ := by
  unfold U256.Insts.CoreConvertFromI64.from
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj, _⟩
  step as ⟨k, hk⟩
  have e : y.val = x.val := by simp [hy]
  have := x.hBounds
  simp only [num, hk, hi, IScalar.hcast_val_eq, hj, e, Scalar.shr_eq]
  simp at *
  omega
@[step] theorem product_spec (a b : U128) : U256.product a b ⦃ r => num r = a.val * b.val ⦄ := by
  unfold U256.product
  have ha := lt128 a; have hb := lt128 b
  simp only [lift, bind_tc_ok]
  generalize e0 : UScalar.cast .U128 (UScalar.cast .U64 a) = a0
  generalize e1 : UScalar.cast .U128 (UScalar.cast .U64 b) = b0
  replace e0 : a0.val = a.val % 2 ^ 64 := by rw [← e0, U64.cast_U128_val_eq, UScalar.cast_val_eq]; rfl
  replace e1 : b0.val = b.val % 2 ^ 64 := by rw [← e1, U64.cast_U128_val_eq, UScalar.cast_val_eq]; rfl
  step as ⟨a1, e2, _⟩
  step as ⟨b1, e3, _⟩
  replace e2 : a1.val = a.val / 2 ^ 64 := by rw [e2, Nat.shiftRight_eq_div_pow]
  replace e3 : b1.val = b.val / 2 ^ 64 := by rw [e3, Nat.shiftRight_eq_div_pow]
  have m {x y : ℕ} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have m1 := m (x := a0.val) (y := b1.val) (by omega) (by omega)
  have m2 := m (x := a1.val) (y := b0.val) (by omega) (by omega)
  have m3 := m (x := a0.val) (y := b0.val) (by omega) (by omega)
  have m4 := m (x := a1.val) (y := b1.val) (by omega) (by omega)
  have e : a.val * b.val = a1.val * b1.val * 2 ^ 128 + a0.val * b0.val + (a0.val * b1.val + a1.val * b0.val) * 2 ^ 64 := by
    rw [show a.val = a1.val * 2 ^ 64 + a0.val by omega, show b.val = b1.val * 2 ^ 64 + b0.val by omega]; ring
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rw [hr, hs, hw, hu, hv, hi, hj, e, num, hk, hl]
  omega
@[step] theorem mul_spec (a b : U256) : U256.Insts.CoreOpsArithMulU256U256.mul a b ⦃ r => num r = num a * num b % 2 ^ 256 ⦄ := by
  unfold U256.Insts.CoreOpsArithMulU256U256.mul
  step as ⟨u, hu⟩
  have := lt128 u.low
  simp only [lift, bind_tc_ok, WP.spec_ok, num, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq, size128'] at *
  rw [show (a.high.val * 2 ^ 128 + a.low.val) * (b.high.val * 2 ^ 128 + b.low.val) = a.low.val * b.low.val +
    (a.low.val * b.high.val + a.high.val * b.low.val) * 2 ^ 128 + a.high.val * b.high.val * 2 ^ 256 by ring, ← hu]
  generalize a.low.val * b.high.val = x; generalize a.high.val * b.low.val = y; generalize a.high.val * b.high.val = z
  rw [Nat.add_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  refine mod_of (k := z + (u.high.val + x + y) / 2 ^ 128) (by omega) ?_
  rw [show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num]
  generalize 2 ^ 128 = M
  have := Nat.div_add_mod (u.high.val + x + y) M
  zify at this ⊢
  linear_combination -M * this
@[step] theorem bits_spec (a : U256) (s n : U32) (hs : s.val < 256) (hn : n.val < 64) :
    a.bits s n ⦃ r => r.val = num a / 2 ^ s.val % 2 ^ n.val ⦄ := by
  unfold U256.bits
  step as ⟨u, hu⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj, _⟩
  have p : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hn
  replace hj : j.val = 2 ^ n.val := by
    rw [hj, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits, one_mul]; exact Nat.mod_eq_of_lt p
  have : 0 < 2 ^ n.val := by positivity
  step as ⟨k, hk⟩
  rw [Scalar.and_low (k := n.val) (by rw [hk, hj]), hi, UScalar.cast_val_eq, ← hu, num,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show n.val ≤ UScalarTy.U64.numBits from hn.le)), show 2 ^ 128 = 2 ^ (128 - n.val) * 2 ^ n.val by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, Nat.mul_add_mod_self_right]
@[step] theorem truncate_spec (a : U256) (n : U32) (h0 : 0 < n.val) (h : n.val ≤ 256) : a.truncate n ⦃ r => num r = num a % 2 ^ n.val ⦄ := by
  unfold U256.truncate
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  rw [hr, hu, show j.val = i.val by omega, show 2 ^ 256 = 2 ^ n.val * 2 ^ i.val by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]
@[step] theorem round_down_spec (a : U256) (n : U32) (h : n.val < 256) : a.round_down n ⦃ r => num r = num a - num a % 2 ^ n.val ⦄ := by
  unfold U256.round_down
  step as ⟨u, hu⟩
  step as ⟨r, hr⟩
  have := Nat.div_add_mod' (num a) (2 ^ n.val)
  have := num_lt a
  rw [hr, hu, Nat.mod_eq_of_lt (by omega)]
  omega
@[step] theorem from_le_spec (b : Array U8 32#usize) : U256.from_le_bytes b ⦃ r => num r = Vrf.Lattice.le (bytes b.val) ⦄ := by
  unfold U256.from_le_bytes
  have hb : b.val.length = 32 := b.property
  step as ⟨s, back, h1, h2⟩
  step as ⟨s1, h3, h4⟩
  step as ⟨s2, h5⟩
  step as ⟨t, back', h6, h7⟩
  step as ⟨s4, h8, h9⟩
  step as ⟨s5, h10⟩
  simp only [lift, bind_tc_ok, WP.spec_ok, num, u128_from_le, number_eq, h2, h7, h5, h10]
  rw [Array.from_slice_val _ _ (by simp [h8]), Array.from_slice_val _ _ (by simp [h3]), h3, h8]
  conv_rhs => rw [← List.take_append_drop 16 b.val, bytes_append, le_append]
  simp [List.slice, hb]; ring
@[step] theorem to_le_spec (a : U256) : a.to_le_bytes ⦃ r => bytes r.val = toLE 32 (num a) ⦄ := by
  unfold U256.to_le_bytes
  step as ⟨s, back, h1, h2, h3⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s2, h4⟩
  step as ⟨t, back', h5, h6, h7⟩
  step as ⟨s5, h8⟩
  have l1 : (core.num.U128.to_le_bytes a.low).val.length = 16 := Array.property _
  have l2 : (core.num.U128.to_le_bytes a.high).val.length = 16 := Array.property _
  have := lt128 a.low
  rw [h7, h3, h4, h8, toLE_add 16 16, toLE_congr 16 (y := a.low.val) (by unfold num; omega),
    show num a / 256 ^ 16 = a.high.val by unfold num; omega, ← u128_to_le, ← u128_to_le, ← bytes_append]
  simp [List.setSlice!, l1, l2, List.take_of_length_le l1.le, List.take_of_length_le l2.le]
theorem eq_spec (a b : U256) : U256.Insts.CoreCmpPartialEqU256.eq a b ⦃ r => r = true ↔ num a = num b ⦄ := by
  have := lt128 a.low; have := lt128 b.low
  unfold U256.Insts.CoreCmpPartialEqU256.eq num
  split <;> rename_i e <;> simp only [WP.spec_ok, decide_eq_true_eq, UScalar.eq_equiv, Bool.false_eq_true, false_iff] at * <;> omega
end VrfRefine.LatticeVrf
