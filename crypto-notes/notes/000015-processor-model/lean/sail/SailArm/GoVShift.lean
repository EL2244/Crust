import SailArm.GoVMul
/-! # shrn, rshrn, ushll, sshll -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem gv_ofNat (a : Nat) (k : Nat) : BitVec.ofInt k (a : Int) = BitVec.ofNat k a := BitVec.ofInt_natCast ..
theorem gv_shr (x : BitVec n) (hn : n ≤ 64) (hk : k ≤ 64) : (x.setWidth 64 >>> sh).setWidth k = BitVec.ofInt k ((x.toNat : Int) / 2 ^ sh) := by
  rw [show ((x.toNat : Int) / 2 ^ sh) = ((x.toNat / 2 ^ sh : Nat) : Int) by simp, gv_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn)), Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
theorem gv_shr64 (x : W) (hk : k ≤ 64) : (x >>> sh).setWidth k = BitVec.ofInt k ((x.toNat : Int) / 2 ^ sh) := by simpa using gv_shr (sh := sh) x (Nat.le_refl _) hk
theorem gv_round (a t : Nat) : (a + 2 ^ t) / 2 ^ (t + 1) = a / 2 ^ (t + 1) + a / 2 ^ t % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (Nat.two_pow_pos t)]; omega
theorem gv_rshr (x : BitVec n) (hn : n ≤ 64) (hk : k ≤ 64) :
    (x.setWidth 64 >>> (t + 1)).setWidth k + (x.setWidth 64 >>> t &&& 1#64).setWidth k = BitVec.ofInt k (((x.toNat : Int) + 2 ^ t) / 2 ^ (t + 1)) := by
  rw [show (((x.toNat : Int) + 2 ^ t) / 2 ^ (t + 1)) = (((x.toNat + 2 ^ t) / 2 ^ (t + 1) : Nat) : Int) by simp, gv_ofNat, gv_round, BitVec.ofNat_add]
  have e : (x.setWidth 64).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn))]
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_setWidth] <;>
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
theorem gv_rshr64 (x : W) (hk : k ≤ 64) : (x >>> (t + 1)).setWidth k + (x >>> t &&& 1#64).setWidth k = BitVec.ofInt k (((x.toNat : Int) + 2 ^ t) / 2 ^ (t + 1)) := by
  simpa using gv_rshr (t := t) x (Nat.le_refl _) hk
theorem gv_wide (x : BitVec n) (h : n < 64) : (x.setWidth 64).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by omega)
theorem gv_shl (x : BitVec n) (i : Int) (sh : Nat) (h : x = BitVec.ofInt n i) : BitVec.ofInt n (i * 2 ^ sh) = x <<< sh := by
  rw [BitVec.ofInt_mul, ← h, show ((2 : Int) ^ sh) = ((2 ^ sh : Nat) : Int) by simp, gv_ofNat, BitVec.shiftLeft_eq_mul_twoPow]; congr 1
  apply BitVec.eq_of_toNat_eq; simp
theorem gv_shlu (x : BitVec k) (sh : Nat) : BitVec.ofInt n ((x.toNat : Int) * 2 ^ sh) = x.setWidth n <<< sh := gv_shl _ _ _ (by rw [gv_ofNat, BitVec.ofNat_toNat])
theorem gv_shls (x : BitVec k) (sh : Nat) : BitVec.ofInt n (x.toInt * 2 ^ sh) = x.signExtend n <<< sh := gv_shl _ _ _ rfl
theorem gv_narrow_shl (x : W) (h : n ≤ 64) (sh : Nat) : (x <<< sh).setWidth n = x.setWidth n <<< sh := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega, show i - sh < n by omega]

theorem xShrn (d n : BitVec 5) (up rnd : Bool) (k t : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_shift_right_narrow_logical d.toNat 64 (64 / k : Nat) k n.toNat (if up then 1 else 0) rnd (t + 1 : Nat)) []
      (.vshift (if rnd then .rshrn else .shrn) up ⟨k, (if up then 128 else 64) / k⟩ d.toNat n.toNat (t + 1)) none := by
  open_body
  have e1 : (((t + 1 : Nat) : Int) - 1).toNat = t := by omega
  cases up <;> cases rnd <;> rcases hk' with rfl | rfl | rfl <;> simp [A64.sem, vshift, Arr.ok, Arr.bits, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63, e1, Int.one_mul]
    first | (lanes_each _ _ [Nat.add_zero, Nat.add_sub_cancel, gv_shr64, gv_wide]; done) | (lanes_each _ _ [Nat.add_zero, Nat.add_sub_cancel, gv_rshr64, gv_wide]; done)
theorem xShll (d n : BitVec 5) (up uns : Bool) (k sh : Nat) (hk' : k = 8 ∨ k = 16 ∨ k = 32) :
    Body (execute_aarch64_instrs_vector_shift_left_long d.toNat 64 (64 / k : Nat) k n.toNat (if up then 1 else 0) sh uns) []
      (.vshift (if uns then .ushll else .sshll) up ⟨2 * k, 64 / k⟩ d.toNat n.toNat sh) none := by
  open_body
  cases up <;> cases uns <;> rcases hk' with rfl | rfl | rfl <;> simp [A64.sem, vshift, vwrite, Arr.ok, Arr.bits, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    lanes_each _ _ [Nat.add_zero, gv_shlu, gv_shls, gv_narrow_shl, narrow_sext]

theorem gv_immh : ∀ immh : BitVec 4, (immh != 0#4 && !immh.getLsbD 3) = true →
    immh ≠ 0#4 ∧ ¬ immh.extractLsb' 3 1 = 1#1 ∧ (immhSize immh = 8 ∨ immhSize immh = 16 ∨ immhSize immh = 32) ∧ fdiv_int 64 (immhSize immh) = (64 / immhSize immh : Nat) := by decide
theorem gv_right : ∀ (immh : BitVec 4) (immb : BitVec 3), immh ≠ 0#4 → 2 * (immhSize immh : Int) - (immh +++ immb).toNat = (2 * immhSize immh - (immh +++ immb).toNat - 1 + 1 : Nat) := by decide
theorem gv_left : ∀ (immh : BitVec 4) (immb : BitVec 3), immh ≠ 0#4 → ((immh +++ immb).toNat : Int) - immhSize immh = ((immh +++ immb).toNat - immhSize immh : Nat) := by decide
theorem gv_part : ∀ Q : BitVec 1, Q.toNat = if (Q == 1#1) = true then 1 else 0 := by decide
theorem shrnV (Rd Rn : BitVec 5) (op : BitVec 1) (immb : BitVec 3) (immh : BitVec 4) (Q : BitVec 1) (ok : (immh != 0#4 && !immh.getLsbD 3) = true) :
    Body (decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical Rd Rn op immb immh Q) []
      (.vshift (if op == 1#1 then .rshrn else .shrn) (Q == 1#1) ⟨immhSize immh, (if Q == 1#1 then 128 else 64) / immhSize immh⟩ Rd.toNat Rn.toNat
        (2 * immhSize immh - (immh +++ immb).toNat - 1 + 1)) none := by
  obtain ⟨a, b, c, e⟩ := gv_immh immh ok
  refine .via (xShrn _ _ _ _ _ _ c) fun σ _ _ K q => ?_
  rw [← gv_part] at q
  sail_run [a, b, hsb4 immh a, e, gv_right immh immb a] until [execute_aarch64_instrs_vector_shift_right_narrow_logical]
  exact q
theorem shllV (Rd Rn : BitVec 5) (immb : BitVec 3) (immh : BitVec 4) (U Q : BitVec 1) (ok : (immh != 0#4 && !immh.getLsbD 3) = true) :
    Body (decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long Rd Rn immb immh U Q) []
      (.vshift (if U == 1#1 then .ushll else .sshll) (Q == 1#1) ⟨2 * immhSize immh, 64 / immhSize immh⟩ Rd.toNat Rn.toNat ((immh +++ immb).toNat - immhSize immh)) none := by
  obtain ⟨a, b, c, e⟩ := gv_immh immh ok
  refine .via (xShll _ _ _ _ _ _ c) fun σ _ _ K q => ?_
  rw [← gv_part] at q
  sail_run [a, b, hsb4 immh a, e, gv_left immh immb a] until [execute_aarch64_instrs_vector_shift_left_long]
  exact q

end SailArm
