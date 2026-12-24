import SailArm.SveBase
/-! # SVE2: sqrdmulh, sqrdmlah -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

def sat64 (i : Int) : W := BitVec.ofInt 64 (if 2 ^ 63 - 1 < i then 2 ^ 63 - 1 else if i < -2 ^ 63 then -2 ^ 63 else i)
@[sail_spec] theorem signedSat_spec : SignedSat i 64 σ = .ok (sat64 i) σ := WP.eq (by
  unfold sat64; sail_run [subr63]; refine ⟨?_, rfl⟩; simp; split <;> (try split) <;> simp_all [subr63] <;> omega)
def rdmlahZ (d a b : W) : W := sat64 ((d.toInt * 2 ^ 64 + 2 * a.toInt * b.toInt + 2 ^ 63) / 2 ^ 64)

theorem or63 (h g : W) : h <<< (1 : Nat) ||| g >>> (63 : Nat) = h <<< (1 : Nat) + g >>> (63 : Nat) :=
  (BitVec.add_eq_or_of_and_eq_zero _ _ (by ext i hi; cases i <;> simp [← BitVec.getLsbD_eq_getElem]; intro _ _; exact BitVec.getLsbD_of_ge _ _ (by omega))).symm
theorem rdmlahZ_eq (z x y : W) : rdmlahZ z x y = sat64 (z.toInt + (x.toInt * y.toInt + 2 ^ 62) / 2 ^ 63) := by
  rw [rdmlahZ, Int.mul_assoc]; congr 1; generalize x.toInt * y.toInt = p; omega
theorem shl_one (x : W) : x <<< (1 : Nat) = x + x := by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
theorem shr_63 (l : W) : (l + 0x4000000000000000) >>> (63 : Nat) = BitVec.ofInt 64 (((l.toNat + 2 ^ 62) % 2 ^ 64 / 2 ^ 63 : Nat) : Int) := by
  have : (l.toNat + 2 ^ 62) % 2 ^ 64 / 2 ^ 63 < 2 ^ 64 := by omega
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat (_ / _), Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]; rfl
theorem ofBool_int (c : Bool) : W.ofBool c = BitVec.ofInt 64 (if c then 1 else 0) := by cases c <;> decide
theorem rdmulh_int (l : Nat) (p c : Int) (lo : (l : Int) = p % 2 ^ 64) (hc : c = if 2 ^ 64 ≤ l + 2 ^ 62 then 1 else 0) :
    p / 2 ^ 64 + c + (p / 2 ^ 64 + c) + (((l + 2 ^ 62) % 2 ^ 64 / 2 ^ 63 : Nat) : Int) = (p + 2 ^ 62) / 2 ^ 63 := by split at hc <;> omega
theorem rdmulh_nat (l : W) (p : Int) (lo : (l.toNat : Int) = p % 2 ^ 64) (c : Bool) (hc : c = true ↔ 2 ^ 64 ≤ l.toNat + 2 ^ 62) :
    (BitVec.ofInt 64 (p / 2 ^ 64) + W.ofBool c) <<< (1 : Nat) + (l + 0x4000000000000000) >>> (63 : Nat) = BitVec.ofInt 64 ((p + 2 ^ 62) / 2 ^ 63) := by
  rw [shl_one, shr_63, ofBool_int, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add, rdmulh_int l.toNat p _ lo (by simp only [hc])]
theorem eval_rdmulh : ((rdmulh a b).eval sym nx reg ld) = BitVec.ofInt 64 (((a.eval sym nx reg ld).toInt * (b.eval sym nx reg ld).toInt + 2 ^ 62) / 2 ^ 63) := by
  unfold rdmulh; ours_simp
  generalize a.eval sym nx reg ld = x; generalize b.eval sym nx reg ld = y
  have lo : ((x * y).toNat : Int) = (x.toInt * y.toInt) % 2 ^ 64 := by
    rw [show x * y = BitVec.ofInt 64 (x.toInt * y.toInt) by rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt], BitVec.toNat_ofInt]; omega
  rw [or63]
  simp only [Op.eval]
  exact rdmulh_nat _ _ lo _ (by simp)
theorem mul_range (x y : W) : -(2 ^ 126 - 2 ^ 63) ≤ x.toInt * y.toInt ∧ (x.toInt * y.toInt ≤ 2 ^ 126 - 2 ^ 63 ∨ (x.toInt = -2 ^ 63 ∧ y.toInt = -2 ^ 63)) := by
  have a := x.le_toInt; have b := x.toInt_lt; have c := y.le_toInt; have d := y.toInt_lt
  simp at a b c d
  generalize x.toInt = p at *; generalize y.toInt = q at *
  have n {u v : Int} (h : 0 ≤ u) (k : 0 ≤ v) : 0 ≤ u * v := Int.mul_nonneg h k
  have e1 := n (u := p + 2 ^ 63) (v := q + 2 ^ 63) (by omega) (by omega)
  have e2 := n (u := 2 ^ 63 - 1 - p) (v := 2 ^ 63 - 1 - q) (by omega) (by omega)
  have e3 := n (u := p + 2 ^ 63) (v := 2 ^ 63 - 1 - q) (by omega) (by omega)
  have e4 := n (u := 2 ^ 63 - 1 - p) (v := q + 2 ^ 63) (by omega) (by omega)
  have e5 (h : -2 ^ 63 < p) := n (u := p + 2 ^ 63 - 1) (v := 2 ^ 63 - 1 - q) (by omega) (by omega)
  have e6 (h : -2 ^ 63 < q) := n (u := 2 ^ 63 - 1 - p) (v := q + 2 ^ 63 - 1) (by omega) (by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at e1 e2 e3 e4 e5 e6
  omega
theorem eval_rdmlah : (rdmlah d a b).eval sym nx reg ld = rdmlahZ (d.eval sym nx reg ld) (a.eval sym nx reg ld) (b.eval sym nx reg ld) := by
  unfold rdmlah bothLeast; ours_simp [eval_rdmulh]
  generalize a.eval sym nx reg ld = x; generalize b.eval sym nx reg ld = y; generalize d.eval sym nx reg ld = z
  have r := mul_range x y
  have least : Op.eval .eqz (x ^^^ 0x8000000000000000 ||| y ^^^ 0x8000000000000000) 0 0 = W.ofBool (x.toInt = -2 ^ 63 ∧ y.toInt = -2 ^ 63) := by
    refine ofBool_congr ?_
    simp only [decide_eq_true_eq]
    show (_ = 0#64) ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, ← BitVec.toInt_inj, ← BitVec.toInt_inj]; rfl
  have sv (w : W) : w.sval 64 = w.toInt := by simpa using sval_wide w (Nat.le_refl _)
  rw [least, rdmlahZ_eq, sat64]
  simp only [Op.eval, sv]
  have hp : x.toInt = -2 ^ 63 ∧ y.toInt = -2 ^ 63 → x.toInt * y.toInt = 2 ^ 126 := by rintro ⟨a, b⟩; rw [a, b]; rfl
  generalize x.toInt * y.toInt = p at *
  have z1 := z.le_toInt; have z2 := z.toInt_lt
  simp at z1 z2
  have xo (a b : Bool) : (W.ofBool a ^^^ W.ofBool b = 0) = (a = b) := by cases a <;> cases b <;> simp [W.ofBool]
  have s1 (q : Int) : z + BitVec.ofInt 64 q = BitVec.ofInt 64 (z.toInt + q) := by rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  have s2 : 0x7fffffffffffffff + z >>> (63 : Nat) = BitVec.ofInt 64 (if z.toInt < 0 then -2 ^ 63 else 2 ^ 63 - 1) := by
    have := z.isLt; have := BitVec.toInt_eq_toNat_cond z
    apply BitVec.eq_of_toNat_eq; split <;> simp [BitVec.toNat_add, Nat.shiftRight_eq_div_pow] <;> omega
  have q1 : -(2 ^ 63 - 1) ≤ (p + 2 ^ 62) / 2 ^ 63 := by omega
  have q2 : if x.toInt = -2 ^ 63 ∧ y.toInt = -2 ^ 63 then (p + 2 ^ 62) / 2 ^ 63 = 2 ^ 63 else (p + 2 ^ 62) / 2 ^ 63 < 2 ^ 63 := by split <;> omega
  generalize (p + 2 ^ 62) / 2 ^ 63 = q at *; 
  have hb : (BitVec.ofInt 64 q).toInt = if q = 2 ^ 63 then -2 ^ 63 else q := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; split at q2 <;> (repeat' split) <;> omega
  simp only [xo, s1, s2, hb]
  generalize z.toInt = w at *
  by_cases h : x.toInt = -2 ^ 63 ∧ y.toInt = -2 ^ 63
  · simp only [h, and_self, if_true, decide_true] at q2 ⊢
    simp only [q2, if_true]
    split <;> rename_i c <;> simp at c <;> refine congrArg (BitVec.ofInt 64) ?_ <;> (repeat' split) <;> omega
  · simp only [h, if_false, decide_false] at q2 ⊢
    simp only [if_neg (show ¬ q = 2 ^ 63 by omega)]
    split <;> rename_i c <;> simp at c <;> refine congrArg (BitVec.ofInt 64) ?_ <;> (repeat' split) <;> omega

theorem xZMulh (d n m : BitVec 5) : BodyVL (fun VL => execute_SQRDMULH_Z_ZZ__ VL d.toNat 64 m.toNat n.toNat) (.z3 anyVl .sqrdmulh 64 d.toNat n.toNat m.toNat) := by
  open_sve [eq_self]
  sve_loop (fun e => rdmlahZ 0#64 ((Zr σ n.toNat VL).extractLsb' (e * 64) 64) ((Zr σ m.toNat VL).extractLsb' (e * 64) 64)) [rdmlahZ]
  all_goals ours_simp [eval_rdmlah, hr.el, BitVec.setWidth_eq]
theorem zMulh (size : BitVec 2) (Zm : BitVec 5) (R : BitVec 1) (Zn Zd : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SQRDMULH_Z_ZZ__ size Zm R Zn Zd) [.sve2] (.z3 anyVl .sqrdmulh 64 Zd.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZMulh Zd Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_SQRDMULH_Z_ZZ__
theorem xZMlah (d n m : BitVec 5) : BodyVL (fun VL => execute_SQRDMLAH_Z_ZZZ__ VL d.toNat 64 m.toNat n.toNat) (.z3 anyVl .sqrdmlah 64 d.toNat n.toNat m.toNat) := by
  open_sve [eq_self]
  sve_loop (fun e => rdmlahZ ((Zr σ d.toNat VL).extractLsb' (e * 64) 64) ((Zr σ n.toNat VL).extractLsb' (e * 64) 64) ((Zr σ m.toNat VL).extractLsb' (e * 64) 64)) [rdmlahZ]
  all_goals ours_simp [eval_rdmlah, hr.el, BitVec.setWidth_eq]
theorem zMlah (size : BitVec 2) (Zm : BitVec 5) (S : BitVec 1) (Zn Zda : BitVec 5) (ok : (size == 3#2) = true) :
    Body (decode_SQRDMLAH_Z_ZZZ__ size Zm S Zn Zda) [.sve2] (.z3 anyVl .sqrdmlah 64 Zda.toNat Zn.toNat Zm.toNat) none := by
  obtain rfl := eq_of_beq ok
  refine (xZMlah Zda Zn Zm).body fun σ c F VL v Q q => ?_
  sve_decode execute_SQRDMLAH_Z_ZZZ__

end SailArm
