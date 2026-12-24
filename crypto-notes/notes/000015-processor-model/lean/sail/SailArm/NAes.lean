import SailArm.NSha
/-! # aese, aesd, aesmc, aesimc, pmull -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## Rounds -/

def sbox (inv : Bool) (b : BitVec 8) : BitVec 8 := (Op.eval (.sbox inv) (b.setWidth 64) 0#64 0#64).setWidth 8
theorem sbox_wide : ∀ (inv : Bool) (b : BitVec 8), Op.eval (.sbox inv) (b.setWidth 64) 0#64 0#64 = (sbox inv b).setWidth 64 := by decide +kernel
set_option hygiene false in
macro "sub_bytes " inv:term : tactic => `(tactic| (
  sail_run until [SailArm.rounds]
  refine WP.elems (p := id) (k := 8) (n := 16) (fun e => sbox $inv (x.extractLsb' (e * 8) 8)) (by omega) (fun e b h1 h2 h3 => ?_) fun v hv => ?_
  · sail_run
    refine ⟨rfl, _, rfl, ?_⟩
    simp only [set_slice, id, show ((e : Int) * 8).toNat = e * 8 by omega]
    refine congrArg _ ?_
    generalize x.extractLsb' _ 8 = y
    revert y; decide +kernel
  · sail_run; exact q v hv))
theorem subBytes_spec {x : BitVec 128} (q : ∀ v : BitVec 128, (∀ e < 16, v.extractLsb' (e * 8) 8 = sbox false (x.extractLsb' (e * 8) 8)) → Q v σ) : WP (AESSubBytes x) σ Q F := by
  sub_bytes false
theorem invSubBytes_spec {x : BitVec 128} (q : ∀ v : BitVec 128, (∀ e < 16, v.extractLsb' (e * 8) 8 = sbox true (x.extractLsb' (e * 8) 8)) → Q v σ) : WP (AESInvSubBytes x) σ Q F := by
  sub_bytes true
theorem shiftRows (x : BitVec 128) (e : Nat) (h : e < 16) : (AESShiftRows x).extractLsb' (e * 8) 8 = x.extractLsb' ((4 * ((e / 4 + e % 4) % 4) + e % 4) * 8) 8 := by
  rcases cases16 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := omega) only [AESShiftRows, sail_simp, seval]
theorem invShiftRows (x : BitVec 128) (e : Nat) (h : e < 16) : (AESInvShiftRows x).extractLsb' (e * 8) 8 = x.extractLsb' ((4 * ((e / 4 + 4 - e % 4) % 4) + e % 4) * 8) 8 := by
  rcases cases16 h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := omega) only [AESInvShiftRows, sail_simp, seval]
theorem column (v : BitVec 128) (c : Nat) :
    ((v.extractLsb' (4 * c * 8) 8).setWidth 64 <<< 0 ||| ((v.extractLsb' ((4 * c + 1) * 8) 8).setWidth 64 <<< 8 ||| ((v.extractLsb' ((4 * c + 2) * 8) 8).setWidth 64 <<< 16 |||
      (v.extractLsb' ((4 * c + 3) * 8) 8).setWidth 64 <<< 24))).setWidth 32 = v.extractLsb' (c * 32) 32 := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h <;> simp (disch := omega) only [decide_eq_true, decide_eq_false, Nat.not_lt] <;> simp <;> congr 1 <;> omega
theorem xAes (d n : BitVec 5) (inv : Bool) : Body (execute_aarch64_instrs_vector_crypto_aes_round d.toNat inv n.toNat) [] (.aes inv d.toNat n.toNat) none := by
  open_body
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  cases inv <;> sail_run using [simdOn_spec, subBytes_spec, invSubBytes_spec] <;> post_plain
  all_goals
    rename_i v hv z hz
    refine Regs.vec (N := 128) (k := 32) hr (BitVec.isLt _) (.inr rfl) (by simp [isEsize]) hz fun j hj => ?_
    rw [← column v j, hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)]
    simp (disch := omega) only [shiftRows, invShiftRows]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [E.aesColumn, ours, hr.el, BitVec.setWidth_eq, slice_xor, ← BitVec.setWidth_xor, sbox_wide, seval, if_true, if_false, Bool.false_eq_true]
theorem aes (Rd Rn : BitVec 5) (D : BitVec 1) (_ : true = true) :
    Body (decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round Rd Rn D) [.aes] (.aes (D == 1#1) Rd.toNat Rn.toNat) none := by
  intro s s' e μ ops sym u L a b T σ M F A B
  have f : feat σ .FEAT_AES = true := F _ (.head _)
  have hc := M.sys.toCfg
  sail_run [f] until [execute_aarch64_instrs_vector_crypto_aes_round]
  exact xAes _ _ _ s s' e μ ops sym u L a b T σ M nofun A B

/-! ## Columns -/

theorem four_bytes (a b c d : BitVec 8) : (BitVec.ofNat 64 (a.toNat <<< 0 ||| b.toNat <<< 8 ||| c.toNat <<< 16 ||| d.toNat <<< 24)).setWidth 32 = d ++ c ++ b ++ a := by
  ext i hi
  have z (x : BitVec 8) (j) (h : 8 ≤ j) : x.getLsbD j = false := BitVec.getLsbD_of_ge _ _ h
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.testBit_toNat, BitVec.getLsbD_append]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, z, Nat.not_le, Nat.not_lt] <;> simp <;> congr 1
theorem byte_of (y : BitVec 32) (k : Nat) : (y.setWidth 64).toNat >>> k % 256 = (y.extractLsb' k 8).toNat := by
  have := y.isLt; simp [Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega)]
theorem ff : ∀ b : BitVec 8, GF8.mul 1 b.toNat = b.toNat ∧ GF8.mul 2 b.toNat = (FFmul02 b).toNat ∧ GF8.mul 3 b.toNat = (FFmul03 b).toNat ∧ GF8.mul 9 b.toNat = (FFmul09 b).toNat ∧
    GF8.mul 11 b.toNat = (FFmul0B b).toNat ∧ GF8.mul 13 b.toNat = (FFmul0D b).toNat ∧ GF8.mul 14 b.toNat = (FFmul0E b).toNat := by decide +kernel
def mixRow (inv : Bool) (a b c d : BitVec 8) : BitVec 8 := if inv then FFmul0E a ^^^ FFmul0B b ^^^ FFmul0D c ^^^ FFmul09 d else FFmul02 a ^^^ FFmul03 b ^^^ c ^^^ d
theorem mix_eq (inv : Bool) (y : BitVec 32) : (Op.eval (.mixColumn inv) (y.setWidth 64) 0 0).setWidth 32 =
    let b (k : Nat) := y.extractLsb' k 8
    mixRow inv (b 24) (b 0) (b 8) (b 16) ++ mixRow inv (b 16) (b 24) (b 0) (b 8) ++ mixRow inv (b 8) (b 16) (b 24) (b 0) ++ mixRow inv (b 0) (b 8) (b 16) (b 24) := by
  cases inv <;> simp only [Op.eval, GF8.mix, mixRow, byte_of, ff, ← BitVec.toNat_xor, seval, if_true, if_false, Bool.false_eq_true] <;> exact four_bytes ..
theorem xAesmc (d n : BitVec 5) (inv : Bool) : Body (execute_aarch64_instrs_vector_crypto_aes_mix d.toNat inv n.toNat) [] (.aesmc inv d.toNat n.toNat) none := by
  open_body
  simp [A64.sem, vwrite, Arr.ok, Arr.bits, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  cases inv <;> sail_run [set_slice] using [simdOn_spec] <;> post_plain
  all_goals
    refine Regs.vec (N := 128) (k := 32) hr (BitVec.isLt _) (.inr rfl) (by simp [isEsize]) ‹_› fun j hj => ?_
    ours_simp [hr.el, tr_eq, wide_narrow, mix_eq]
    refine ext_bytes (n := 4) fun k hk => ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [mixRow, slice_update_same, slice_update_other, sail_simp, seval, if_true, if_false, Bool.false_eq_true] <;> ac_rfl
theorem aesmc (Rd Rn : BitVec 5) (D : BitVec 1) (_ : true = true) :
    Body (decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix Rd Rn D) [.aes] (.aesmc (D == 1#1) Rd.toNat Rn.toNat) none := by
  intro s s' e μ ops sym u L a b T σ M F A B
  have f : feat σ .FEAT_AES = true := F _ (.head _)
  have hc := M.sys.toCfg
  sail_run [f] until [execute_aarch64_instrs_vector_crypto_aes_mix]
  exact xAesmc _ _ _ s s' e μ ops sym u L a b T σ M nofun A B

/-! ## Products of polynomials -/

theorem two_xor (a b : Nat) : 2 * (a ^^^ b) = 2 * a ^^^ 2 * b := by
  have := Nat.shiftLeft_xor_distrib (a := a) (b := b) (i := 1); simpa [Nat.shiftLeft_eq, Nat.mul_comm] using this
theorem clmul_xor (n a b y : Nat) : clmulAux n (a ^^^ b) y = clmulAux n a y ^^^ clmulAux n b y := by
  induction n generalizing y with
  | zero => simp [clmulAux]
  | succ n ih => simp only [clmulAux, ih, two_xor]; split <;> first | ac_rfl | simp
theorem clmul_two (n a y : Nat) : clmulAux n (2 * a) y = 2 * clmulAux n a y := by
  induction n generalizing y with
  | zero => simp [clmulAux]
  | succ n ih => simp only [clmulAux, ih, two_xor]; split <;> simp
theorem low_xor (x : Nat) : x % 2 ^^^ 2 * (x / 2) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i <;> simp [Nat.testBit_succ, Nat.xor_div_two] <;> omega
theorem clmul_bit (n b y : Nat) (hb : b < 2) (h : y < 2 ^ n) : clmulAux n b y = if b = 1 then y else 0 := by
  induction n generalizing y with
  | zero => simp [clmulAux]; omega
  | succ n ih =>
    rw [clmulAux, ih _ (by omega)]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp
    · have := low_xor y; rcases Nat.mod_two_eq_zero_or_one y with e | e <;> simpa [e] using this
theorem clmul_comm (m n x y : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ n) : clmulAux n x y = clmulAux m y x := by
  induction m generalizing x with
  | zero => rw [show x = 0 by omega, clmul_bit _ _ _ (by omega) hy]; rfl
  | succ m ih => rw [clmulAux, ← ih _ (by omega), ← clmul_bit n _ y (Nat.mod_lt _ (by omega)) hy, ← clmul_two, ← clmul_xor, low_xor]
theorem clmul_top (n x y : Nat) : clmulAux (n + 1) x y = clmulAux n x y ^^^ if y.testBit n then x <<< n else 0 := by
  induction n generalizing y with
  | zero => simp [clmulAux, Nat.testBit_zero]
  | succ n ih =>
    rw [clmulAux, ih, clmulAux, two_xor, Nat.xor_assoc, Nat.testBit_succ]
    congr 2; split <;> simp [Nat.shiftLeft_succ]
theorem rounds_id {f : Int → β → Id (ForInStep β)} (I : Nat → β → Prop) (k : Nat) (lo : Int) (h0 : I 0 b) (hs : ∀ j b, j < k → I j b → ∃ v, f (lo + j) b = .yield v ∧ I (j + 1) v) :
    I k (rounds f k lo b) := by
  induction k generalizing lo b I with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨v, e, hv⟩ := hs 0 b (by omega) h0
    rw [rounds_succ, show f lo b = .yield v by simpa using e]
    exact ih (fun j => I (j + 1)) (lo + 1) hv fun j b hj hI => by
      have := hs (j + 1) b (by omega) hI
      rwa [show lo + ((j + 1 : Nat) : Int) = lo + 1 + j by omega] at this
theorem poly (x y : W) : (PolynomialMult x y).toNat = clmulAux 64 x.toNat y.toNat := by
  rw [clmul_comm 64 64 _ _ x.isLt y.isLt]
  simp only [PolynomialMult, Id.run, range_eq]
  refine rounds_id (fun j (r : BitVec (64 + 64)) => r.toNat = clmulAux j y.toNat x.toNat) 64 0 rfl fun j r hj h => ⟨_, rfl, ?_⟩
  have : y.toNat <<< j < 2 ^ 128 := by
    have := y.isLt
    rw [Nat.shiftLeft_eq, show 128 = 64 + 64 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul'' this (Nat.pow_lt_pow_right (by omega) hj)
  rw [clmul_top, ← h, BitVec.testBit_toNat]
  simp only [sail_simp, Int.zero_add]
  cases e : x.getLsbD j
  · rw [if_neg (by simp [BitVec.eq_of_getLsbD_eq_iff, e])]; simp
  · rw [if_pos (by simp [BitVec.eq_of_getLsbD_eq_iff, e])]; simp [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show y.toNat < 340282366920938463463374607431768211456 by have := y.isLt; omega)]
theorem poly_lo (x y : W) : Op.eval .clmulLo x y 0#64 = (PolynomialMult x y).extractLsb' 0 64 := by apply BitVec.eq_of_toNat_eq; simp [Op.eval, poly]
theorem poly_hi (x y : W) : Op.eval .clmulHi x y 0#64 = (PolynomialMult x y).extractLsb' 64 64 := by apply BitVec.eq_of_toNat_eq; simp [Op.eval, poly]
theorem pmull (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (ok : (size == 3#2) = true) :
    Body (decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly Rd Rn Rm size Q) [.pmull] (.pmull (Q == 1#1) Rd.toNat Rn.toNat Rm.toNat) none := by
  cases eq_of_beq ok
  open_body
  rcases bv1 Q with rfl | rfl <;> simp [A64.sem, vwrite, Arr.ok, Arr.bits, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have f : feat σ .FEAT_PMULL = true := F _ (.head _)
    sail_run [f]
    post_plain
    refine Regs.vec (N := 128) (k := 64) hr (BitVec.isLt _) (.inr rfl) (by simp [isEsize]) ‹_› fun j hj => ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp (disch := omega) only [ours, hr.lane, poly_lo, poly_hi, slice_upd_in, slice_zero, BitVec.setWidth_eq, sail_simp, seval, if_true, if_false, Bool.false_eq_true]

end SailArm
