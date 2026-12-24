import SailX86.PPerm
import SailX86.ArBase
/-! # Shuffles by an immediate, and vpmultishiftqb: elements of Sail's results -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem two_nat (imm : BitVec 8) : (Sail.BitVec.extractLsb imm 1 0).toNat = imm.toNat >>> 0 % 4 ∧ (Sail.BitVec.extractLsb imm 3 2).toNat = imm.toNat >>> 2 % 4 ∧
    (Sail.BitVec.extractLsb imm 5 4).toNat = imm.toNat >>> 4 % 4 ∧ (Sail.BitVec.extractLsb imm 7 6).toNat = imm.toNat >>> 6 % 4 := ⟨rfl, rfl, rfl, rfl⟩
theorem slice_block {n k j : Nat} (g : Nat → BitVec 128) (hk : k = 32 ∨ k = 64) (h : j * k / 128 < n / 128) : (lanes n 128 g).extractLsb' (j * k) k = (g (j * k / 128)).extractLsb' (j * k % 128) k := by
  rw [← slice_lanes (g := g) h, slice_slice _ (by rcases hk with rfl | rfl <;> omega)]; congr 1; omega
theorem slice_shufps {n j : Nat} (a b : BitVec n) (imm : BitVec 8) (hn : n % 128 = 0) (h : j < n / 32) :
    (avx_shufps a b imm).extractLsb' (j * 32) 32 = (if j % 4 < 2 then a else b).extractLsb' ((j / 4 * 4 + imm.toNat >>> (2 * (j % 4)) % 4) * 32) 32 := by
  have : avx_shufps a b imm = lanes n 128 fun i => shufps_lane (a.extractLsb' (i * 128) 128) (b.extractLsb' (i * 128) 128) imm := by
    unfold avx_shufps; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega), velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
  rw [this, slice_block _ (.inl rfl) (by omega), show j * 32 / 128 = j / 4 by omega, show j * 32 % 128 = j % 4 * 32 by omega]
  unfold shufps_lane
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with e | e | e | e <;>
    simp (disch := omega) only [e, velem_bits_eq, two_nat, slice_app_lo, slice_app_hi, slice_whole, slice_slice, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, if_true, if_false] <;> congr 1 <;> omega
theorem blend_bit (a b : BitVec n) (c : BitVec 1) : blend a b c = if c = 1#1 then b else a := by
  rcases bv1 c with rfl | rfl
  · exact blend_bool a b false
  · exact blend_bool a b true
theorem bit_nat (imm : BitVec n) (i : Nat) : (imm.extractLsb' i 1).toNat = imm.toNat >>> i % 2 := rfl
theorem slice_shufpd {n j : Nat} (a b : BitVec n) (imm : BitVec 8) (hn : n % 128 = 0) (h : j < n / 64) :
    (avx_shufpd a b imm).extractLsb' (j * 64) 64 = (if j % 2 = 0 then a else b).extractLsb' ((j / 2 * 2 + imm.toNat >>> j % 2) * 64) 64 := by
  have : avx_shufpd a b imm = lanes n 128 fun i => shufpd_lane (a.extractLsb' (i * 128) 128) (b.extractLsb' (i * 128) 128) (imm.extractLsb' (i * 2) 1) (imm.extractLsb' (i * 2 + 1) 1) := by
    unfold avx_shufpd; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega), velem_eq _ (by omega), access_eq, access_eq]; exact BitVec.setWidth_eq _
  rw [this, slice_block _ (.inr rfl) (by omega), show j * 64 / 128 = j / 2 by omega, show j * 64 % 128 = j % 2 * 64 by omega, ← bit_nat]
  have u (x : BitVec n) (c : BitVec 1) : blend (Sail.BitVec.extractLsb (x.extractLsb' (j / 2 * 128) 128) 63 0) (Sail.BitVec.extractLsb (x.extractLsb' (j / 2 * 128) 128) 127 64) c =
      x.extractLsb' ((j / 2 * 2 + c.toNat) * 64) 64 := by
    rw [blend_bit]; rcases bv1 c with rfl | rfl
    · exact (slice_slice (j := 0) (k := 64) x (by omega)).trans (by congr 1; simp; omega)
    · exact (slice_slice (j := 64) (k := 64) x (by omega)).trans (by congr 1; simp; omega)
  unfold shufpd_lane
  rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with e | e <;> rw [e]
  · rw [slice_app_lo _ _ (by omega), show j / 2 * 2 = j by omega, if_pos rfl]; exact (slice_whole _).trans ((u ..).trans (by rw [show j / 2 * 2 = j by omega]))
  · rw [slice_app_hi _ _ (by omega), show j / 2 * 2 + 1 = j by omega, if_neg (by omega)]; exact (slice_whole _).trans (u ..)
theorem slice_permilpd {n j : Nat} (a : BitVec n) (imm : BitVec 8) (hn : n % 128 = 0) (h : j < n / 64) :
    (avx_vpermilpd_imm a imm).extractLsb' (j * 64) 64 = a.extractLsb' ((j / 2 * 2 + imm.toNat >>> j % 2) * 64) 64 := by
  have : avx_vpermilpd_imm a imm = lanes n 128 fun i => avx_vpermilpd_imm_128 (a.extractLsb' (i * 128) 128) (imm >>> (i * 2)) := by
    unfold avx_vpermilpd_imm; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
  rw [this, slice_block _ (.inr rfl) (by omega), show j * 64 / 128 = j / 2 by omega, show j * 64 % 128 = j % 2 * 64 by omega]
  unfold avx_vpermilpd_imm_128
  rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with e | e <;>
    simp (disch := omega) only [e, velem_bits_eq, access_eq, bit_nat, BitVec.toNat_ushiftRight, ← Nat.shiftRight_add, slice_app_lo, slice_app_hi, slice_whole, slice_slice, Nat.reduceMul, Nat.reduceSub] <;>
    first | rw [show j / 2 * 2 + 0 = j by omega] | rw [show j / 2 * 2 + 1 = j by omega]
  all_goals congr 1; omega
theorem slice_valign {n j : Nat} (a b : BitVec n) (imm : BitVec 8) (hn : isVl n) (h : j < n / 64) :
    (avx_valign 64 a b imm).extractLsb' (j * 64) 64 = if j + imm.toNat % (n / 64) < n / 64 then b.extractLsb' ((j + imm.toNat % (n / 64)) * 64) 64 else a.extractLsb' ((j + imm.toNat % (n / 64) - n / 64) * 64) 64 := by
  have : (avx_valign 64 a b imm).extractLsb' (j * 64) 64 = (a ++ b).extractLsb' ((j + imm.toNat % (n / 64)) * 64) 64 := by
    rcases hn with rfl | rfl | rfl
    all_goals
      show (((a ++ b) >>> (imm.toNat % (_ / 64) * 64)).extractLsb' 0 _).extractLsb' _ _ = _
      rw [slice_slice _ (by omega)]
      simp only [Sail.BitVec.length]
      ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]; congr 2; omega
  rw [this]
  rcases hn with rfl | rfl | rfl <;> split <;> first | rw [slice_app_lo _ _ (by omega)] | (rw [slice_app_hi _ _ (by omega)]; congr 1; omega)
theorem slice_shuf256 {j : Nat} (a b : BitVec 256) (imm : BitVec 8) (h : j < 4) :
    (avx_shuf_f32x4_256 a b imm).extractLsb' (j * 64) 64 = (if j / 2 < 1 then a else b).extractLsb' ((imm.toNat >>> (j / 2) % 2 * 2 + j % 2) * 64) 64 := by
  show (velem_nat 128 b (BitVec.access imm 1).toNat ++ velem_nat 128 a (BitVec.access imm 0).toNat).extractLsb' _ _ = _
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [velem_eq, access_eq, bit_nat, slice_app_lo, slice_app_hi, slice_slice, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, if_true, if_false] <;> congr 1 <;> omega
theorem slice_shuf512 {j : Nat} (a b : BitVec 512) (imm : BitVec 8) (h : j < 8) :
    (avx_shuf_f32x4_512 a b imm).extractLsb' (j * 64) 64 = (if j / 2 < 2 then a else b).extractLsb' ((imm.toNat >>> (2 * (j / 2)) % 4 * 2 + j % 2) * 64) 64 := by
  show (velem_nat 128 b (imm.toNat >>> 6 % 4) ++ (velem_nat 128 b (imm.toNat >>> 4 % 4) ++ (velem_nat 128 a (imm.toNat >>> 2 % 4) ++ velem_nat 128 a (imm.toNat >>> 0 % 4)))).extractLsb' _ _ = _
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [velem_eq, slice_app_lo, slice_app_hi, slice_slice, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, if_true, if_false] <;> congr 1 <;> omega
theorem slice_select {t : Nat} (a b : BitVec 256) (c : Nat) (s : BitVec 2) (z : BitVec 1) (hs : s.toNat = c % 4) (hz : z.toNat = c >>> 3 % 2) (h : t < 2) :
    (vperm2_select a b s z).extractLsb' (t * 64) 64 = if c.testBit 3 then 0#64 else (if c.testBit 1 then b else a).extractLsb' ((c % 2 * 2 + t) * 64) 64 := by
  have e3 : c.testBit 3 = decide (z.toNat = 1) := by rw [hz, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have e1 : c.testBit 1 = decide (s.toNat / 2 = 1) := by rw [hs, Nat.testBit_eq_decide_div_mod_eq]; congr 1; apply propext; omega
  rw [e3, e1, show c % 2 = s.toNat % 2 by omega]
  have s1 : sign_extend (m := 128) (Complement.complement 0#1) = BitVec.allOnes 128 ∧ sign_extend (m := 128) (Complement.complement 1#1) = 0#128 := by decide +kernel
  unfold vperm2_select
  rcases bv1 z with rfl | rfl
  · rw [s1.1, BitVec.and_allOnes]
    rcases bv2 s with rfl | rfl | rfl | rfl
    · exact (slice_slice (i := 0) (m := 128) a (by omega)).trans (by simp)
    · exact (slice_slice (i := 128) (m := 128) a (by omega)).trans (by simp; congr 1; omega)
    · exact (slice_slice (i := 0) (m := 128) b (by omega)).trans (by simp)
    · exact (slice_slice (i := 128) (m := 128) b (by omega)).trans (by simp; congr 1; omega)
  · rw [s1.2, BitVec.and_zero]; simp
theorem window (s : W) (q : Nat) (h : q < 64) : (forIn (m := Id) ({ start := 0, stop := 7, step := 1, step_pos := by decide } : IntRange) (zeros (n := 8)) fun b r =>
    pure (.yield (BitVec.update r b.toNat (BitVec.access s (((q : Int) + b).tmod 64).toNat)))) = (s.rotateRight q).setWidth 8 := by
  refine (id_lanes (n := 8) (k := 1) (fun b => s.extractLsb' ((q + b) % 64) 1) rfl fun r j _ => by rw [access_eq, Nat.mul_one]; rfl).trans (ar_ext (k := 1) (by omega) rfl fun j hj => ?_)
  rw [slice_lanes hj]
  ext i hi; obtain rfl : i = 0 := by omega
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h, Nat.mul_one, Nat.add_zero, show j < 8 by omega, show j < 64 by omega, decide_true, Bool.true_and]
  by_cases l : j < 64 - q <;> simp only [l, decide_true, decide_false, cond_true, cond_false, if_true, if_false, Bool.true_and, Nat.lt_one_iff] <;> exact congrArg _ (by omega)
theorem multishift_lane (c s : W) : avx_vpmultishiftqb_lane c s = lanes 64 8 fun i => (s.rotateRight (c.extractLsb' (i * 8) 6).toNat).setWidth 8 := by
  unfold avx_vpmultishiftqb_lane; id_open
  refine id_lanes _ rfl fun r i hi => ?_
  refine p_upd r _ _ (by omega) (by omega) rfl ?_
  rw [Int.toNat_natCast, velem_eq _ (by omega), show Sail.BitVec.extractLsb (c.extractLsb' (i * 8) 8) 5 0 = c.extractLsb' (i * 8) 6 from slice_slice (j := 0) (k := 6) c (by omega)]
  exact (BitVec.setWidth_eq _).trans (window s _ (c.extractLsb' (i * 8) 6).isLt)
theorem rol_neg (s : W) (q : BitVec 6) : Op.eval .rol s (0#64 - q.setWidth 64) 0 = s.rotateRight q.toNat := by
  have := q.isLt
  have e : (0#64 - q.setWidth 64).toNat % 64 = (64 - q.toNat) % 64 := by rw [BitVec.toNat_sub, BitVec.toNat_setWidth]; simp only [BitVec.toNat_ofNat]; omega
  simp only [Op.eval, e]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.mod_mod, Nat.mod_eq_of_lt this, hi, decide_true, Bool.true_and]
  by_cases a : i < (64 - q.toNat) % 64 <;> by_cases b : i < 64 - q.toNat <;> simp only [a, b, decide_true, decide_false, cond_true, cond_false, if_true, if_false, Bool.true_and] <;> first | omega | exact congrArg _ (by omega)
theorem slice_multishift {n j : Nat} (c s : BitVec n) (hn : n % 64 = 0) (h : j < n / 8) :
    (avx_vpmultishiftqb c s).extractLsb' (j * 8) 8 = ((s.extractLsb' (j / 8 * 64) 64).rotateRight ((c.extractLsb' (j / 8 * 64) 64).extractLsb' (j % 8 * 8) 6).toNat).setWidth 8 := by
  have : avx_vpmultishiftqb c s = lanes n 64 fun i => avx_vpmultishiftqb_lane (c.extractLsb' (i * 64) 64) (s.extractLsb' (i * 64) 64) := by
    unfold avx_vpmultishiftqb; id_open
    refine id_lanes _ (count_nat _) fun r j _ => ?_
    refine (p_upd r _ _ (by omega) (by omega) rfl ?_)
    rw [velem_eq _ (by omega), velem_eq _ (by omega)]; exact BitVec.setWidth_eq _
  rw [this, show j * 8 = j / 8 * 64 + j % 8 * 8 by omega, ← slice_slice (m := 64) _ (by omega), slice_lanes (by omega), multishift_lane, slice_lanes (by omega)]

end SailX86
