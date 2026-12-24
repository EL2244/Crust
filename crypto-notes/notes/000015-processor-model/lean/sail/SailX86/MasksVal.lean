import SailX86.ArVal
import SailX86.BTest
/-! # Comparisons and absolute values of short elements -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
def short (k : Nat) : Prop := k = 8 ∨ k = 16 ∨ k = 32
theorem m_gt {k : Nat} (hk : short k) (x y : BitVec k) : is_gt x y = if y.toInt < x.toInt then 1#1 else 0#1 := by
  have := x.isLt; have := y.isLt
  have e : is_gt x y = (y.signExtend (k + 1) - x.signExtend (k + 1)).extractLsb' k 1 := by rcases hk with rfl | rfl | rfl <;> simp only [is_gt, access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length] <;> rfl
  rw [e, bit_ite]
  rcases hk with rfl | rfl | rfl <;> simp only [BitVec.toNat_sub, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth] <;>
    congr 1 <;> apply propext <;> split <;> split <;> split <;> split <;> simp at * <;> omega
theorem m_gtu {k : Nat} (hk : short k) (x y : BitVec k) : is_gt_u x y = if y.toNat < x.toNat then 1#1 else 0#1 := by
  have := x.isLt; have := y.isLt
  have e : is_gt_u x y = (y.setWidth (k + 1) - x.setWidth (k + 1)).extractLsb' k 1 := by rcases hk with rfl | rfl | rfl <;> simp only [is_gt_u, access_eq, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.length] <;> rfl
  rw [e, bit_ite]
  rcases hk with rfl | rfl | rfl <;> simp only [BitVec.toNat_sub, BitVec.toNat_setWidth] <;> congr 1 <;> apply propext <;> omega
theorem m_eq {k : Nat} (hk : short k) (x y : BitVec k) : is_eq x y = if x = y then 1#1 else 0#1 := by
  rw [is_eq, b_zero _ (by rcases hk with rfl | rfl | rfl <;> decide), zb]; simp only [BitVec.xor_eq_zero_iff]
theorem o_eq {k : Nat} (hk : short k) (x y : BitVec k) : Op.eval .eqz (x.setWidth 64 ^^^ y.setWidth 64) 0 0 = if x = y then 1#64 else 0#64 := by
  rw [← BitVec.setWidth_xor, b_eqz, zb_wide _ (by rcases hk with rfl | rfl | rfl <;> decide), zb]; simp only [BitVec.xor_eq_zero_iff]; split <;> rfl
theorem o_lts {k : Nat} (hk : short k) (x y : BitVec k) : Op.eval .lts (x.signExtend 64) (y.signExtend 64) 0 = if x.toInt < y.toInt then 1#64 else 0#64 := by
  have l : k ≤ 64 := by rcases hk with rfl | rfl | rfl <;> decide
  simp only [Op.eval, W.ofBool, BitVec.toInt_signExtend_of_le l]; split <;> simp_all
theorem o_ltu {k : Nat} (hk : short k) (x y : BitVec k) : Op.eval .ltu (x.setWidth 64) (y.setWidth 64) 0 = if x.toNat < y.toNat then 1#64 else 0#64 := by
  have l : k ≤ 64 := by rcases hk with rfl | rfl | rfl <;> decide
  simp only [Op.eval, W.ofBool, BitVec.toNat_setWidth_of_le l]; split <;> simp_all [BitVec.lt_def, BitVec.toNat_setWidth_of_le l]
theorem spread {k : Nat} (hk : short k) (c : Prop) [Decidable c] : (0#64 - if c then 1#64 else 0#64).setWidth k = (if c then 1#1 else 0#1).signExtend k := by
  rcases hk with rfl | rfl | rfl <;> split <;> rfl
theorem m_cmpeq {k : Nat} (hk : short k) (x y : BitVec k) : (0#64 - Op.eval .eqz (x.setWidth 64 ^^^ y.setWidth 64) 0 0).setWidth k = cmp_eq x y := by
  rw [o_eq hk, spread hk, cmp_eq, m_eq hk]; rfl
theorem m_cmpeq_same {k : Nat} (hk : short k) (x : BitVec k) : (BitVec.allOnes 64).setWidth k = cmp_eq x x := by
  rw [← m_cmpeq hk, o_eq hk, if_pos rfl]; rfl
theorem m_cmpgt {k : Nat} (hk : short k) (x y : BitVec k) : (0#64 - Op.eval .lts (y.signExtend 64) (x.signExtend 64) 0).setWidth k = cmp_gt x y := by
  rw [o_lts hk, spread hk, cmp_gt, m_gt hk]; rfl
theorem m_cmpgt_same {k : Nat} (hk : short k) (x : BitVec k) : 0#k = cmp_gt x x := by
  rw [← m_cmpgt hk, o_lts hk, if_neg (Int.lt_irrefl _)]; simp
theorem m_e1 {k : Nat} (hk : short k) (x y : BitVec k) (σ) : packed_elem_op .PB_CmpEq x y σ = .ok (cmp_eq x y) σ := WP.eq (by rcases hk with rfl | rfl | rfl <;> sail_run <;> sail_rfl)
theorem m_e2 {k : Nat} (hk : short k) (x y : BitVec k) (σ) : packed_elem_op .PB_CmpGt x y σ = .ok (cmp_gt x y) σ := WP.eq (by rcases hk with rfl | rfl | rfl <;> sail_run <;> sail_rfl)
theorem m_abs {k : Nat} (hk : k = 16 ∨ k = 32) (x : BitVec k) :
    (if (x.extractLsb' (k - 1) 1).setWidth 64 = 0 then x.setWidth 64 else 0#64 - x.setWidth 64).setWidth k = Functions.abs x := by
  have e : Functions.abs x = (x ^^^ (x.extractLsb' (k - 1) 1).signExtend k) - (x.extractLsb' (k - 1) 1).signExtend k := by
    rcases hk with rfl | rfl <;> simp only [Functions.abs, access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length] <;> rfl
  have l : k ≤ 64 := by omega
  rw [e]
  rcases bv1 (x.extractLsb' (k - 1) 1) with z | z <;> simp only [z, ar_sext1]
  · simp [l]
  · rw [if_neg (by decide), show 0#64 = (0#k).setWidth 64 by simp, ar_sub _ _ l, BitVec.xor_allOnes, BitVec.zero_sub, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
    rcases hk with rfl | rfl <;> rfl
theorem abs_spec (k : Nat) (n : Nat) (a : BitVec n) (σ) (k0 : 0 < k) : packed_unop .PU_Abs k a σ = .ok (lanes n k fun j => Functions.abs (a.extractLsb' (j * k) k)) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := k) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run
  exact ⟨congrArg _ (update_elem r k0 _ rfl rfl), rfl⟩

def predE (w : Nat) (signed : Bool) (n : Nat) (a b : E) : E :=
  match n with
  | 0 => Vec.eq a b | 1 => Vec.lt w signed a b | 2 => Vec.flip (Vec.lt w signed b a) | 3 => Vec.zero
  | 4 => Vec.flip (Vec.eq a b) | 5 => Vec.flip (Vec.lt w signed a b) | 6 => Vec.lt w signed b a | _ => .c 1
theorem cmpI_eq : Vec.cmpI (vI m [a, b, c, .imm v] k z) w s = Vec.toK (vI m [a, b, c, .imm v] k z) w (predE w s (v.toNat % 8)) := rfl
theorem pred3 (c : Byte) : (c.setWidth 64).toNat % 8 = (c.extractLsb' 0 3).toNat := by revert c; decide
theorem pred_u {k : Nat} (hk : short k) {x y : BitVec k} (n : BitVec 3) (ha : a.eval sym nx reg ld = x.setWidth 64) (hb : b.eval sym nx reg ld = y.setWidth 64) :
    ((predE k false n.toNat a b).eval sym nx reg ld).getLsbD 0 = (cmp_u_pred x y n.toNat).getLsbD 0 := by
  have : x = y ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
  rcases bv3 n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [predE, cmp_u_pred, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Vec.eq, Vec.lt, Vec.flip, Vec.zero, Bool.false_eq_true, if_false, ours, ha, hb, o_eq hk, o_ltu hk, m_eq hk, m_gtu hk, this] <;>
    (repeat' split) <;> first | rfl | omega
theorem pred_s {k : Nat} (hk : short k) {x y : BitVec k} (n : BitVec 3) (ha : a.eval sym nx reg ld = x.setWidth 64) (hb : b.eval sym nx reg ld = y.setWidth 64) :
    ((predE k true n.toNat a b).eval sym nx reg ld).getLsbD 0 = (cmp_s_pred x y n.toNat).getLsbD 0 := by
  have : x = y ↔ x.toInt = y.toInt := BitVec.toInt_inj.symm
  have l : k ≤ 64 := by rcases hk with rfl | rfl | rfl <;> decide
  have w (z : BitVec k) : (z.setWidth 64).setWidth k = z := by simp [l]
  rcases bv3 n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [predE, cmp_s_pred, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Vec.eq, Vec.lt, Vec.flip, Vec.zero, if_true, ours, eval_sext l, ha, hb, w, o_eq hk, o_lts hk, m_eq hk, m_gt hk, this] <;>
    (repeat' split) <;> first | rfl | omega
set_option hygiene false in
macro "bits_loop" : tactic => `(tactic| (
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine (id_range ..).trans ?_
  rw [show (Int.tdiv (Sail.BitVec.length b) (k : Nat) - 1 + 1 - 0).toNat = n / k from count_nat _]
  refine fold_congr _ _ fun r j _ => ?_))
theorem pcmpu_eq (k : Nat) (k0 : 0 < k) (a b : BitVec n) (p) : avx_pcmp_u k a b p = bitsOf (n / k) fun j => cmp_u_pred (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k) p := by
  unfold avx_pcmp_u; bits_loop
  rw [show ((0 : Int) + j).toNat = j by omega, velem_eq _ k0, velem_eq _ k0]
theorem pcmps_eq (k : Nat) (k0 : 0 < k) (a b : BitVec n) (p) : avx_pcmp_s k a b p = bitsOf (n / k) fun j => cmp_s_pred (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k) p := by
  unfold avx_pcmp_s; bits_loop
  rw [show ((0 : Int) + j).toNat = j by omega, velem_eq _ k0, velem_eq _ k0]
theorem ptestm_eq' (k : Nat) (k0 : 0 < k ∧ k ≤ 512) (a b : BitVec n) (ng) : avx_ptestm k a b ng = bitsOf (n / k) fun j => ~~~zb (a.extractLsb' (j * k) k &&& b.extractLsb' (j * k) k) ^^^ ng := by
  unfold avx_ptestm; bits_loop
  rw [b_nonzero _ k0.2, show ((0 : Int) + j).toNat = j by omega, velem_eq _ k0.1, velem_eq _ k0.1]
theorem m_test {k : Nat} (l : k ≤ 64) (x y : BitVec k) : (Op.eval .eqz (x.setWidth 64 &&& y.setWidth 64) 0 0 ^^^ 1).getLsbD 0 = (~~~zb (x &&& y) ^^^ 0#1).getLsbD 0 := by
  rw [← BitVec.setWidth_and, b_eqz, zb_wide _ l]; generalize zb _ = z; revert z; decide
theorem movm2_eq (n : Nat) (m : W) : avx_vpmovm2 (vl := n) 64 m = lanes n 64 fun j => (m.extractLsb' j 1).signExtend 64 := by
  unfold avx_vpmovm2
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  rw [update_any (k := 64) _ _ (by omega), show ((j : Int) * (64 : Nat)).toNat = j * 64 by omega]
  congr 1
  rw [access_eq, Int.toNat_natCast]
  have (m q : Nat) (h : m = 64) (g : q = 64) (y : BitVec 1) : ((sign_extend (m := m) (BitVec.join1 [y])).setWidth q).setWidth 64 = y.signExtend 64 := by subst h g; revert y; decide
  refine this _ _ ?_ ?_ _ <;> omega
/-- an element of 32 bits of a broadcast operand -/
theorem el_bcast32 {m : MemOp} {mem : Mem} {j : Nat} (hb : m.bcast = true) : (Vec.el (.mem m) 32 j).eval sym nx reg (mem.word a 4) = ((rdMem mem a 4).setWidth 32).setWidth 64 := by
  simp only [Vec.el, Vec.lane, hb, Nat.reduceEqDiff, if_true, if_false, ours, eval_shl (show 32 < 2 ^ 64 by omega)]
  generalize rdMem mem a 4 = x
  congr 1
  ext i hi
  have := BitVec.getLsbD_of_ge x
  rcases (by omega : j * 32 % 64 = 0 ∨ j * 32 % 64 = 32) with e | e <;> simp [e, ← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega, show 32 + i < 64 by omega, this (32 + i) (by omega)]

end SailX86
