import SailX86.ArVal
/-! # Shifts by a constant: values -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 200000
set_option maxRecDepth 20000
def arSh (op : PackedShiftOp) (x : BitVec k) (c : Nat) : BitVec k := match op with | .PS_Srl => x >>> c | .PS_Sra => x.sshiftRight c | .PS_Sll => x <<< c
theorem ar_sra' (x : BitVec k) (c : Nat) (k0 : 0 < k) : (((x ^^^ (x.extractLsb' (k - 1) 1).signExtend k).setWidth (k + 64) >>> c).extractLsb' 0 k ^^^ (x.extractLsb' (k - 1) 1).signExtend k) = x.sshiftRight c := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have := BitVec.getLsbD_of_ge x (c + i)
  grind
theorem ar_sra (x : BitVec k) (c : Nat) (h : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) : zopz0zKzKzK x c = x.sshiftRight c := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ar_sra' x c (by omega)
theorem ar_min (op) (x : BitVec k) (c : Nat) : arSh op x (if k < c then k else c) = arSh op x c := by
  split
  · cases op <;> ext i hi <;> simp only [arSh, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
    · simp [show i < k by omega, show i < c by omega]
  · rfl
theorem ar_shift {n k : Nat} (op) (x : BitVec n) (c : Nat) (hk : k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128) : packed_uniform_shift op k x c = lanes n k fun j => arSh op (x.extractLsb' (j * k) k) c := by
  have k0 : 0 < k := by omega
  unfold packed_uniform_shift
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => ?_
  rw [Int.toNat_natCast, velem_eq _ k0, ← ar_min]
  refine Eq.trans ?_ (update_elem r k0 _ (hi := j * k + k - 1) (lo := j * k) rfl rfl)
  have e : ((j : Int) * k + k - 1).toNat - ((j : Int) * k).toNat + 1 = k := by rw [← Int.natCast_mul]; omega
  have w {m} (e : m = k) (y : BitVec k) (c : Nat) : y.setWidth m >>> c = (y >>> c).setWidth m ∧ y.setWidth m <<< c = (y <<< c).setWidth m ∧ zopz0zKzKzK (y.setWidth m) c = (y.sshiftRight c).setWidth m := by
    subst e; simp only [BitVec.setWidth_eq, ar_sra _ _ hk, and_self]
  cases op <;> simp only [gt_iff_lt, decide_eq_true_eq, arSh, Sail.shiftr, Sail.shiftl, Int.toNat_natCast, Int.ofNat_lt, w e]
theorem ar_imm (c : Byte) : (c.setWidth 64).toNat % 256 = c.toNat := by have := c.isLt; simp; omega
theorem ar_shr (x : BitVec k) (c : Byte) (h : k ≤ 64) : (Op.eval .shr (x.setWidth 64) (BitVec.ofNat 64 c.toNat) 0).setWidth k = arSh .PS_Srl x c.toNat := by
  rw [shr_nat _ (by have := c.isLt; omega)]; ext i hi; simp only [arSh, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have := BitVec.getLsbD_of_ge x (c.toNat + i); grind
theorem ar_shl (x : BitVec k) (c : Byte) (h : k ≤ 64) : (Op.eval .shl (x.setWidth 64) (BitVec.ofNat 64 c.toNat) 0).setWidth k = arSh .PS_Sll x c.toNat := by
  rw [shl_nat _ (by have := c.isLt; omega)]; ext i hi; simp only [arSh, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]; grind
theorem ar_sar (x : BitVec k) (c : Byte) (h : k ≤ 64) (k0 : 0 < k) : (Op.eval .sar (x.signExtend 64) (BitVec.ofNat 64 c.toNat) 0).setWidth k = arSh .PS_Sra x c.toNat := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.toNat < 2 ^ 64 by have := c.isLt; omega), arSh]
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend, BitVec.msb_eq_getLsbD_last]
  grind
theorem ar_shr64 (x : W) (c : Byte) : Op.eval .shr x (BitVec.ofNat 64 c.toNat) 0 = arSh .PS_Srl x c.toNat := by simpa using ar_shr x c (by omega)
theorem ar_shl64 (x : W) (c : Byte) : Op.eval .shl x (BitVec.ofNat 64 c.toNat) 0 = arSh .PS_Sll x c.toNat := by simpa using ar_shl x c (by omega)
theorem ar_sar64 (x : W) (c : Byte) : Op.eval .sar (x.signExtend 64) (BitVec.ofNat 64 c.toNat) 0 = arSh .PS_Sra x c.toNat := by simpa using ar_sar x c (by omega) (by omega)

def vexOkSh (op : Byte) (dg : BitVec 3) (bs : List Byte) (h : VH) : Bool :=
  h.map == 1 && h.pp == 1#2 && h.op == op && regF bs h.k == dg && (bs.getD h.k 0#8).extractLsb' 6 2 == 3#2 && bs.length == h.k + 2 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)
def evexOkSh (op : Byte) (dg : BitVec 3) (bs : List Byte) (h : EH) : Bool :=
  h.map == 1 && h.pp == 1#2 && h.w && h.op == op && regF bs 5 == dg && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)
set_option hygiene false in
macro "vex_sh" : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [vexOkSh, regF, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, dg⟩, md⟩, hl⟩, ok⟩ := ok
  simp only [vexShOps, VH.vl] at *
  open_exec
  cases vl
  all_goals
    vec_sem [show v < 32 by omega, Vec.shift, Vec.shiftBytes, ar_imm, reduceCtorEq] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    sail_run [p, hc.long, md, dg]
    post_plain
    plain_write))
set_option hygiene false in
macro "evex_sh" : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkSh, regF, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩, ok⟩ := ok
  simp only [evexShOps, EH.rm] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.shift, ar_imm, reduceCtorEq] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem, dg]
    post_plain
    simp only [set_Z, kmask_set]
    apply Regs.masked hr (hd := hv) (ha := ha8)
    case hy => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
    case ho => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
    case R => sail_inv
    case hn => simp [isVl]
    case hk => simp [isEsize]
    case hm => rfl
    case hc => rfl
    intro j hj))
set_option hygiene false in
macro "sh_elems" : tactic => `(tactic| (
  rw [ar_shift _ _ _ (by omega), slice_lanes hj]; elems [hr]
  with_reducible first | exact ar_shr64 .. | exact ar_shl64 .. | exact ar_sar64 .. | exact ar_shr _ _ (by omega) | exact ar_shl _ _ (by omega) | exact ar_sar _ _ (by omega) (by omega)))

end SailX86
