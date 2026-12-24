import SailX86.PPerm
import SailX86.MvDqu
import SailX86.ArVal
/-! # Forms of Go's assembler and of its AVX2 code -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
theorem vexUnpcklq (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6c#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpcklqdq [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.unpack] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_unpack _ _ (by decide) (by decide) hj]
    by_cases c : j % 2 = 0 <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]
theorem vexUnpckhq (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6d#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpckhqdq [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.unpack] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_unpack _ _ (by decide) (by decide) hj]
    by_cases c : j % 2 = 0 <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]
theorem evexDqa64Back (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x7f#8 && h.w == true && h.v == 0 && h.bc == false && (h.rm bs h.full).isReg == true && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovdqa64 [h.op2 (h.rm bs h.full) h.vl, .v (h.reg bs) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    vec_sem [EH.vl, nb, reg4_lt, Vec.move, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    elems [hr]
theorem gm_gt (x y : W) : 0#64 - Op.eval .lts y x 0 = cmp_gt x y := by
  have e : is_gt x y = if y.toInt < x.toInt then 1#1 else 0#1 := by
    simp only [is_gt, access_eq, sign_extend, Sail.BitVec.signExtend, Sail.BitVec.length, bit_ite]
    have := x.isLt; have := y.isLt
    show (if (y.signExtend 65 - x.signExtend 65).toNat / 2 ^ 64 % 2 = 1 then _ else _) = _
    simp only [BitVec.toNat_sub, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    congr 1; apply propext; split <;> split <;> split <;> split <;> simp at * <;> omega
  simp only [cmp_gt, e, Op.eval, W.ofBool]
  by_cases c : y.toInt < x.toInt <;> simp only [c, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] <;> simp only [sign_extend, Sail.BitVec.signExtend, ar_sext1, Sail.BitVec.length] <;> decide
theorem gm_gt' (x y : W) : 0 - Op.eval .lts (y.signExtend 64) (x.signExtend 64) 0 = cmp_gt x y := by rw [BitVec.signExtend_eq, BitVec.signExtend_eq]; exact gm_gt x y
theorem gm_gt_same (x : W) : 0#64 = cmp_gt x x := by rw [← gm_gt]; simp [Op.eval, W.ofBool]
theorem gm_e (x y : W) (σ) : packed_elem_op .PB_CmpGt x y σ = .ok (cmp_gt x y) σ := WP.eq (by sail_run; sail_rfl)
theorem vCmpGtq (bs h) (H : vhd bs = some h) (ok : vexOkBin 2 0x37#8 bs h = true) : Executes bs [] (vI .vpcmpgtq (vexOps bs h)) := by
  vex_bin (binop_spec _ 64 _ gm_e)
  all_goals val_elems gm_gt' gm_gt_same

end SailX86
