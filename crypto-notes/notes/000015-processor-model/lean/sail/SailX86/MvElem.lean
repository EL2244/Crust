import SailX86.MvQ
/-! # vpextrq, vpinsrq, vinserti128 -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem mv_imm2 (x : Byte) : (x.setWidth 64).toNat % 2 = (x.extractLsb' 0 1).toNat := by simp
theorem mv_velem (x : BitVec n) (i : BitVec 1) : velem_bits 64 x i = x.extractLsb' (i.toNat * 64) 64 := velem_eq x (by omega)
theorem vexExtrQ (bs h) (H : vhd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x16#8 && h.w == true && h.l == false && h.v == 0 && (h.rm bs).isReg == true && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpextrq [(h.rm bs).op0 64, .v (reg4 h.r (regF bs h.k)) 128, (.imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64))]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done)) <;> rcases bv1 ((bs.getD (k + 1) 0#8).extractLsb' 0 1) with i0 | i0
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.extractElem, Rm.op0, mv_imm2, i0, true_or, and_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [i0, mv_velem]
    post_plain
    refine Regs.setG (by sail_inv) (reg4_lt ..) ?_
    elems [hr]
    unfold Z; rfl
theorem evexExtrQ (bs h) (H : ehd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x16#8 && h.w == true && h.v == 0 && h.bc == false && h.ll == 0 && h.aaa == 0 && h.z == 0#1 && (h.rm bs 8).isReg == true && bs.length == (h.rm bs 8).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpextrq [(h.rm bs 8).op0 64, .v (h.reg bs) 128, (.imm ((bs.getD (h.rm bs 8).fin 0#8).setWidth 64))]) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR) <;> rcases bv1 ((bs.getD 6 0#8).extractLsb' 0 1) with i0 | i0
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.extractElem, Rm.op0, mv_imm2, i0, true_or, and_self] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm [i0]
    post_plain
    refine Regs.setG (by sail_inv) (reg4_lt ..) ?_
    elems [hr]
theorem vexInsrQ (bs h) (H : vhd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x22#8 && h.w == true && h.l == false && (h.rm bs).isReg == true && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpinsrq [.v (reg4 h.r (regF bs h.k)) 128, .v h.v 128, (h.rm bs).op0 64, (.imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64))]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done)) <;> rcases bv1 ((bs.getD (k + 1) 0#8).extractLsb' 0 1) with i0 | i0
  all_goals
    skip
    vec_sem [show v < 32 by omega, nb, reg4_lt, mv_max, Vec.insertElem, Vec.scalar, Rm.op0, E.trunc, mv_imm2, i0, and_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [i0]
    post_plain
    plain_write
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp only [seval, if_true, if_false] <;> elems [hr] <;> simp (disch := omega) only [sail_simp, seval, hr.g _ (reg4_lt ..)]
theorem vexInsert128 (bs h) (H : vhd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x38#8 && h.w == false && h.l == true && (h.rm bs).isReg == true && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vinserti128 [.v (reg4 h.r (regF bs h.k)) 256, .v h.v 256, (h.rm bs).vop 128, (.imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64))]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done)) <;> rcases bv1 ((bs.getD (k + 1) 0#8).extractLsb' 0 1) with i0 | i0
  all_goals
    skip
    vec_sem [show v < 32 by omega, nb, reg4_lt, Vec.insertBlock, Vec.bitW, Vec.isBcast, Option.any_none, mv_imm2, i0, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [i0]
    post_plain
    plain_write
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp only [seval, if_true, if_false] <;> elems [hr] <;> simp (disch := omega) only [sail_simp, seval]

end SailX86
