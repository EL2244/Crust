import SailX86.MvBase
/-! # vmovq, vmovd -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
/-- vmovq into a vector register, from a general register or memory -/
theorem vexQFrom (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6e#8 && h.w == true && h.l == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovq [.v (reg4 h.r (regF bs h.k)) 128, (h.rm bs).op0 64]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    (try simp only [mv_all (k := 64) (nm := 8) rfl (by omega) (by omega) (by omega)])
    refine mv_low (by sail_inv) (by first | omega | exact reg5_lt .. | exact reg4_lt32 ..) ?_
    simp (disch := omega) only [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..), slice_zero, mv_twice, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, seval]
theorem vexDFrom (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6e#8 && h.w == false && h.l == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovd [.v (reg4 h.r (regF bs h.k)) 128, (h.rm bs).op0 32]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    (try simp only [mv_all (k := 64) (nm := 8) rfl (by omega) (by omega) (by omega)])
    refine mv_low (by sail_inv) (by first | omega | exact reg5_lt .. | exact reg4_lt32 ..) ?_
    simp (disch := omega) only [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..), slice_zero, mv_twice, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, seval]
theorem vexQTo (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x7e#8 && h.w == true && h.l == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovq [(h.rm bs).op0 64, .v (reg4 h.r (regF bs h.k)) 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, List.range, List.range.loop, List.map] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [ours, mv_z0 hr (reg4_lt32 ..)])
    | post_store
      · exact bytes_one (by omega) (by val_simp [ours, Vec.pack, mv_z0 hr (reg4_lt32 ..)])
      · sail_inv
theorem vexDTo (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x7e#8 && h.w == false && h.l == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovd [(h.rm bs).op0 32, .v (reg4 h.r (regF bs h.k)) 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, List.range, List.range.loop, List.map] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [ours, mv_z0 hr (reg4_lt32 ..)])
    | post_store
      · exact bytes_one (by omega) (by val_simp [ours, Vec.pack, mv_z0 hr (reg4_lt32 ..)])
      · sail_inv
theorem vexQLoad (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 2#2 && h.op == 0x7e#8 && h.l == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovq [.v (reg4 h.r (regF bs h.k)) 128, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    (try simp only [mv_all (k := 64) (nm := 8) rfl (by omega) (by omega) (by omega)])
    refine mv_low (by sail_inv) (by first | omega | exact reg5_lt .. | exact reg4_lt32 ..) ?_
    simp (disch := omega) only [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..), slice_zero, mv_twice, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, seval]
theorem vexQStore (bs h) (H : vhd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0xd6#8 && h.l == false && h.v == 0 && (h.rm bs).isReg == false && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vmovq [(h.rm bs).vop 128, .v (reg4 h.r (regF bs h.k)) 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done))
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, List.range, List.range.loop, List.map] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [ours, mv_z0 hr (reg4_lt32 ..)])
    | post_store
      · exact bytes_one (by omega) (by val_simp [ours, Vec.pack, mv_z0 hr (reg4_lt32 ..)])
      · sail_inv
theorem evexQFrom (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6e#8 && h.w == true && h.v == 0 && h.bc == false && h.ll == 0 && h.aaa == 0 && h.z == 0#1 && bs.length == (h.rm bs 8).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovq [.v (h.reg bs) 128, (h.rm bs 8).op0 64]) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rm_cases <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    (try simp only [mv_all (k := 64) (nm := 8) rfl (by omega) (by omega) (by omega)])
    refine mv_low (by sail_inv) (by first | omega | exact reg5_lt .. | exact reg4_lt32 ..) ?_
    simp (disch := omega) only [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..), slice_zero, mv_twice, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, seval]
theorem evexQTo (bs h) (H : ehd bs = some h)
    (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x7e#8 && h.w == true && h.v == 0 && h.bc == false && h.ll == 0 && h.aaa == 0 && h.z == 0#1 && bs.length == (h.rm bs 8).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vmovq [(h.rm bs 8).op0 64, .v (h.reg bs) 128]) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rm_cases <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, mv_max, Vec.movScalar, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, List.range, List.range.loop, List.map] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [ours, mv_z0 hr (reg5_lt ..)])
    | post_store
      · exact bytes_one (by omega) (by val_simp [ours, Vec.pack, mv_z0 hr (reg5_lt ..)])
      · sail_inv

end SailX86
