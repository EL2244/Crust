import SailX86.MvQ
/-! # Broadcasts -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem scalarReg (n : Nat) (σ : St) (h : Total σ) : decode_scalar_src (eb := 64) (.XRM_reg n) σ = .ok ((Z σ n).setWidth 64) σ := WP.eq (by sail_run; exact ⟨by unfold Z; exact slice_zero _, rfl⟩)
theorem vexBcastB (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x79#8 && h.w == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpbroadcastw [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..)]
theorem vexBcastD (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x58#8 && h.w == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpbroadcastd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..)]
theorem vexBcastQ (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x59#8 && h.w == false && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpbroadcastq [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [nb, reg4_lt, mv_max, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, ite_self] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg4_lt32 ..)]
theorem evexBcastQ (bs h) (H : ehd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x59#8 && h.w == true && h.v == 0 && h.bc == false && bs.length == (h.rm bs 8).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpbroadcastq [.v (h.reg bs) h.vl, h.op2 (h.rm bs 8) 128] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, mv_max, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, ite_self] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm [] using [scalarReg]
    post_plain
    masked_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg5_lt ..)]
theorem evexBcastR (bs h) (H : ehd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x7c#8 && h.w == true && h.v == 0 && h.bc == false && (h.rm bs 8).isReg == true && bs.length == (h.rm bs 8).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpbroadcastq [.v (h.reg bs) h.vl, (h.rm bs 8).op0 64] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, mv_max, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc, and_self, true_and, and_true, ite_self] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, hr.g _ (reg4_lt ..), mv_z0 hr (reg5_lt ..)]
theorem vexBcast128 (bs h) (H : vhd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x5a#8 && h.w == false && h.l == true && h.v == 0 && (h.rm bs).isReg == false && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vbroadcasti128 [.v (reg4 h.r (regF bs h.k)) 256, (h.rm bs).vop 128]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases hreg; done))
  all_goals
    skip
    vec_sem [nb, reg4_lt, Vec.broadcastBlock] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    plain_write
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (elems [hr]; simp (disch := omega) only [sail_simp, seval])
theorem evexBcast64x2_1 (bs h) (H : ehd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x5a#8 && h.w == true && h.v == 0 && h.bc == false && h.ll == 1 && (h.rm bs 16).isReg == false && bs.length == (h.rm bs 16).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vbroadcasti64x2 [.v (h.reg bs) h.vl, h.op2 (h.rm bs 16) 128] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.broadcastBlock] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (elems [hr]; simp (disch := omega) only [sail_simp, seval])
theorem evexBcast64x2_2 (bs h) (H : ehd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x5a#8 && h.w == true && h.v == 0 && h.bc == false && h.ll == 2 && (h.rm bs 16).isReg == false && bs.length == (h.rm bs 16).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vbroadcasti64x2 [.v (h.reg bs) h.vl, h.op2 (h.rm bs 16) 128] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [EH.vl, nb, reg4_lt, Vec.broadcastBlock] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (elems [hr]; simp (disch := omega) only [sail_simp, seval])

end SailX86
