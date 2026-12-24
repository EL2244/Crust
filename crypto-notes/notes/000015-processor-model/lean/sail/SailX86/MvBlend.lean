import SailX86.MvBase
/-! # vpblendd, vpblendvb, vpblendmq -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
theorem mv_blend (a b : BitVec n) (s : BitVec 1) : blend a b s = if s = 1#1 then b else a := by
  rcases bv1 s with rfl | rfl <;> ext i hi <;> simp [blend, sign_extend, Sail.BitVec.signExtend, compl_eq, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, Sail.BitVec.length, hi]
theorem blendImm (n : Nat) (a b : BitVec n) (imm : Byte) (σ) (hn : n ≤ 256) :
    avx_blend_imm 32 a b imm σ = .ok (lanes n 32 fun j => if imm.getLsbD j then b.extractLsb' (j * 32) 32 else a.extractLsb' (j * 32) 32) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := 32) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run
  refine ⟨congrArg _ (Eq.trans ?_ (update_elem r (by omega) _ rfl rfl)), rfl⟩
  simp only [mv_blend, access_lsb]
  split <;> exact congrArg _ (wide_slice _ (by omega)).symm
theorem blendv_eq {n : Nat} (a b m : BitVec n) : avx_blendv 8 a b m = lanes n 8 fun j => if m.getLsbD (j * 8 + 7) then b.extractLsb' (j * 8) 8 else a.extractLsb' (j * 8) 8 := by
  unfold avx_blendv
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => Eq.trans ?_ (update_elem r (by omega) _ rfl rfl)
  simp only [mv_blend, access_eq, access_lsb, Int.toNat_natCast, velem_eq _ (show 0 < 8 by omega), show ((j : Int) * (8 : Nat) + (8 : Nat) - 1).toNat = j * 8 + 7 by omega]
  split <;> rfl
theorem mv_bit (x : Byte) (j : Nat) : ((x.setWidth 64).toNat % 256).testBit j = x.getLsbD j := by simp [BitVec.getLsbD, Nat.mod_eq_of_lt x.isLt]
theorem vexBlendD (bs h) (H : vhd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x02#8 && h.w == false && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpblendd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, (.imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64))]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    skip
    vec_sem [show v < 32 by omega, nb, reg4_lt, Vec.blendI, mv_bit] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [blendImm]
    post_plain
    plain_write
    rw [slice_lanes hj, Nat.mod_eq_of_lt (show j < 8 by omega)]
    split <;> elems [hr]
theorem vexBlendVb (bs h) (H : vhd bs = some h)
    (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x4c#8 && h.w == false && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpblendvb [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .v ((bs.getD (h.rm bs).fin 0#8).extractLsb' 4 4).toNat h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    have hq (y : BitVec 4) : y.toNat < 32 := Nat.lt_trans y.isLt (by decide)
    vec_sem [show v < 32 by omega, nb, reg4_lt, Vec.blendV, hq] at h1
    subst h1
    open_access
    skip
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [blendv_eq]
    post_plain
    plain_write
    rw [slice_lanes hj]
    simp only [el_reg hr (hq _) (.inl rfl) (show j * 8 + 8 ≤ 512 by omega), eval_mux, eval_ext, bit, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', seval, show j * 8 + 7 < 128 ∨ j * 8 + 7 < 256 → True from fun _ => trivial]
    rw [decide_eq_true (show j * 8 + 7 < _ by omega)]
    cases (Z σ _).getLsbD (j * 8 + 7) <;> simp only [W.ofBool, decide_true, seval, if_true, if_false, Bool.true_and, Bool.false_eq_true] <;> elems [hr]
theorem evexBlendMq (bs h) (H : ehd bs = some h)
    (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0x64#8 && h.w == true && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpblendmq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> cases bc <;> (try with_reducible exact absurd md (evex_bc ok)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR)
  all_goals
    skip
    vec_sem [hv, EH.vl, nb, reg4_lt, Vec.blendM] at h1
    subst h1
    open_access
    skip
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    dsimp only
    apply Regs.vec (hd := reg5_lt ..)
    case hz => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
    case R => sail_inv
    case hn => simp [isVl]
    case hk => simp [isEsize]
    case hc => rfl
    intro j hj
    rw [mask_eq' (k := 64) rfl (by omega) (by omega), slice_lanes hj]
    simp only [set_Z, kmask_set, Vec.kbit, Vec.zero, eval_ite, eval_mux, eval_ext, eval_reg, eval_c, hr.k _ ha8, bit, kmask, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    elems [hr]
    by_cases c0 : aaa = 0 <;> simp only [c0, if_true, if_false, BitVec.getLsbD_allOnes, show j < 64 by omega, decide_true]
    cases (K σ aaa).getLsbD j <;> rfl

end SailX86
