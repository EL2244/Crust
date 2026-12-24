import SailX86.BlocksBase
import SailX86.LanesBase
import SailX86.BBmi
import SailX86.KNop
import Isa.X86.Decode.Mixed
/-! # prefetcht0, vxorpd, vpsrlvd, vblendvps, rorx on 32 bits -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem prefetch0 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x18#8 && regF bs (h.k + 1) == 1#3 &&
      !(h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) : Executes bs [] (vI .prefetcht0 [.mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, -⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  cases h1; k_pass [o]
theorem legacyMixed_ok : ∀ r ∈ legacyMixed, r.Sound := by
  rows [legacyMixed]
  hrow prefetch0 []

theorem srlv_ours32 (x y : BitVec 32) : (Op.eval .shr (x.setWidth 64) (y.setWidth 64) 0).setWidth 32 = srlv x y := by
  have e : (y.setWidth 64).toNat = y.toNat := by simp; omega
  simp only [Op.eval, srlv, e]; ext i hi; have := BitVec.getLsbD_of_ge x (y.toNat + i)
  split <;> split <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, BitVec.ofNat_eq_ofNat] <;> grind
theorem blendv32 {n : Nat} (a b m : BitVec n) : avx_blendv 32 a b m = lanes n 32 fun j => if m.getLsbD (j * 32 + 31) then b.extractLsb' (j * 32) 32 else a.extractLsb' (j * 32) 32 := by
  unfold avx_blendv
  simp only [Id.run, bind_pure_comp, map_pure, bind_pure, pure_bind]
  refine id_lanes _ (count_nat _) fun r j _ => Eq.trans ?_ (update_elem r (by omega) _ rfl rfl)
  simp only [mv_blend, access_eq, access_lsb, Int.toNat_natCast, velem_eq _ (show 0 < 32 by omega), show ((j : Int) * (32 : Nat) + (32 : Nat) - 1).toNat = j * 32 + 31 by omega]
  split <;> rfl
theorem vXorpd : vexOther[0].Sound := by
  unfold vexOther
  v_lanes [] [] using ar_or
  all_goals bin_elems [slice_slice, Nat.zero_add]
theorem vSrlvd : vexOther[1].Sound := by
  unfold vexOther
  v_lanes [Vec.shiftV, reduceCtorEq] [vex_elem] using (binop_spec .PB_Srl 32 srlv srlv_spec)
  all_goals rw [slice_lanes hj]; elems [hr]; exact srlv_ours32 ..
theorem vBlendvps : vexOther[2].Sound := by
  unfold vexOther
  v_lanes [Vec.blendV] [blendv32] using ar_or
  all_goals
    rw [slice_lanes hj]
    simp only [el_reg hr (hq _) (.inr (.inr (.inl rfl))) (show j * 32 + 32 ≤ 512 by omega), eval_mux, eval_ext, bit, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', seval]
    rw [decide_eq_true (show j * 32 + 31 < _ by omega)]
    cases (Z σ _).getLsbD (j * 32 + 31) <;> simp only [W.ofBool, decide_true, seval, if_true, if_false, Bool.true_and, Bool.false_eq_true] <;> elems [hr]
theorem ror32 {n : Nat} {y : W} {x : BitVec 32} (h : y = x.setWidth 64) (l : n < 32) :
    (if n = 0 then y else y >>> n ||| y <<< (32 - n)).extractLsb' 0 32 = x >>> n ||| x <<< (32 - (n : Int)).toNat := by
  rw [h, show (32 - (n : Int)).toNat = 32 - n by omega]
  ext i hi; have := BitVec.getLsbD_of_ge x (n + i)
  split <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> grind
attribute [local sail_simp] vex_gpr_size
theorem rorx32 (bs h) (H : vhd bs = some h) (ok : (h.map == 3 && h.pp == 3#2 && h.op == 0xf0#8 && !h.w && !h.l && h.v == 0 && bs.length == (h.rm bs).fin + 1 && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.bmi] (sI .rorx [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).op 32, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  have e (c : Byte) : (c.extractLsb' 0 5).toNat = c.toNat % 32 := by simp
  have e' (c : Byte) : decide (c.toNat % 32 < 32) = true := decide_eq_true (Nat.mod_lt _ (by decide))
  rm_cases
  all_goals
    rw [sem_sI] at h1; x86_sem [ternary, Rm.op, reg4_lt, not16, b8, Shift.value] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [f1, f2, e, e', rotr]
    post_plain
    refine Regs.setG (by sail_inv) hd ?_
    refine congrArg _ (ror32 ?_ (Nat.mod_lt _ (by decide)))
    val_simp [hr.g _ (reg4_lt ..)]
theorem vexOther_ok : ∀ r ∈ vexOther, r.Sound := by
  rows [vexOther]
  · exact vXorpd
  · exact vSrlvd
  · exact vBlendvps
  · vrow rorx32 [.bmi]

end SailX86
