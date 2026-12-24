import SailX86.PBase
/-! # vpsllvd, vpsllvq, vpsravd, vpshrdq, vpternlogq -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
def sllv (x y : BitVec k) : BitVec k := if k ≤ y.toNat then 0#k else x <<< y.toNat
theorem sllv_spec (x y : BitVec k) σ : packed_elem_op .PB_Sll x y σ = .ok (sllv x y) σ := WP.eq (by
  unfold sllv; by_cases c : k ≤ y.toNat <;> sail_run [c] <;> sail_rfl)
theorem srav_spec (x y : BitVec 32) σ : packed_elem_op .PB_Sra x y σ = .ok (x.sshiftRight y.toNat) σ := WP.eq (by
  have m : x.extractLsb' 31 1 = BitVec.ofBool x.msb := by ext i hi; obtain rfl : i = 0 := by omega
                                                          simp [← BitVec.getLsbD_eq_getElem, BitVec.msb_eq_getLsbD_last]
  by_cases c : 32 ≤ y.toNat <;> cases e : x.msb <;> rw [e] at m <;> sail_run [c, m, zopz0zKzKzK] <;> refine ⟨?_, rfl⟩ <;> ext i hi <;>
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, e, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
      show 4294967295#32 = BitVec.allOnes 32 from rfl, BitVec.getLsbD_allOnes] <;> have := BitVec.getLsbD_of_ge x (y.toNat + i) <;> grind)
theorem sllv_ours (x y : BitVec k) (h : k = 32 ∨ k = 64) : (Op.eval .shl (x.setWidth 64) (y.setWidth 64) 0).setWidth k = sllv x y := by
  have e : (y.setWidth 64).toNat = y.toNat := by rcases h with rfl | rfl <;> simp; omega
  simp only [Op.eval, sllv, e]; ext i hi; split <;> split <;> simp [← BitVec.getLsbD_eq_getElem, hi] <;> grind
theorem sllv_ours64 (x y : W) : Op.eval .shl x y 0 = sllv x y := by simpa using sllv_ours x y (.inr rfl)
theorem srav_ours (x y : BitVec 32) : (Op.eval .sar (x.signExtend 64) (y.setWidth 64) 0).setWidth 32 = x.sshiftRight y.toNat := by
  have e : (y.setWidth 64).toNat = y.toNat := by simp; omega
  simp only [Op.eval, e]
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend, BitVec.msb_eq_getLsbD_last]
  grind
theorem imm8_nat (x : Byte) : (x.setWidth 64).toNat % 256 = x.toNat := by have := x.isLt; simp; omega
theorem lane_el : Vec.lane o 64 l = Vec.el o 64 l := rfl
theorem tern_ours {n j : Nat} {a b c : E} (x y z : BitVec n) (imm : Byte) (h : j < n / 64) (ha : a.eval sym nx reg ld = x.extractLsb' (j * 64) 64) (hb : b.eval sym nx reg ld = y.extractLsb' (j * 64) 64)
    (hc : c.eval sym nx reg ld = z.extractLsb' (j * 64) 64) : ((Vec.tern imm.toNat a b c).eval sym nx reg ld).setWidth 64 = (vpternlog x y z imm).extractLsb' (j * 64) 64 := by
  ext i hi
  have t (m k) (w : W) : (ternBit m k w).getLsbD i = (m.testBit k && w.getLsbD i) := by unfold ternBit; split <;> simp [*]
  have u (p : Prop) [Decidable p] (w : W) : (if p then 0#64 else w).getLsbD i = (!decide p && w.getLsbD i) := by split <;> simp [*]
  simp only [Vec.tern, Vec.zero, ours, ha, hb, hc, Op.eval, BitVec.setWidth_eq, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, t, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat, u,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, tern_bit x y z imm (show j * 64 + i < n by omega)]
  generalize x.getLsbD _ = p; generalize y.getLsbD _ = q; generalize z.getLsbD _ = r
  revert imm p q r; decide +kernel
theorem vexSllvd (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.op == 0x47#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpsllvd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.shiftV] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [vex_elem] using [binop_spec .PB_Sll 32 sllv sllv_spec]
    post_plain
    plain_write
    rw [slice_lanes hj]; elems [hr]; exact sllv_ours _ _ (.inl rfl)
theorem vexSllvq (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w && h.op == 0x47#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpsllvq [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.shiftV] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [vex_elem] using [binop_spec .PB_Sll 64 sllv sllv_spec]
    post_plain
    plain_write
    rw [slice_lanes hj]; elems [hr]; exact sllv_ours64 ..
theorem vexSravd (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && !h.w && h.op == 0x46#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpsravd [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl]) := by
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.shiftV] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [binop_spec .PB_Sra 32 _ srav_spec]
    post_plain
    plain_write
    rw [slice_lanes hj]; elems [hr]; exact srav_ours ..
theorem evexSllvq (bs h) (H : ehd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.w && h.op == 0x47#8 && bs.length == (h.rm bs h.full).fin && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpsllvq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.shiftV] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [evex_elem] using [binop_spec .PB_Sll 64 sllv sllv_spec]
    post_plain
    masked_write
    rw [slice_lanes hj]; elems [hr]; exact sllv_ours64 ..
theorem evexShrdq (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.op == 0x73#8 && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512, .vbmi2] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512, .vbmi2] (vI .vpshrdq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, lane_el] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    rw [slice_funnel _ _ _ hj]; elems [hr]
theorem evexTernq (bs h) (H : ehd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.w && h.op == 0x25#8 && bs.length == (h.rm bs h.full).fin + 1 && evexOk [.avx512] h (bs.getD 5 0#8)) = true) :
    Executes bs [.avx512] (vI .vpternlogq [.v (h.reg bs) h.vl, .v h.v h.vl, h.op2 (h.rm bs h.full) h.vl, .imm ((bs.getD (h.rm bs h.full).fin 0#8).setWidth 64)] h.aaa (h.z == 1#1)) := by
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals
    vec_sem [hv, EH.vl, nb, imm8_nat, Vec.ternlog, Vec.bitW, ite_self] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm []
    post_plain
    masked_write
    refine tern_ours _ _ _ _ hj ?_ ?_ ?_ <;> elems [hr] <;> simp only [Z]

end SailX86
