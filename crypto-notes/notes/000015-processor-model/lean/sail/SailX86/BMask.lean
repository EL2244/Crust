import SailX86.BBmi
/-! # Mask registers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
attribute [local sail_simp] vex_gpr_size vex_kreg_reg vex_kreg_vvvv kreg_width_mask
theorem and16 (x : W) : x &&& 65535#64 = (x.extractLsb' 0 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]; have := Nat.and_two_pow_sub_one_eq_mod x.toNat 16; simp at this ⊢; omega
theorem tm8 (v : Nat) (h : v < 8) : ((v : Int).tmod 8).toNat = v := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
set_option hygiene false in
macro "k_sem" : tactic => `(tactic| (rw [sem_vI] at h1; dsimp only [semRedV] at h1; simp only [vI, Vec.kbin, Vec.knot, Vec.kmov, Vec.kortest, Vec.kreg, Vec.zero, Vec.ones, Vec.load, Vec.memOf, E.trunc, Option.map_some,
  Option.some.injEq, show max 16 32 = 32 from rfl, show max 64 32 = 64 from rfl, sail_simp, seval] at h1; subst h1))
theorem kLogic (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && !h.w && (h.op == 0x46#8 || h.op == 0x47#8) && decide (h.v < 8) && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI (if h.op = 0x46#8 then .kxnorw else .kxorw) [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o⟩, v8⟩, hl⟩, ok⟩ := ok
  simp only [regF, rmF, Bool.or_eq_true, beq_iff_eq] at *
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt; have hb := ((bs.getD k 0#8).extractLsb' 0 3).isLt
  rcases o with rfl | rfl
  all_goals
    simp only [seval, if_true, if_false] at h1; k_sem
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    sail_run [p, hc.long, tm8 v v8]
    post_plain
    refine Regs.setK (by sail_inv) hd ?_
    rw [and16, hr.k _ v8, hr.k _ hb]; split
    · rename_i e; rw [← e]; simp
    · rfl
theorem kNot (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && !h.w && h.op == 0x44#8 && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI .knotw [.k (regF bs h.k).toNat, .k (rmF bs h.k).toNat]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [regF, rmF] at *
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt; have hb := ((bs.getD k 0#8).extractLsb' 0 3).isLt
  k_sem
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  sail_run [p, hc.long]
  post_plain
  refine Regs.setK (by sail_inv) hd ?_
  rw [BitVec.and_assoc, BitVec.and_self, and16, hr.k _ hb]
theorem kOrtest (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && !h.w && h.op == 0x98#8 && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI .kortestw [.k (regF bs h.k).toNat, .k (rmF bs h.k).toNat]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [regF, rmF] at *
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt; have hb := ((bs.getD k 0#8).extractLsb' 0 3).isLt
  k_sem
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  sail_run [p, hc.long]
  post_plain
  rw [hr.k _ hd, hr.k _ hb]
  regs_vals <;> first | rfl | (rw [b_eqz, ← and16]; congr 2)
  · rw [← BitVec.and_or_distrib_right]; generalize K σ _ ||| K σ _ = y; ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi]
    cases y.getLsbD i <;> simp
  · exact BitVec.and_or_distrib_right
/-- kmovw and kmovq from a general register -/
theorem kFromR (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && (h.pp == 0#2 && !h.w || h.pp == 3#2 && h.w) && h.op == 0x92#8 && (h.rm bs).isReg && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI (if h.w then .kmovq else .kmovw) [.k (regF bs h.k).toNat, .r (h.rm bs).n h.os]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, o⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.os, regF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at *
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Bool.false_eq_true, if_true, if_false] at h1; k_sem
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    sail_run [p, hc.long, md]
    post_plain
    exact Regs.setK (by sail_inv) hd (by rw [hr.g _ (reg4_lt ..)])
theorem kToR (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && !h.w && h.op == 0x93#8 && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI .kmovw [.r (reg4 h.r (regF bs h.k)) 32, .k (rmF bs h.k).toNat]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [regF, rmF] at *
  open_exec
  have hb := ((bs.getD k 0#8).extractLsb' 0 3).isLt
  k_sem
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  sail_run [p, hc.long]
  post_plain
  exact Regs.setG (by sail_inv) (reg4_lt ..) (by rw [hr.k _ hb]; simp)
theorem kLoad (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0x90#8 && !(h.rm bs).isReg && bs.length == (h.rm bs).fin && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.avx512] (vI (if h.w then .kmovq else .kmovw) [.k (regF bs h.k).toNat, .mem (h.rm bs).m]) := by
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  obtain ⟨isReg, n, m, fin⟩ := R
  obtain rfl : isReg = false := rg
  obtain ⟨md, kf, nb⟩ := rmo_mem hR
  open_exec
  dsimp only at hl L h1 fi A ⊢
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt
  cases w
  all_goals
    simp only [Bool.false_eq_true, if_true, if_false] at h1
    rw [sem_vI] at h1; dsimp only [semRedV] at h1; simp only [vI, Vec.kmov, Vec.load, Vec.memOf, nb, Option.map_some, Option.some.injEq, sail_simp, seval] at h1; subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm []
    post_plain
    exact Regs.setK (by sail_inv) hd (by val_simp [])

end SailX86
