import SailX86.BMask
/-! # Mask registers: other widths -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local sail_simp] vex_gpr_size vex_kreg_reg vex_kreg_vvvv kreg_width_mask
theorem and8 (x : W) : x &&& 255#64 = (x.extractLsb' 0 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]; have := Nat.and_two_pow_sub_one_eq_mod x.toNat 8; simp at this ⊢; omega
def kOk (pp : BitVec 2) (w : Bool) (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == 1 && h.pp == pp && h.w == w && h.op == op && decide (h.v < 8) && bs.length == h.k + 1 && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)
set_option hygiene false in
/-- between mask registers, or from one to a general register -/
macro "k_reg" : tactic => `(tactic| (
  unfold kOk at ok
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, v8⟩, hl⟩, ok⟩ := ok
  simp only [regF, rmF] at *
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt; have hb := ((bs.getD k 0#8).extractLsb' 0 3).isLt
  rw [sem_vI] at h1; dsimp only [semRedV] at h1
  simp only [vI, Vec.kunpack, Vec.kbin, Vec.knot, Vec.kmov, Vec.kortest, Vec.kreg, Vec.zero, E.trunc, Option.some.injEq, show max 8 32 = 32 from rfl, show max 32 32 = 32 from rfl, show max 64 32 = 64 from rfl, sail_simp, seval] at h1
  subst h1
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  sail_run [p, hc.long, tm8 v v8]
  post_plain))
set_option hygiene false in
macro "k_set" : tactic => `(tactic| (refine Regs.setK (by sail_inv) hd ?_; simp only [hr.k _ v8, hr.k _ hb]))
theorem kAndw (bs h) (H : vhd bs = some h) (ok : kOk 0#2 false 0x41#8 bs h = true) : Executes bs [.avx512] (vI .kandw [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; rw [and16]
theorem kAndb (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x41#8 bs h = true) : Executes bs [.avx512] (vI .kandb [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; rw [and8]
theorem kOrw (bs h) (H : vhd bs = some h) (ok : kOk 0#2 false 0x45#8 bs h = true) : Executes bs [.avx512] (vI .korw [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; rw [and16]
theorem kXorb (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x47#8 bs h = true) : Executes bs [.avx512] (vI .kxorb [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; rw [and8]; split
  · rename_i e; rw [← e]; simp
  · rfl
theorem kXorq (bs h) (H : vhd bs = some h) (ok : kOk 0#2 true 0x47#8 bs h = true) : Executes bs [.avx512] (vI .kxorq [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; refine .trans ?_ BitVec.and_allOnes.symm; split
  · rename_i e; rw [← e]; simp
  · rfl
theorem unp (a b : W) (n : Nat) (h : 2 * n ≤ 64) : (((a.extractLsb' 0 n).setWidth 64 <<< n ||| (b.extractLsb' 0 n).setWidth 64).extractLsb' 0 (2 * n)).setWidth 64 = (a.extractLsb' 0 n ++ b.extractLsb' 0 n).setWidth 64 := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hi, Nat.zero_add]
  by_cases c : i < n
  · simp [c, show i < 2 * n by omega]
  · by_cases d : i < 2 * n <;> simp [c, d, show i - n < 64 by omega]; omega
theorem kUnpbw (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x4b#8 bs h = true) : Executes bs [.avx512] (vI .kunpckbw [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; exact unp _ _ 8 (by omega)
theorem kUnpwd (bs h) (H : vhd bs = some h) (ok : kOk 0#2 false 0x4b#8 bs h = true) : Executes bs [.avx512] (vI .kunpckwd [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; exact unp _ _ 16 (by omega)
theorem kUnpdq (bs h) (H : vhd bs = some h) (ok : kOk 0#2 true 0x4b#8 bs h = true) : Executes bs [.avx512] (vI .kunpckdq [.k (regF bs h.k).toNat, .k h.v, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; simpa only [sail_simp, BitVec.setWidth_eq] using unp _ _ 32 (by omega)
theorem kNotb (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x44#8 bs h = true) : Executes bs [.avx512] (vI .knotb [.k (regF bs h.k).toNat, .k (rmF bs h.k).toNat]) := by
  k_reg; k_set; rw [BitVec.and_assoc, BitVec.and_self, and8]
theorem kOrtestb (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x98#8 bs h = true) : Executes bs [.avx512] (vI .kortestb [.k (regF bs h.k).toNat, .k (rmF bs h.k).toNat]) := by
  k_reg
  rw [hr.k _ hd, hr.k _ hb]
  regs_vals <;> first | rfl | (rw [b_eqz, ← and8]; congr 2)
  · rw [← BitVec.and_or_distrib_right]; generalize K σ _ ||| K σ _ = y; ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi]
    cases y.getLsbD i <;> simp
  · exact BitVec.and_or_distrib_right
theorem kToRb (bs h) (H : vhd bs = some h) (ok : kOk 1#2 false 0x93#8 bs h = true) : Executes bs [.avx512] (vI .kmovb [.r (reg4 h.r (regF bs h.k)) 32, .k (rmF bs h.k).toNat]) := by
  k_reg; exact Regs.setG (by sail_inv) (reg4_lt ..) (by rw [hr.k _ hb]; simp)
theorem kToRd (bs h) (H : vhd bs = some h) (ok : kOk 3#2 false 0x93#8 bs h = true) : Executes bs [.avx512] (vI .kmovd [.r (reg4 h.r (regF bs h.k)) 32, .k (rmF bs h.k).toNat]) := by
  k_reg; exact Regs.setG (by sail_inv) (reg4_lt ..) (by rw [hr.k _ hb])
theorem kToRq (bs h) (H : vhd bs = some h) (ok : kOk 3#2 true 0x93#8 bs h = true) : Executes bs [.avx512] (vI .kmovq [.r (reg4 h.r (regF bs h.k)) 64, .k (rmF bs h.k).toNat]) := by
  k_reg; exact Regs.setG (by sail_inv) (reg4_lt ..) (by rw [hr.k _ hb])

def kRmOk (pp : BitVec 2) (w : Bool) (op : Byte) (reg : Bool) (bs : List Byte) (h : VH) : Bool :=
  h.map == 1 && h.pp == pp && h.w == w && h.op == op && (h.rm bs).isReg == reg && bs.length == (h.rm bs).fin && vexOk [.avx512] h.map h.op h.pfx (bs.getD h.k 0#8)
set_option hygiene false in
/-- between a mask register and r/m -/
macro "k_rm" : tactic => `(tactic| (
  unfold kRmOk at ok
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := ((bs.getD k 0#8).extractLsb' 3 3).isLt
  rm_cases <;> (try (cases rg; done))
  vec_sem [nb, Vec.kmov, Vec.kreg, Rm.op0, E.trunc, show max 8 32 = 32 from rfl, show max 32 32 = 32 from rfl, List.range, List.range.loop, List.map] at h1
  subst h1
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm []))
theorem kFromRb (bs h) (H : vhd bs = some h) (ok : kRmOk 1#2 false 0x92#8 true bs h = true) : Executes bs [.avx512] (vI .kmovb [.k (regF bs h.k).toNat, (h.rm bs).op0 32]) := by
  k_rm; post_plain; exact Regs.setK (by sail_inv) hd (by rw [hr.g _ (reg4_lt ..)])
theorem kFromRd (bs h) (H : vhd bs = some h) (ok : kRmOk 3#2 false 0x92#8 true bs h = true) : Executes bs [.avx512] (vI .kmovd [.k (regF bs h.k).toNat, (h.rm bs).op0 32]) := by
  k_rm; post_plain; exact Regs.setK (by sail_inv) hd (by rw [hr.g _ (reg4_lt ..), slice_zero])
theorem kLoadb (bs h) (H : vhd bs = some h) (ok : kRmOk 1#2 false 0x90#8 false bs h = true) : Executes bs [.avx512] (vI .kmovb [.k (regF bs h.k).toNat, .mem (h.rm bs).m]) := by
  k_rm; post_plain; exact Regs.setK (by sail_inv) hd (by val_simp [])
theorem kStoreb (bs h) (H : vhd bs = some h) (ok : kRmOk 1#2 false 0x91#8 false bs h = true) : Executes bs [.avx512] (vI .kmovb [.mem (h.rm bs).m, .k (regF bs h.k).toNat]) := by
  k_rm; post_store
  · exact bytes_one (by omega) (by simp only [Vec.pack, ours, if_true, hr.k _ hd]; val_simp [])
  · sail_inv
theorem kStored (bs h) (H : vhd bs = some h) (ok : kRmOk 1#2 true 0x91#8 false bs h = true) : Executes bs [.avx512] (vI .kmovd [.mem (h.rm bs).m, .k (regF bs h.k).toNat]) := by
  k_rm; post_store
  · exact bytes_one (by omega) (by simp only [Vec.pack, ours, if_true, hr.k _ hd]; val_simp [])
  · sail_inv

end SailX86
