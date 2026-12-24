import SailX86.MasksVal
/-! # Sign bits to a general register; andn and bzhi of 32 bits -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local sail_simp] vex_gpr_size
theorem app_bit (x : BitVec n) (y : BitVec m) (i : Nat) : @BitVec.getLsbD (no_index (n + m)) (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) i = if i < m then y.getLsbD i else x.getLsbD (i - m) := BitVec.getLsbD_append
theorem msk_high (x : BitVec n) (i : Nat) (h : n ≤ i) : ((x.setWidth 32).setWidth 64).getLsbD i = false := by simp [BitVec.getLsbD_of_ge x i h]
def mskOk (pp : BitVec 2) (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == 1 && h.pp == pp && h.op == op && h.v == 0 && (h.rm bs).isReg && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)
set_option hygiene false in
macro "vex_msk" : tactic => `(tactic| (
  unfold mskOk at ok
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  rm_cases <;> (try (cases rg; done)) <;> cases vl
  all_goals
    vec_sem [Vec.signBits, reg4_lt] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    sail_run [p, hc.long, md, xrm_reg]
    post_plain
    refine Regs.setG (by sail_inv) (reg4_lt ..) ?_
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem]
    rw [bits_bit _ (by decide)]))
theorem vMovmskps (bs h) (H : vhd bs = some h) (ok : mskOk 0#2 0x50#8 bs h = true) : Executes bs [] (vI .vmovmskps [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).vop h.vl]) := by
  vex_msk
  all_goals
    by_cases c : i < 8
    · elems [hr]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [app_bit, -BitVec.getLsbD_eq_getElem]
    · rw [decide_eq_false (by omega), msk_high _ _ (by omega)]; rfl
theorem vMovmskb (bs h) (H : vhd bs = some h) (ok : mskOk 1#2 0xd7#8 bs h = true) : Executes bs [] (vI .vpmovmskb [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).vop h.vl]) := by
  vex_msk
  all_goals
    by_cases c : i < 32
    · elems [hr]
      generalize Z σ _ = z
      have : i ∈ List.range 32 := List.mem_range.2 c
      simp only [List.range, List.range.loop, List.mem_cons, List.not_mem_nil, or_false] at this
      repeat' rcases this with rfl | this
      all_goals simp [getLsbD_update, -BitVec.getLsbD_eq_getElem]
    · rw [decide_eq_false (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt c)]; simp
def bmiOk (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == 2 && h.pp == 0#2 && h.op == op && !h.w && !h.l && (h.rm bs).isReg && bs.length == (h.rm bs).fin && vexOk [.bmi] h.map h.op h.pfx (bs.getD h.k 0#8)
set_option hygiene false in
macro "bmi32" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfold bmiOk at ok
  vex_open
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rg⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  obtain ⟨f1, f2⟩ := F .bmi (.head _)
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> (try (cases rg; done))
  rw [sem_sI] at h1; x86_sem [ternary, Rm.op, reg4_lt, not16, hv, logicFlags, zs] at h1
  subst h1
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm [f1, f2, tm16 v hv, $ls,*]
  post_plain
  try ours_simp [hr.g]
  regs_vals))
theorem andn_low (x y : BitVec 32) : (~~~x.setWidth 64 &&& y.setWidth 64).setWidth 32 = ~~~x &&& y := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega]
theorem msk_low8 (y : W) : ((y.setWidth 32).setWidth 64).setWidth 8 = y.setWidth 8 := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega, show i < 32 by omega]
theorem bz_low (a : BitVec 32) (c : Byte) : (a.setWidth 64 &&& (Op.eval .shl 1#64 (c.setWidth 64) 0#64 - 1#64)).setWidth 32 =
    (a <<< (32 - ((min c.toNat 32 : Nat) : Int)).toNat) >>> (32 - ((min c.toNat 32 : Nat) : Int)).toNat := by
  have : ∀ c : Byte, (Op.eval .shl 1#64 (c.setWidth 64) 0#64 - 1#64).setWidth 32 = BitVec.allOnes 32 >>> (32 - min c.toNat 32) := by decide +kernel
  rw [BitVec.setWidth_and, this, wn32, show (32 - ((min c.toNat 32 : Nat) : Int)).toNat = 32 - min c.toNat 32 by omega]
  generalize hm : 32 - min c.toNat 32 = m
  ext i hi; by_cases e : m + i < 32 <;> simp [← BitVec.getLsbD_eq_getElem, e, -BitVec.reduceAllOnes]
theorem andn32 (bs h) (H : vhd bs = some h) (ok : bmiOk 0xf2#8 bs h = true) : Executes bs [.bmi] (sI .andn [.r (reg4 h.r (regF bs h.k)) 32, .r h.v 32, (h.rm bs).op 32]) := by
  bmi32 []
  all_goals b_vals [andn_low]
theorem bz32 : ∀ c : Byte, (min_u (to_bits (l := 9) c.toNat) 32#9).toNat = min c.toNat 32 ∧ (is_ge_u (to_bits (l := 9) c.toNat) 32#9).setWidth 64 = Op.eval .ltu 31#64 (c.setWidth 64) 0 := by decide +kernel
theorem bzhi32 (bs h) (H : vhd bs = some h) (ok : bmiOk 0xf5#8 bs h = true) : Executes bs [.bmi] (sI .bzhi [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).op 32, .r h.v 32]) := by
  bmi32 [fun c => (bz32 c).1]
  all_goals ((try simp only [fun c => (bz32 c).2]); b_vals [msk_low8, bz_low])

end SailX86
