import SailArm.Mem
/-! # Hints, barriers, DIT -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 1000000
variable {T : Setup}

@[sail_spec] theorem barrier_spec {α : Type} {a : α} : (Armv9.ConcurrencyInterfaceV1.sail_barrier a : SailM Unit) σ = .ok () σ := rfl
set_option hygiene false in
macro "open_nop" : tactic => `(tactic| (
  open_body
  simp [A64.sem] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  ours_simp))

theorem hintNop (op2 : BitVec 3) (CRm : BitVec 4) (ok : (op2 == 0#3 && CRm == 0#4) = true) : Body (decode_hint_aarch64_instrs_system_hints op2 CRm) [] .nop none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨rfl, rfl⟩ := ok
  open_nop
  sail_run; post_plain; exact hr
theorem bti (op2 : BitVec 3) (CRm : BitVec 4) (ok : (op2 == 2#3 && CRm == 4#4) = true) : Body (decode_bti_aarch64_instrs_system_hints op2 CRm) [] .nop none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨rfl, rfl⟩ := ok
  open_nop
  sail_run; post_plain; sail_inv
theorem dsb (opc : BitVec 2) (CRm : BitVec 4) (ok : (CRm == 7#4) = true) : Body (decode_dsb_aarch64_instrs_system_barriers_dsb opc CRm) [] (.barrier .dsb) none := by
  cases eq_of_beq ok
  open_nop
  sail_run! [hc.tme, hc.el] <;> post_plain <;> sail_inv
theorem isb (opc : BitVec 2) (CRm : BitVec 4) (_ : true = true) : Body (decode_isb_aarch64_instrs_system_barriers_isb opc CRm) [] (.barrier .isb) none := by
  open_nop
  sail_run! [hc.el] <;> post_plain <;> sail_inv
theorem sb (opc : BitVec 2) (CRm : BitVec 4) (_ : true = true) : Body (decode_sb_aarch64_instrs_system_barriers_sb opc CRm) [.sb] (.barrier .sb) none := by
  open_nop
  have f : feat σ .FEAT_SB = true := F .sb (.head _)
  sail_run [f]; post_plain; sail_inv

@[sail_simp] theorem feat_next : feat (set σ BTypeNext v) = feat σ := feat_set _ _ _ (by decide +kernel)
@[sail_simp] theorem inHost_next : inHost (set σ BTypeNext v) = inHost σ := inHost_set _ _ _ (by decide +kernel)
theorem btc_spec (M : Mid T s σ) (f : feat σ .FEAT_BTI = true) (q : ∀ v, (get σ BTypeNext = 0#2 → v = 0#2) → Q () (set σ BTypeNext v)) : WP (BranchTargetCheck ()) σ Q F := by
  have h := M.sys.toCfg; have t := h.toTotal
  have q0 := q _ id; rw [set_get t] at q0
  cases g : T.guarded
  · sail_run! [f, M.guard g] <;> first | exact q0 | exact q _ fun _ => rfl
  · sail_run! [f, M.btype ⟨g, f⟩] <;> first | exact q0 | exact q _ fun _ => rfl
theorem sysAccess_spec (M : Mid T s σ) (q : ∀ v, (get σ BTypeNext = 0#2 → v = 0#2) → Q () (set σ BTypeNext v)) : WP (AArch64_CheckSystemAccess a b c d e f g) σ Q F := by
  have h := M.sys.toCfg; have t := h.toTotal
  have q0 := q _ id; rw [set_get t] at q0
  cases f : feat σ .FEAT_BTI
  · sail_run! [h.tme, f] <;> exact q0
  · sail_run! [h.tme, f] using [btc_spec M f] <;> exact q _ ‹_›
theorem dit_imm : ∀ c : BitVec 4, c.toNat < 2 → BitVec.ofNat 64 c.toNat = (c.extractLsb' 0 1).setWidth 64 := by decide
theorem msrImm (op2 : BitVec 3) (CRm : BitVec 4) (op1 : BitVec 3) (ok : (op2 == 2#3 && op1 == 3#3) = true) :
    Body (decode_msr_imm_aarch64_instrs_system_register_cpsr op2 CRm op1) [.dit] (.msrImm .dit CRm.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨rfl, rfl⟩ := ok
  open_nop
  have f : feat σ .FEAT_DIT = true := F .dit (.head _)
  sail_run [f, hc.el] using [sysAccess_spec M] until [execute_aarch64_instrs_system_register_cpsr]
  sail_run; post_plain
  exact (hr.set (by decide +kernel)).setDit (dit_imm CRm ‹_›) (by simp only [sail_simp]) (by simp only [sail_simp]) (by simp only [sail_simp]) (by simp only [sail_simp])

theorem noPac_sctlr (h : Need.holds T σ .noPac) (f : feat σ .FEAT_PAuth = true) :
    if inHost σ then _get_SCTLR_EL2_Type_EnIA (get σ SCTLR_EL2) = 0#1 else _get_SCTLR_EL1_Type_EnIA (get σ SCTLR_EL1) = 0#1 := by
  have := h.resolve_left (by simp [f]); unfold sctlr at this; split <;> simp_all <;> exact this
theorem addPac_spec (h : Cfg σ) (n : Need.holds T σ .noPac) (f : feat σ .FEAT_PAuth = true) : AddPACIA x y σ = .ok x σ := WP.eq (by
  have a := noPac_sctlr n f
  cases e : inHost σ <;> simp only [e, sail_simp] at a <;> sail_run! [h.el, e, a] <;> sail_rfl)
theorem auth_spec (h : Cfg σ) (n : Need.holds T σ .noPac) (f : feat σ .FEAT_PAuth = true) : AuthIA x y c σ = .ok x σ := WP.eq (by
  have a := noPac_sctlr n f
  cases e : inHost σ <;> simp only [e, sail_simp] at a <;> sail_run! [h.el, e, a] <;> sail_rfl)
theorem Regs.keepX {n : Nat} (R : Regs reg σ) (h : n < 31) : Regs reg (SailArm.setX σ n (X σ n)) := by
  have := R.setXn h (R.x n h); rwa [show upd reg (xLoc n) (reg (xLoc n)) = reg by funext l; unfold upd; split <;> simp_all] at this
theorem autiasp (op2 : BitVec 3) (CRm : BitVec 4) (ok : (op2 == 5#3 && CRm == 3#4) = true) : Body (decode_autia_aarch64_instrs_integer_pac_autia_hint op2 CRm) [.noPac] .nop none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨rfl, rfl⟩ := ok
  open_nop
  have n := F .noPac (.head _)
  cases f : feat σ .FEAT_PAuth
  · sail_run [f]; post_plain; exact hr
  · sail_run [f] using [auth_spec hc n f, xread_spec (n := 30), xset_spec (n := 30)]; post_plain; simpa using hr.keepX (n := 30) (by omega)
theorem paciasp : Body (decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4) [.noPac] .nop none := by
  open_nop
  have n := F .noPac (.head _)
  have k (ρ) (c : Cfg ρ) (s : Same T σ ρ) (f : feat σ .FEAT_PAuth = true) x y : AddPACIA x y ρ = .ok x ρ :=
    addPac_spec c (Need.of_same s n) (by unfold feat at *; rwa [s.regs _ (by decide +kernel)])
  have fs (b) : feat (set σ BTypeCompatible b) = feat σ := feat_set _ _ _ (by decide +kernel)
  have r1 (b) : Regs s.reg (setX (set σ BTypeCompatible b) 30 (X σ 30)) := by simpa only [sail_simp] using (hr.set (r := BTypeCompatible) (val := b) (by decide +kernel)).keepX (n := 30) (by omega)
  have r2 := hr.keepX (n := 30) (by omega)
  cases f : feat σ .FEAT_PAuth <;> sail_run! [f, fs] using [k, xread_spec (n := 30), xset_spec (n := 30)] <;> post_plain <;>
    first | exact r1 _ | exact r2 | sail_inv

end SailArm
