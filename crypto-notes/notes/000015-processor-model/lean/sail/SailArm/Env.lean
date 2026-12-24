import SailArm.State
import SailArm.Tactic
import Armv9.Interrupts
/-! # What Sail's questions about the system answer under the settings -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option allowUnsafeReducibility true in
attribute [irreducible] set get setX setZ setP store load X V P
attribute [sail_simp] EL0 EL1 EL2 EL3 HaveEL HaveAArch32EL HaveAArch32 HighestEL Mk_SCRType Mk_SCTLRType Zeros Bit

theorem one_ne_zero1 (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by revert x; decide

@[sail_spec] theorem feat_spec (h : Total σ) : IsFeatureImplemented f σ = .ok (feat σ f) σ := WP.eq (by sail_run; sail_rfl)
@[sail_spec] theorem aa64_spec (h : Cfg σ) : HaveAArch64 () σ = .ok true σ := WP.eq (by sail_run [h.aa64]; sail_rfl)
@[sail_spec] theorem using32_spec (h : Cfg σ) : UsingAArch32 () σ = .ok false σ := WP.eq (by sail_run [h.nRW]; sail_rfl)
theorem ns' (h : Cfg σ) : _get_SCRType_NS (get σ SCR_EL3) = 1#1 := h.ns
@[sail_spec] theorem el2_spec (h : Cfg σ) : EL2Enabled () σ = .ok true σ := WP.eq (by sail_run [ns' h]; sail_rfl)
@[sail_spec] theorem secure_spec (h : Cfg σ) : IsSecureBelowEL3 () σ = .ok false σ := WP.eq (by sail_run [ns' h]; sail_rfl)
@[sail_spec] theorem el32_spec (h : Cfg σ) : ELUsingAArch32 l σ = .ok false σ := WP.eq (by
  sail_run! [h.rw3, h.rw2, h.el, h.nRW] <;> sail_rfl)
@[sail_spec] theorem host_spec (h : Cfg σ) : ELIsInHost 0#2 σ = .ok (inHost σ) σ := WP.eq (by
  sail_run! <;> simp_all [inHost])
@[sail_spec] theorem isInHost_spec (h : Cfg σ) : IsInHost () σ = .ok (inHost σ) σ := WP.eq (by sail_run [h.el]; sail_rfl)
@[sail_spec] theorem ss_spec (h : Cfg σ) (e : l ≠ 3#2) : SecurityStateAtEL l σ = .ok .SS_NonSecure σ := WP.eq (by
  sail_run! [h.ns, h.nse, e, beq_iff_eq] <;> sail_rfl)
@[sail_spec] theorem css_spec (h : Cfg σ) : CurrentSecurityState () σ = .ok .SS_NonSecure σ := WP.eq (by sail_run [h.el]; sail_rfl)
theorem status_upd (x : BitVec 32) (y : BitVec 2) : _get_EDSCR_Type_STATUS (BitVec.updateSubrange' x 29 2 y) = _get_EDSCR_Type_STATUS x := by
  simp (disch := omega) only [_get_EDSCR_Type_STATUS, sail_simp]
@[sail_spec] theorem halted_spec (h : Cfg σ) : Halted () σ = .ok false σ := WP.eq (by
  sail_run [status_upd, h.running]; sail_rfl)
@[sail_spec] theorem regimeEl_spec (h : Cfg σ) : S1TranslationRegime 0#2 σ = .ok (if inHost σ then 2#2 else 1#2) σ := WP.eq (by
  sail_run! <;> simp_all [inHost])
@[sail_spec] theorem sctlr_spec (h : Cfg σ) : SCTLR_read__1 () σ = .ok (sctlr σ) σ := WP.eq (by
  cases e : inHost σ <;> sail_run [h.el, e] <;> simp [sctlr, e])
@[sail_spec] theorem regime_spec (h : Cfg σ) : TranslationRegime 0#2 σ = .ok (if inHost σ then .Regime_EL20 else .Regime_EL10) σ := WP.eq (by
  cases e : inHost σ <;> sail_run [h.el, e] <;> sail_rfl)
@[sail_spec] theorem fp_spec (h : Cfg σ) : CheckFPAdvSIMDEnabled64 () σ = .ok () σ := WP.eq (by
  have a := h.fp1; have b := h.fp2
  cases e : inHost σ <;> cases e1 : feat σ .FEAT_VHE <;> cases e2 : _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 <;> simp [e, e1, e2] at a b <;>
  sail_run! [h.el, h.sm, h.fp3, *] <;> sail_rfl)
@[sail_spec] theorem big_spec (h : Cfg σ) (e : (ty == .AccessType_NV2) = false) : BigEndian ty σ = .ok false σ := WP.eq (by
  sail_run [h.el, h.e0e, e]; sail_rfl)
@[sail_spec] theorem alignEnf_spec (h : Cfg σ) : AlignmentEnforced () σ = .ok false σ := WP.eq (by
  have a := h.align
  cases e : inHost σ <;> simp only [sctlr, e, sail_simp] at a <;> sail_run [h.el, e, a, show _get_SCTLR_EL2_Type_A = _get_SCTLR_EL1_Type_A from rfl] <;> sail_rfl)
@[sail_spec] theorem tbi_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (EffectiveTBI a i 0#2) σ Q F := by
  cases e : inHost σ <;> sail_run! [e] <;> apply q
@[sail_spec] theorem mtx_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (EffectiveMTX a i 0#2) σ Q F := by
  cases e : inHost σ <;> sail_run! [e] <;> apply q
@[sail_spec] theorem tcma_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (EffectiveTCMA a 0#2) σ Q F := by
  cases e : inHost σ <;> sail_run! [e] <;> apply q
@[sail_spec] theorem ata_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (AArch64_AllocationTagAccessIsEnabled 0#2) σ Q F := by
  cases e1 : inHost σ <;> sail_run! [e1] <;> apply q
@[sail_spec] theorem storeOnly_spec (h : Cfg σ) (f : feat σ .FEAT_MTE_STORE_ONLY = true) (q : ∀ b, Q b σ) : WP (StoreOnlyTagCheckingEnabled 0#2) σ Q F := by
  cases e1 : inHost σ <;> sail_run! [e1, f] <;> apply q
@[sail_spec] theorem tagged_spec (h : Cfg σ) (e : acc.tagchecked = true) (e' : acc.el = 0#2) (q : ∀ b, Q b σ) : WP (AArch64_AccessIsTagChecked va acc) σ Q F := by
  sail_run! [h.el, e, e'] <;> apply q
@[sail_spec] theorem pmu_spec (h : Cfg σ) : PMUEvent e σ = .ok () σ := WP.eq (by sail_run [h.sample, h.pmu0, h.pmu2]; sail_rfl)
@[sail_spec] theorem spe_spec (h : Cfg σ) : StatisticalProfilingEnabled () σ = .ok false σ := WP.eq (by
  sail_run! [h.el, h.spe, h.ns, h.nse] <;> sail_rfl)
@[sail_spec] theorem newAcc_spec (h : Cfg σ) : NewAccDesc ty σ = .ok (plain ty false false false false false) σ := WP.eq (by
  have := h.mpam; simp only [sail_simp] at this
  sail_run [h.el, this, _get_MPAM3_EL3_Type_MPAMEN]; sail_rfl)
@[sail_spec] theorem gprAcc_spec (h : Cfg σ) : CreateAccDescGPR op nt p tc σ =
    .ok (plain .AccessType_GPR (op == .MemOp_LOAD) (op == .MemOp_STORE) nt true tc) σ := WP.eq (by
  sail_run! [h.el, h.tme, plain] <;> sail_rfl)
@[sail_spec] theorem simdAcc_spec (h : Cfg σ) : CreateAccDescASIMD op nt tc σ =
    .ok (plain .AccessType_ASIMD (op == .MemOp_LOAD) (op == .MemOp_STORE) nt true tc) σ := WP.eq (by
  sail_run! [h.el, h.tme, h.sm, plain] <;> sail_rfl)
@[sail_spec] theorem spRead_spec (h : Cfg σ) : SP_read () σ = .ok (get σ SP_EL0) σ := WP.eq (by sail_run! [h.el] <;> sail_rfl)
@[sail_spec] theorem spSet_spec (h : Cfg σ) : SP_set v σ = .ok () (set σ SP_EL0 v) := WP.eq (by sail_run! [h.el] <;> sail_rfl)
@[sail_spec] theorem hcrx_spec (h : Cfg σ) (q : ∀ b, Q b σ) : WP (IsHCRXEL2Enabled ()) σ Q F := by sail_run! <;> apply q
theorem and_zero3 (x : BitVec 3) : 0#3 &&& x = 0#3 := by simp
@[sail_spec] theorem virq_spec (h : Cfg σ) : AArch64_PendingUnmaskedVirtualInterrupts m σ = .ok (false, false, false) σ := WP.eq (by
  sail_run! [h.el, h.noVse, h.noVi, h.noVf, and_zero3] <;> sail_rfl)
@[sail_spec] theorem pirq_spec (h : Cfg σ) : AArch64_PendingUnmaskedPhysicalInterrupts m σ = .ok (false, false, false) σ := WP.eq (by
  sail_run! [h.el, h.noIrq, is_some, and_zero3, FIQPending] <;> sail_rfl)
@[sail_spec] theorem irq_spec (h : Cfg σ) : TakePendingInterrupts r σ = .ok false σ := WP.eq (by
  sail_run! [h.el] <;> sail_rfl)

end SailArm
