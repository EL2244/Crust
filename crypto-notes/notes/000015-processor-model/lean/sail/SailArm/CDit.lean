import SailArm.CSys
/-! # mrs and msr of DIT -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open Lean Meta Elab Tactic in
/-- a = b by the kernel -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← g.withContext (mkEqRefl a))
theorem ditRead : AArch64_AutoGen_SysRegRead l 3#2 3#3 4#4 5#3 2#4 t = DIT_SysRegRead_80b5d608e76aa495 l 3#2 3#3 4#4 5#3 2#4 t := by kernel_rfl
theorem ditWrite : AArch64_AutoGen_SysRegWrite l 3#2 3#3 4#4 5#3 2#4 t = DIT_SysRegWrite_cb82290c1722296d l 3#2 3#3 4#4 5#3 2#4 t := by kernel_rfl
theorem ditRead_spec (q : WP (DIT_SysRegRead_80b5d608e76aa495 l 3#2 3#3 4#4 5#3 2#4 t) σ Q F) : WP (AArch64_AutoGen_SysRegRead l 3#2 3#3 4#4 5#3 2#4 t) σ Q F := .congr ditRead q
theorem ditWrite_spec (q : WP (DIT_SysRegWrite_cb82290c1722296d l 3#2 3#3 4#4 5#3 2#4 t) σ Q F) : WP (AArch64_AutoGen_SysRegWrite l 3#2 3#3 4#4 5#3 2#4 t) σ Q F := .congr ditWrite q
theorem counters_spec (h : Cfg σ) (q : ∀ n, 0 ≤ n → n ≤ 64 → Q n σ) : WP (AArch64_GetNumEventCountersAccessible ()) σ Q F := by
  have := (_get_MDCR_EL2_Type_HPMN (get σ MDCR_EL2)).isLt
  sail_run! [h.el] <;> exact q _ (by omega) (by omega)
theorem pmuMask_spec (h : Cfg σ) (q : ∀ m, Q m σ) : WP (PMUCounterMask ()) σ Q F := by
  sail_run! using [counters_spec] <;> apply q
theorem dit_read : ∀ b : BitVec 1, (b.setWidth 64) <<< 24 = ((0#39 +++ b) +++ 0#24).setWidth 64 := by decide

theorem mrsDit (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) (ok : (op2 == 5#3 && CRm == 2#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 1#1) = true) :
    Body (decode_mrs_aarch64_instrs_system_register_system Rt op2 CRm CRn op1 o0 L) [.dit] (.mrs Rt.toNat .dit) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
  open_body
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run! [hc.el] using [ditRead_spec, sysAccess_spec M] <;> post_plain <;> ours_simp [hr.dit] <;> exact (hr.set (by decide +kernel)).setX Rt.isLt (dit_read _)
theorem msrDit (Rt : BitVec 5) (op2 : BitVec 3) (CRm CRn : BitVec 4) (op1 : BitVec 3) (o0 L : BitVec 1) (ok : (op2 == 5#3 && CRm == 2#4 && CRn == 4#4 && op1 == 3#3 && o0 == 1#1 && L == 0#1) = true) :
    Body (decode_msr_reg_aarch64_instrs_system_register_system Rt op2 CRm CRn op1 o0 L) [.dit] (.msr .dit Rt.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
  open_body
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run using [ditWrite_spec, pmuMask_spec, sysAccess_spec M] until [DIT_SysRegWrite_cb82290c1722296d]
  sail_run [hc.el] until [writeReg]
  sail_run; post_plain; ours_simp [hr.rd]
  exact (hr.set (by decide +kernel)).setDit rfl (by simp only [sail_simp]) (by simp only [sail_simp]) (by simp only [sail_simp]) (by simp only [sail_simp])

end SailArm
