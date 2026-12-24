import SailArm.Mem
/-! # Loads and stores of one general register: execution -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

def isBytes (b : Nat) : Prop := b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8
set_option hygiene false in
macro "mg_load " N:term:max : tactic => `(tactic| (
  take_sem
  obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
  open_access
  sail_run! [width, hc.el, hc.sample, hn, ← ha] <;> post_plain <;> ours_simp [hr.sp, hr.x, ← ha, width, tr_eq] <;> wb_last <;> regs_split <;> load_vals $N [mg_low, mg_wide, mg_sext]))
set_option hygiene false in
macro "mg_store" : tactic => `(tactic| (
  take_sem
  obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
  open_access
  ours_simp [hr.sp, hr.x, hr.rd, ← ha]
  sail_run! [width, hc.el, hc.sample, hn, ← ha] <;> post_store <;> regs_split <;> rfl))
theorem mg_low (x : BitVec n) : x.extractLsb' 0 k = x.setWidth k := slice_zero x
theorem mg_wide (x : BitVec n) (h : n ≤ m) : (x.setWidth m).setWidth k = x.setWidth k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]; intro h; have := BitVec.lt_of_getLsbD h; omega
theorem mg_sext (x : BitVec n) (h : k ≤ m) : (x.signExtend m).setWidth k = x.signExtend k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi, show i < m by omega]

theorem xLd (t n : BitVec 5) (b : Nat) (hb : isBytes b) (sg sf wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (8 * b) .MemOp_LOAD n.toNat false o post (width sf) false sg t.toNat tc false wb) []
      (.ld b sg sf t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> cases sg <;> cases sf <;> modes n
  all_goals mg_load 8
theorem xSt (t n : BitVec 5) (b : Nat) (hb : isBytes b) (r : Nat) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx (8 * b) .MemOp_STORE n.toNat false o post r false false t.toNat tc false wb) []
      (.st b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> modes n
  all_goals mg_store
theorem xLdu (t n : BitVec 5) (b : Nat) (hb : isBytes b) (sg sf wb post tc : Bool) (o : W) (hp : post = true → wb = true) (hw : wb = false) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (8 * b) .MemOp_LOAD n.toNat false o post (width sf) false sg t.toNat tc false wb) []
      (.ld b sg sf t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> cases sg <;> cases sf <;> modes n
  all_goals first | cases hw; done | mg_load 8
theorem xStu (t n : BitVec 5) (b : Nat) (hb : isBytes b) (r : Nat) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) (hw : wb = false) :
    Body (execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal (8 * b) .MemOp_STORE n.toNat false o post r false false t.toNat tc false wb) []
      (.st b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> modes n
  all_goals first | cases hw; done | mg_store

end SailArm
