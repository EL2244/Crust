import SailArm.Vec
/-! # Loads and stores of vector registers: execution -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

@[sail_spec] theorem fpOnly_spec (h : Cfg σ) : CheckFPEnabled64 () σ = .ok () σ := WP.eq (by
  have a := h.fp1; have b := h.fp2
  cases e : inHost σ <;> cases e1 : feat σ .FEAT_VHE <;> cases e2 : _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 <;> simp [e, e1, e2] at a b <;>
  sail_run! [h.el, h.sm, h.fp3, *] <;> sail_rfl)
theorem mv_vset32 : setAll reg ((vset d 32 f).map fun p => (p.1, E.eval sym nx r ld p.2)) = updV reg d ((f 0).eval sym nx r ld) 0 := rfl
theorem mv_vset16 : setAll reg ((vset d 16 f).map fun p => (p.1, E.eval sym nx r ld p.2)) = updV reg d ((f 0).eval sym nx r ld) 0 := rfl
theorem mv_vset8 : setAll reg ((vset d 8 f).map fun p => (p.1, E.eval sym nx r ld p.2)) = updV reg d ((f 0).eval sym nx r ld) 0 := rfl
theorem mv_hi (x : BitVec n) (h : n ≤ lo) : x.extractLsb' lo k = 0#k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge x _ (show n ≤ lo + i by omega)]
theorem mv_low (x : BitVec n) : x.extractLsb' 0 k = x.setWidth k := slice_zero x
theorem mv_part (x : BitVec n) (h : k ≤ lo') : (x.extractLsb' lo k).extractLsb' lo' k' = 0#k' := mv_hi _ h
set_option hygiene false in
macro "mv_load " N:term:max : tactic => `(tactic| (
  take_sem
  obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
  open_access
  sail_run! [hc.el, hc.sample, hn, ← ha] <;> post_plain <;> ours_simp [hr.sp, hr.x, ← ha, mv_vset32, mv_vset16, mv_vset8] <;> wb_last <;> regs_split <;>
    first | rfl | (simp only [*]; load_vals $N [mv_hi])))
set_option hygiene false in
macro "mv_store" : tactic => `(tactic| (
  take_sem
  obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
  open_access
  ours_simp [hr.sp, hr.x, hr.lane, ← ha]
  sail_run! [hc.el, hc.sample, hn, ← ha] <;> post_store <;> regs_split <;> rfl))

theorem xVld0 (t n : BitVec 5) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx (8 * b) .MemOp_LOAD n.toNat false o post t.toNat tc wb) [] (.vldr b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> modes n
  all_goals mv_load 16
theorem xVst0 (t n : BitVec 5) (b : Nat) (hb : b = 4 ∨ b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx (8 * b) .MemOp_STORE n.toNat false o post t.toNat tc wb) [] (.vstr b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl <;> modes n
  all_goals mv_store
theorem xVld1 (t n : BitVec 5) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal (8 * b) .MemOp_LOAD n.toNat false o post t.toNat tc wb) [] (.vldr b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> modes n
  all_goals mv_load 16
theorem xVst1 (t n : BitVec 5) (b : Nat) (hb : b = 4 ∨ b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal (8 * b) .MemOp_STORE n.toNat false o post t.toNat tc wb) [] (.vstr b t.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl | rfl <;> modes n
  all_goals mv_store
theorem xVldp (t t2 n : BitVec 5) (b : Nat) (hb : b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_pair_simdfp_post_idx (8 * b) .MemOp_LOAD n.toNat false o post false t.toNat t2.toNat tc wb) [] (.vldp b t.toNat t2.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl <;> modes n
  all_goals mv_load 32
theorem xVstp (t t2 n : BitVec 5) (b : Nat) (hb : b = 8 ∨ b = 16) (wb post tc : Bool) (o : W) (hp : post = true → wb = true) :
    Body (execute_aarch64_instrs_memory_pair_simdfp_post_idx (8 * b) .MemOp_STORE n.toNat false o post false t.toNat t2.toNat tc wb) [] (.vstp b t.toNat t2.toNat (mode wb post n o)) none := by
  open_body
  rcases hb with rfl | rfl <;> modes n
  all_goals mv_store

end SailArm
