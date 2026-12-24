import SailArm.MemS2
/-! # st1 of whole registers, elements of 64 bits -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 8000000

theorem xSt1m (t n : BitVec 5) (N b rpt : Nat) (hN : N = 64 ∨ N = 128) (hb : b = 8) (hr4 : rpt = 1 ∨ rpt = 2 ∨ rpt = 3 ∨ rpt = 4) (m : Int) (wb post tc : Bool)
    (hp : post = true → wb = true) (hq : wb = true → post = true ∧ m = 31) :
    Body (execute_aarch64_instrs_memory_vector_multiple_no_wb N (N / (8 * b) : Nat) (8 * b) m .MemOp_STORE n.toNat false rpt 1 t.toNat tc wb) []
      (.st1 ⟨8 * b, N / (8 * b)⟩ (regList t.toNat rpt) (mode wb post n (if wb then BitVec.ofNat 64 (rpt * N / 8) else 0))) none := by
  open_body
  subst hb
  rcases hN with rfl | rfl <;> rcases hr4 with rfl | rfl | rfl | rfl <;>
    simp only [A64.sem, Arr.bits, regList, List.range, List.range.loop, List.map, Nat.reduceDiv, Nat.reduceMul] at h1 <;> modes n
  all_goals first | (exact absurd (hq rfl).1 (by decide)) | skip
  all_goals
    try (obtain ⟨-, rfl⟩ := hq rfl)
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    open_access
    try (simp only [BitVec.add_zero] at ha; have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)
    try simp only [BitVec.add_zero] at ha
    ours_simp [hr.sp, hr.x, hr.lane, ← ha]
    sail_run! [hc.el, hc.sample, hn, ← ha, modreg, tt0, tt1, tt2, tt3] <;> post_store <;> regs_split <;> rfl

end SailArm
