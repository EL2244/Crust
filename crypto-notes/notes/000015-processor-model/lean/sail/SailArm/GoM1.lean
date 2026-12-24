import SailArm.MemS2
/-! # ld1r, ld1 of one element -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

set_option hygiene false in
macro "gm_open" : tactic => `(tactic| (
  try (obtain ⟨-, rfl⟩ := hq rfl)
  take_sem
  obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
  open_access
  try (simp only [BitVec.add_zero] at ha; have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)
  try simp only [BitVec.add_zero] at ha))
/-- the write-back after a write of elements -/
theorem gm_wb {l : Loc} {v : E} (h : (∃ n, l = xLoc n) ∨ l = spLoc) (hN : N = 64 ∨ N = 128) :
    setAll reg (((l, v) :: vset d N f).map fun p => (p.1, E.eval sym nx r ld p.2)) = upd (setAll reg ((vset d N f).map fun p => (p.1, E.eval sym nx r ld p.2))) l (v.eval sym nx r ld) := by
  rcases hN with rfl | rfl <;> simp only [List.map, setAll_cons, setAll_vset64, setAll_vset128, updV_upd h]
theorem gm_rep (x : BitVec k) (n j : Nat) (hk : 0 < k) (h : j < n) : (BitVec.replicate n x).extractLsb' (j * k) k = x := by
  ext i hi
  have : (j + 1) * k ≤ n * k := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_replicate, hi, decide_true, Bool.true_and]
  rw [decide_eq_true (by rw [Nat.mul_comm k]; omega), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]; rfl

theorem xLd1r (t n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (i m : Int) (wb post tc : Bool) (hp : post = true → wb = true) (hq : wb = true → post = true ∧ m = 31) :
    Body (execute_aarch64_instrs_memory_vector_single_no_wb N k i m .MemOp_LOAD n.toNat false true 1 t.toNat tc wb) []
      (.ld1r ⟨k, N / k⟩ t.toNat (mode wb post n (if wb then BitVec.ofNat 64 (k / 8) else 0))) none := by
  open_body
  rcases hN with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> simp only [A64.sem, Arr.bits, Nat.reduceDiv, Nat.reduceMul] at h1 <;> modes n
  all_goals first | (exact absurd (hq rfl).1 (by decide)) | skip
  all_goals
    gm_open
    sail_run! [hc.el, hc.sample, hn, ← ha]
    post_plain
    try (rw [gm_wb (by first | exact .inl ⟨_, rfl⟩ | exact .inr rfl) (by omega)]; first | refine Regs.setXn ?_ (by omega) (by ours_simp [hr.x, ← ha, BitVec.setWidth_eq]) | refine Regs.setSp ?_ (by ours_simp [hr.sp, ← ha]))
    refine Regs.vec hr.load (BitVec.isLt _) (by omega) (by simp [isEsize]) ‹_› fun j hj => ?_
    refine Eq.trans ?_ (gm_rep _ _ j (by omega) hj).symm
    ours_simp [tr_eq]; load_vals 8 []

theorem xLd1El (t n : BitVec 5) (N k i : Nat) (hk : isEsize k) (m : Int) (wb post tc : Bool) (hp : post = true → wb = true) (hq : wb = true → post = true ∧ m = 31) :
    Body (execute_aarch64_instrs_memory_vector_single_no_wb N k i m .MemOp_LOAD n.toNat false false 1 t.toNat tc wb) []
      (.ld1El k t.toNat i (mode wb post n (if wb then BitVec.ofNat 64 (k / 8) else 0))) none := by
  open_body
  rcases hk with rfl | rfl | rfl | rfl <;> modes n
  all_goals first | (exact absurd (hq rfl).1 (by decide)) | skip
  all_goals
    gm_open
    sail_run! [hc.el, hc.sample, hn, ← ha]
    post_plain
    try (rw [gm_wb (by first | exact .inl ⟨_, rfl⟩ | exact .inr rfl) (by omega)]; first | refine Regs.setXn ?_ (by omega) (by ours_simp [hr.x, ← ha, BitVec.setWidth_eq]) | refine Regs.setSp ?_ (by ours_simp [hr.sp, ← ha]))
    refine Regs.vec hr.load (BitVec.isLt _) (.inr rfl) (by simp [isEsize]) ‹_› fun j hj => ?_
    by_cases c : j = i
    · subst c; ours_simp [tr_eq, slice_update_same]; load_vals 8 []
    · ours_simp [c, hr.el, wide_narrow, BitVec.setWidth_eq, slice_update_other]

end SailArm
