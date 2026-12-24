import SailArm.MemV
/-! # st1 of one element; ld1 of whole registers -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

theorem xSt1 (t n : BitVec 5) (N k i : Nat) (hk : isEsize k) (m : Int) (wb post tc : Bool) (hp : post = true → wb = true) (hq : wb = true → post = true ∧ m = 31) :
    Body (execute_aarch64_instrs_memory_vector_single_no_wb N k i m .MemOp_STORE n.toNat false false 1 t.toNat tc wb) []
      (.st1El k t.toNat i (mode wb post n (if wb then BitVec.ofNat 64 (k / 8) else 0))) none := by
  open_body
  rcases hk with rfl | rfl | rfl | rfl <;> modes n
  all_goals first | (exact absurd (hq rfl).1 (by decide)) | skip
  all_goals
    try (obtain ⟨-, rfl⟩ := hq rfl)
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    open_access
    ours_simp [hr.sp, hr.x, hr.el, ← ha]
    sail_run! [hc.el, hc.sample, hn, ← ha] <;> post_store <;> regs_split <;> rfl

theorem setZ_setZ (σ : St) (t : Nat) (z z' : BitVec 2048) : setZ (setZ σ t z) t z' = setZ σ t z' := by
  unfold setZ; rw [set_set, get_set_same]; congr 1; exact Vector.setIfInBounds_setIfInBounds ..
theorem setZ_self (h : Total σ) (ht : t < 32) : setZ σ t ((get σ _Z)[t]!) = σ := by
  unfold setZ; conv => rhs; rw [← set_get h _Z]
  congr 1; apply Vector.ext; intro i hi; show ((get σ _Z).setIfInBounds t _)[i] = _; rw [Vector.getElem_setIfInBounds]; split
  · subst_vars; exact getElem!_pos ..
  · rfl
theorem V_setZ_same (h : t < 32) : V (setZ σ t z) t = z.extractLsb' 0 128 := by rw [V_setZ _ _ h h, if_pos rfl]

/-- The loop that loads a register element after element -/
theorem WP.ldElems {T : Setup} {N b n t : Nat} {rv : BitVec N} {tt : Int} {Q : W × BitVec N × Int → St → Prop} {body : Int → W × BitVec N × Int → SailM (ForInStep (W × BitVec N × Int))} (mem : Mem) (a o : W)
    (h : Total σ) (ht : t < 32) (hb : 0 < b) (hn : n * (8 * b) = N) (hN : N = 64 ∨ N = 128)
    (c : Can T (·.r) (a + o) (N / 8))
    (hs : ∀ (e : Nat) o1 rv tt z, e * (8 * b) + 8 * b ≤ N → ((e : Int) + 1) * (8 * b : Nat) ≤ N → Can T (·.r) (a + o1) b → ∀ k, WP (body e (o1, rv, tt)) (SailArm.setZ (load σ T (a + o) k) t z)
      (fun r τ => ∃ rv tt z', r = .yield (o1 + BitVec.ofNat 64 b, rv, tt) ∧ τ = SailArm.setZ (load (SailArm.setZ (load σ T (a + o) k) t z) T (a + o1) b) t z' ∧ z'.extractLsb' 0 128 =
        (BitVec.updateSubrange' (z.extractLsb' 0 N) (e * (8 * b)) (8 * b) ((rdMem mem (a + o1) b).setWidth _)).setWidth 128) never)
    (q : ∀ rv tt z, z.extractLsb' 0 128 = (rdMem mem (a + o) (N / 8)).setWidth 128 → Q (o + BitVec.ofNat 64 (N / 8), rv, tt) (SailArm.setZ (load σ T (a + o) (N / 8)) t z)) :
    WP (SailArm.rounds body n 0 (o, rv, tt)) σ Q F := by
  refine WP.rounds (fun j v τ => v.1 = o + BitVec.ofNat 64 (j * b) ∧ ∃ z, τ = SailArm.setZ (load σ T (a + o) (j * b)) t z ∧ ∀ i < 128, (i < j * (8 * b) ∨ (0 < j ∧ N ≤ i)) →
    z.getLsbD i = (rdMem mem (a + o) (N / 8)).getLsbD i) n 0 ⟨by simp, _, by rw [Nat.zero_mul, load_zero]; exact (setZ_self h ht).symm, by omega⟩ ?_ ?_
  · rintro j ⟨_, rv, tt⟩ τ hj ⟨rfl, z, rfl, hz⟩
    have l : (j + 1) * (8 * b) ≤ N := hn ▸ Nat.mul_le_mul_right _ hj
    have c' : ((j : Int) + 1) * (8 * b : Nat) ≤ N := by exact_mod_cast l
    have e8 : j * (8 * b) = 8 * (j * b) := Nat.mul_left_comm ..
    rw [Nat.add_mul] at l
    rw [Int.zero_add]
    refine (hs j _ rv tt z (by omega) c' (BitVec.add_assoc .. ▸ c.sub _ _ (by omega)) _).mono ?_
    rintro r τ ⟨rv, tt, z', rfl, rfl, e⟩
    refine ⟨_, rfl, by simp [Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc], z', by rw [load_setZ, setZ_setZ, load_load' _ _ _ _ _ _ (BitVec.add_assoc ..).symm, Nat.succ_mul], fun i hi hc => ?_⟩
    have := congrArg (·.getLsbD i) e
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_update, hi, decide_true, Bool.true_and, Nat.zero_add, getLsbD_rdMem] at this ⊢
    rw [this, Nat.add_mul] at *
    split
    · rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc a, ← BitVec.ofNat_add, show j * b + (i - j * (8 * b)) / 8 = i / 8 by omega, show (i - j * (8 * b)) % 8 = i % 8 by omega]
      rw [decide_eq_true (show i < N by omega), decide_eq_true (show i - j * (8 * b) < 8 * b by omega), decide_eq_true (show i - j * (8 * b) < b * 8 by omega), decide_eq_true (show i < N / 8 * 8 by omega)]; rfl
    · by_cases hi' : i < N
      · rw [hz i hi (by omega), getLsbD_rdMem]; simp [hi']
      · simp [hi', show ¬ i < N / 8 * 8 by omega]
  · rintro ⟨_, rv, tt⟩ τ ⟨rfl, z, rfl, hz⟩
    have n0 : 0 < n := Nat.pos_of_ne_zero fun e => by subst e; omega
    have : n * b = N / 8 := by rw [Nat.mul_left_comm] at hn; omega
    rw [this]; refine q _ _ _ ?_
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    exact hz i hi (by omega)

theorem ediv8 (b : Nat) : Int.ediv (8 * b : Nat) 8 = b := by show ((8 * b : Nat) : Int) / 8 = b; omega
theorem modreg (t : Nat) : Nat.mod t 32 = t % 32 := rfl
theorem tt0 (t : Nat) : ((t : Int) + 0).toNat = t := rfl
theorem tt1 (t : Nat) : ((t : Int) + 1).toNat = t + 1 := rfl
theorem tt2 (t : Nat) : ((t : Int) + 2).toNat = t + 2 := rfl
theorem tt3 (t : Nat) : ((t : Int) + 3).toNat = t + 3 := rfl
set_option hygiene false in
macro "ld_loop " R:term:max : tactic => `(tactic| (
  refine WP.ldElems (T := T) (t := $R) (b := b) s.mem a _ (by sail_inv) (by omega) (by omega) hc9 (by omega) (c.sub _ _ (by omega)) (fun e o1 rv tt z h1 h2 h3 kk => ?_) fun _ _ _ _ => ?_
  · have k0 : 0 < 8 * b := by omega
    have k1 : $R < 32 := by omega
    sail_run [ediv8, modreg, tt0, tt1, tt2, tt3, V_setZ_same k1]
    exact ⟨_, _, _, rfl, rfl, by with_reducible_and_instances assumption⟩
  sail_run [hc.el, hc.sample, hn, ← ha, ediv8]))

theorem xLd1 (t n : BitVec 5) (N b rpt : Nat) (hN : N = 64 ∨ N = 128) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hr4 : rpt = 1 ∨ rpt = 2 ∨ rpt = 3 ∨ rpt = 4) (m : Int) (wb post tc : Bool)
    (hp : post = true → wb = true) (hq : wb = true → post = true ∧ m = 31) :
    Body (execute_aarch64_instrs_memory_vector_multiple_no_wb N (N / (8 * b) : Nat) (8 * b) m .MemOp_LOAD n.toNat false rpt 1 t.toNat tc wb) []
      (.ld1 ⟨8 * b, N / (8 * b)⟩ (regList t.toNat rpt) (mode wb post n (if wb then BitVec.ofNat 64 (rpt * N / 8) else 0))) none := by
  open_body
  have hc8 : 8 * b * (N / (8 * b)) = N := by rcases hN with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> rfl
  have hc9 : N / (8 * b) * (8 * b) = N := by rw [Nat.mul_comm, hc8]
  simp only [A64.sem, Arr.bits, hc8] at h1
  generalize N / (8 * b) = cnt at *
  rcases hN with rfl | rfl <;> rcases hr4 with rfl | rfl | rfl | rfl <;> simp only [regList, List.range, List.range.loop, List.map] at h1 <;> modes n
  all_goals first | (exact absurd (hq rfl).1 (by decide)) | skip
  all_goals
    try (obtain ⟨-, rfl⟩ := hq rfl)
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    open_access
    try (simp only [BitVec.add_zero] at ha; have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)
    try simp only [BitVec.add_zero] at ha
    sail_run [hc.el, hc.sample, hn, ← ha, ediv8]
    ld_loop (t.toNat % 32)
    try ld_loop ((t.toNat + 1) % 32)
    try ld_loop ((t.toNat + 2) % 32)
    try ld_loop ((t.toNat + 3) % 32)
    post_plain; ours_simp [hr.sp, hr.x, ← ha]; wb_last; regs_split <;> first | with_reducible rfl | (simp only [*]; simp (disch := omega) only [rdMem_sub _ _ 64, rdMem_first _ _ 64, BitVec.setWidth_setWidth_of_le, sail_simp, seval, mv_hi])

end SailArm
