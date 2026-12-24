import SailArm.NMemSt
import Isa.A64.Forms.Other
/-! # ld2, ld3 -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- bit i of register s among cnt, for elements of k bits -/
def inter (mem : Mem) (a : W) (n cnt s k i : Nat) : Bool := (rdMem mem a n).getLsbD ((cnt * (i / k) + s) * k + i % k)
theorem setZ_comm (σ : St) {t t' : Nat} (z z' : BitVec 2048) (h : t ≠ t') : setZ (setZ σ t z) t' z' = setZ (setZ σ t' z') t z := by
  unfold setZ; rw [set_set, set_set, get_set_same, get_set_same]; congr 1
  apply Vector.ext; intro i hi
  show (((get σ _Z).setIfInBounds t z).setIfInBounds t' z')[i] = (((get σ _Z).setIfInBounds t' z').setIfInBounds t z)[i]
  simp only [Vector.getElem_setIfInBounds]; split <;> split <;> first | omega | rfl
theorem V_setZ_ne {t t' : Nat} (h : t < 32) (h' : t' < 32) (e : t ≠ t') : V (setZ σ t z) t' = V σ t' := by rw [V_setZ _ _ h h', if_neg e]
theorem inter_step {z z' : BitVec 2048} {k e : Nat} {v : BitVec k} {g : Nat → Bool} (hz : z'.extractLsb' 0 128 = BitVec.updateSubrange' (z.extractLsb' 0 128) (e * k) k v)
    (l : e * k + k ≤ 128) (old : ∀ i < e * k, z.getLsbD i = g i) (new : ∀ i < k, v.getLsbD i = g (e * k + i)) : ∀ i < (e + 1) * k, z'.getLsbD i = g i := fun i hi => by
  rw [Nat.add_mul] at hi
  have := congrArg (·.getLsbD i) hz
  simp only [BitVec.getLsbD_extractLsb', getLsbD_update, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add] at this
  rw [this]; split
  · rw [new _ (by omega)]; congr 1; omega
  · exact old i (by omega)
theorem eval_loaded (hk : isEsize k) (h : j * k + k ≤ n * 8) : ((loaded k j).eval sym nx reg (Mem.word mem a n)).setWidth k = (rdMem mem a n).extractLsb' (j * k) k := by
  unfold loaded
  rcases hk with rfl | rfl | rfl | rfl <;> simp (disch := omega) only [Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, ours, slice_slice, BitVec.setWidth_eq, wide_narrow] <;> congr 1 <;> omega
theorem lane_inter {z : BitVec 2048} (hk : isEsize k) (l : Nat) (hl : l < 2) (hn : cnt * 16 = n) (hs : s < cnt) (h : ∀ i < 128, z.getLsbD i = inter mem a n cnt s k i) :
    (pack k (fun j => loaded k (cnt * j + s)) l).eval sym nx reg (Mem.word mem a n) = (z.extractLsb' 0 128).extractLsb' (l * 64) 64 := by
  refine eval_pack hk l fun j _ hj => ?_
  have b : j * k + k ≤ 128 := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  have k0 : 0 < k := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  have : (cnt * j + s) * k + k ≤ n * 8 := by
    have : cnt * (j * k + k) ≤ cnt * 128 := Nat.mul_le_mul_left _ b
    have : (s + 1) * k ≤ cnt * k := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc]; rw [Nat.mul_add] at *; rw [Nat.add_mul] at *; omega
  rw [eval_loaded hk this]
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add, show j * k + i < 128 by omega, h _ (show j * k + i < 128 by omega), inter]
  rw [Nat.add_comm (j * k), Nat.add_mul_div_right _ _ k0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_add]

theorem inter_new {k b e s cnt n : Nat} {v : BitVec k} (hk : k = 8 * b) (hb : 0 < b) (l : (cnt * e + s) * b + b ≤ n) (h : ∀ i < k, v.getLsbD i = (rdMem mem (a + BitVec.ofNat 64 ((cnt * e + s) * b)) b).getLsbD i) :
    ∀ i < k, v.getLsbD i = inter mem a n cnt s k (e * k + i) := fun i hi => by
  have k0 : 0 < k := by omega
  rw [h i hi, rdMem_sub _ _ n _ _ l, inter, Nat.add_comm (e * k), Nat.add_mul_div_right _ _ k0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_add]
  rw [BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and, hk, Nat.mul_left_comm]
/-- element e of z becomes the b bytes at x -/
def Puts (mem : Mem) (x : W) (b k e : Nat) (z z' : BitVec 2048) : Prop :=
  ∃ v : BitVec k, z'.extractLsb' 0 128 = BitVec.updateSubrange' (z.extractLsb' 0 128) (e * k) k v ∧ ∀ i < k, v.getLsbD i = (rdMem mem x b).getLsbD i
theorem Puts.step {k b e s cnt n : Nat} (p : Puts mem x b k e z z') (hx : x = a + BitVec.ofNat 64 ((cnt * e + s) * b)) (hk : k = 8 * b) (hb : 0 < b) (l : (cnt * e + s) * b + b ≤ n) (l' : e * k + k ≤ 128)
    (old : ∀ i < e * k, z.getLsbD i = inter mem a n cnt s k i) : ∀ i < (e + 1) * k, z'.getLsbD i = inter mem a n cnt s k i :=
  let ⟨_, p, q⟩ := p; inter_step p l' old (inter_new hk hb l (hx ▸ q))

section
variable {T : Setup} {b k n t0 t1 t2 : Nat} {rv : BitVec 128} {tt : Int} {Q : W × BitVec 128 × Int → St → Prop} {body : Int → W × BitVec 128 × Int → SailM (ForInStep (W × BitVec 128 × Int))}
theorem WP.ld2 (mem : Mem) (a : W) (h : Total σ) (h0 : t0 < 32) (h1 : t1 < 32) (ne : t0 ≠ t1) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hk : k = 8 * b) (hn : n * b = 16)
    (hs : ∀ (e : Nat) o rv tt z0 z1 m j, e * k + k ≤ 128 → o = BitVec.ofNat 64 j → j + 2 * b ≤ 32 → WP (body e (o, rv, tt)) (SailArm.setZ (SailArm.setZ (load σ T a m) t0 z0) t1 z1)
      (fun r τ => ∃ rv tt y0 y1, r = .yield (o + BitVec.ofNat 64 b + BitVec.ofNat 64 b, rv, tt) ∧
        τ = SailArm.setZ (load (SailArm.setZ (load (SailArm.setZ (SailArm.setZ (load σ T a m) t0 z0) t1 z1) T (a + o) b) t0 y0) T (a + (o + BitVec.ofNat 64 b)) b) t1 y1 ∧
        Puts mem (a + o) b k e z0 y0 ∧ Puts mem (a + (o + BitVec.ofNat 64 b)) b k e z1 y1) never)
    (q : ∀ rv tt z0 z1, (∀ i < 128, z0.getLsbD i = inter mem a 32 2 0 k i) → (∀ i < 128, z1.getLsbD i = inter mem a 32 2 1 k i) → Q (32#64, rv, tt) (SailArm.setZ (SailArm.setZ (load σ T a 32) t0 z0) t1 z1)) :
    WP (SailArm.rounds body n 0 (0#64, rv, tt)) σ Q F := by
  refine WP.rounds (fun j v τ => v.1 = BitVec.ofNat 64 (2 * j * b) ∧ ∃ z0 z1, τ = SailArm.setZ (SailArm.setZ (load σ T a (2 * j * b)) t0 z0) t1 z1 ∧
    (∀ i < j * k, z0.getLsbD i = inter mem a 32 2 0 k i) ∧ ∀ i < j * k, z1.getLsbD i = inter mem a 32 2 1 k i) n 0 ⟨by simp, (get σ _Z)[t0]!, (get σ _Z)[t1]!, ?_, by omega, by omega⟩ ?_ ?_
  · rw [Nat.mul_zero, Nat.zero_mul, load_zero, setZ_self h h0, setZ_self h h1]
  · rintro j ⟨_, rv, tt⟩ τ hj ⟨rfl, z0, z1, rfl, a0, a1⟩
    rw [Int.zero_add]
    have l : j * k + k ≤ 128 := by subst hk; rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine (hs j _ rv tt z0 z1 _ _ l rfl (by rcases hb with rfl | rfl | rfl | rfl <;> omega)).mono ?_
    rintro r τ ⟨rv, tt, y0, y1, rfl, rfl, p0, p1⟩
    have e : 2 * (j + 1) * b = 2 * j * b + b + b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine ⟨_, rfl, by simp only [e, BitVec.ofNat_add], y0, y1, ?_, p0.step (by rw [Nat.add_zero]) hk (by omega) (by rcases hb with rfl | rfl | rfl | rfl <;> omega) l a0,
      p1.step (by rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]) hk (by omega) (by rcases hb with rfl | rfl | rfl | rfl <;> omega) l a1⟩
    simp only [load_setZ]
    rw [load_load' σ T a _ _ b rfl, load_load' σ T a _ _ b (by rw [BitVec.ofNat_add]), setZ_comm _ z1 y0 ne.symm, setZ_setZ, setZ_setZ, e]
  · rintro ⟨_, rv, tt⟩ τ ⟨rfl, z0, z1, rfl, a0, a1⟩
    have e : 2 * n * b = 32 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have e' : n * k = 128 := by subst hk; rcases hb with rfl | rfl | rfl | rfl <;> omega
    rw [e]; exact q _ _ _ _ (e' ▸ a0) (e' ▸ a1)
theorem WP.ld3 (mem : Mem) (a : W) (h : Total σ) (h0 : t0 < 32) (h1 : t1 < 32) (h2 : t2 < 32) (n01 : t0 ≠ t1) (n02 : t0 ≠ t2) (n12 : t1 ≠ t2) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hk : k = 8 * b) (hn : n * b = 16)
    (hs : ∀ (e : Nat) o rv tt z0 z1 z2 m j, e * k + k ≤ 128 → o = BitVec.ofNat 64 j → j + 3 * b ≤ 48 → WP (body e (o, rv, tt)) (SailArm.setZ (SailArm.setZ (SailArm.setZ (load σ T a m) t0 z0) t1 z1) t2 z2)
      (fun r τ => ∃ rv tt y0 y1 y2, r = .yield (o + BitVec.ofNat 64 b + BitVec.ofNat 64 b + BitVec.ofNat 64 b, rv, tt) ∧
        τ = SailArm.setZ (load (SailArm.setZ (load (SailArm.setZ (load (SailArm.setZ (SailArm.setZ (SailArm.setZ (load σ T a m) t0 z0) t1 z1) t2 z2) T (a + o) b) t0 y0) T (a + (o + BitVec.ofNat 64 b)) b) t1 y1)
          T (a + (o + BitVec.ofNat 64 b + BitVec.ofNat 64 b)) b) t2 y2 ∧
        Puts mem (a + o) b k e z0 y0 ∧ Puts mem (a + (o + BitVec.ofNat 64 b)) b k e z1 y1 ∧ Puts mem (a + (o + BitVec.ofNat 64 b + BitVec.ofNat 64 b)) b k e z2 y2) never)
    (q : ∀ rv tt z0 z1 z2, (∀ i < 128, z0.getLsbD i = inter mem a 48 3 0 k i) → (∀ i < 128, z1.getLsbD i = inter mem a 48 3 1 k i) → (∀ i < 128, z2.getLsbD i = inter mem a 48 3 2 k i) →
      Q (48#64, rv, tt) (SailArm.setZ (SailArm.setZ (SailArm.setZ (load σ T a 48) t0 z0) t1 z1) t2 z2)) :
    WP (SailArm.rounds body n 0 (0#64, rv, tt)) σ Q F := by
  refine WP.rounds (fun j v τ => v.1 = BitVec.ofNat 64 (3 * j * b) ∧ ∃ z0 z1 z2, τ = SailArm.setZ (SailArm.setZ (SailArm.setZ (load σ T a (3 * j * b)) t0 z0) t1 z1) t2 z2 ∧
    (∀ i < j * k, z0.getLsbD i = inter mem a 48 3 0 k i) ∧ (∀ i < j * k, z1.getLsbD i = inter mem a 48 3 1 k i) ∧ ∀ i < j * k, z2.getLsbD i = inter mem a 48 3 2 k i) n 0
    ⟨by simp, (get σ _Z)[t0]!, (get σ _Z)[t1]!, (get σ _Z)[t2]!, ?_, by omega, by omega, by omega⟩ ?_ ?_
  · rw [Nat.mul_zero, Nat.zero_mul, load_zero, setZ_self h h0, setZ_self h h1, setZ_self h h2]
  · rintro j ⟨_, rv, tt⟩ τ hj ⟨rfl, z0, z1, z2, rfl, a0, a1, a2⟩
    rw [Int.zero_add]
    have l : j * k + k ≤ 128 := by subst hk; rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine (hs j _ rv tt z0 z1 z2 _ _ l rfl (by rcases hb with rfl | rfl | rfl | rfl <;> omega)).mono ?_
    rintro r τ ⟨rv, tt, y0, y1, y2, rfl, rfl, p0, p1, p2⟩
    have e : 3 * (j + 1) * b = 3 * j * b + b + b + b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine ⟨_, rfl, by simp only [e, BitVec.ofNat_add], y0, y1, y2, ?_, p0.step (by rw [Nat.add_zero]) hk (by omega) (by rcases hb with rfl | rfl | rfl | rfl <;> omega) l a0,
      p1.step (by rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add]) hk (by omega) (by rcases hb with rfl | rfl | rfl | rfl <;> omega) l a1,
      p2.step (by rw [Nat.add_mul, Nat.two_mul, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add]) hk (by omega) (by rcases hb with rfl | rfl | rfl | rfl <;> omega) l a2⟩
    simp only [load_setZ]
    rw [load_load' σ T a _ _ b rfl, load_load' σ T a _ _ b (by rw [BitVec.ofNat_add]), load_load' σ T a _ _ b (by rw [BitVec.ofNat_add, BitVec.ofNat_add]),
      setZ_comm _ z2 y0 n02.symm, setZ_comm _ z1 y0 n01.symm, setZ_setZ, setZ_comm _ z2 y1 n12.symm, setZ_setZ, setZ_setZ, e]
  · rintro ⟨_, rv, tt⟩ τ ⟨rfl, z0, z1, z2, rfl, a0, a1, a2⟩
    have e : 3 * n * b = 48 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have e' : n * k = 128 := by subst hk; rcases hb with rfl | rfl | rfl | rfl <;> omega
    rw [e]; exact q _ _ _ _ _ (e' ▸ a0) (e' ▸ a1) (e' ▸ a2)
end

theorem Regs.inter {b d cnt s n k : Nat} {z : BitVec 2048} {f : Nat → E} (R : Regs reg σ) (hd : d < 32) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hn : cnt * 16 = n) (hs : s < cnt)
    (h : ∀ i < 128, z.getLsbD i = SailArm.inter mem a n cnt s (8 * b) i) (ek : k = 8 * b) (e : f = fun j => loaded k (cnt * j + s)) :
    Regs (updV reg d ((pack k f 0).eval sym nx r (Mem.word mem a n)) ((pack k f 1).eval sym nx r (Mem.word mem a n))) (SailArm.setZ σ d z) := by
  have hk : isEsize (8 * b) := by unfold isEsize; omega
  subst e ek; exact R.setZ hd (lane_inter hk 0 (by omega) hn hs h) (lane_inter hk 1 (by omega) hn hs h)
set_option hygiene false in
macro "ldn_open" : tactic => `(tactic| (
  open_body
  have t0 : t.toNat % 32 = t.toNat := Nat.mod_eq_of_lt t.isLt
  have hb' := hb
  rcases hb' with rfl | rfl | rfl | rfl <;> simp only [A64.sem, Arr.bits, regList, List.range, List.range.loop, List.map, List.length, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, t0] at h1 <;>
    rcases orSp_cases n with ⟨hn, e⟩ | ⟨hn, e⟩ <;> simp [mode, e, Addr.eval, Addr.writes, Addr.base, base_lt, req_lt, hn, ours, Option.bind_eq_some_iff] at h1
  all_goals
    take_sem
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    open_access
    try (simp only [BitVec.add_zero] at ha; have al' : BitVec.toNat a % 16 = 0 := ha ▸ al)
    try simp only [BitVec.add_zero] at ha
    have u0 := t.isLt
    have u1 : (t.toNat + 1) % 32 < 32 := by omega
    have u2 : (t.toNat + 2) % 32 < 32 := by omega
    have u3 : ((t.toNat + 1) % 32 + 1) % 32 = (t.toNat + 2) % 32 := by omega
    sail_run [hc.el, hc.sample, hn, ← ha] until [rounds]
    rw [rounds_succ]
    sail_run [hc.el, hc.sample, hn, ← ha] until [rounds]))
theorem xLd2 (t n : BitVec 5) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    Body (execute_aarch64_instrs_memory_vector_multiple_no_wb 128 (16 / b : Nat) (8 * b) 31 .MemOp_LOAD n.toNat false 1 2 t.toNat true true) []
      (.ldn ⟨8 * b, 16 / b⟩ (regList t.toNat 2) (mode true true n 32#64)) none := by
  ldn_open
  all_goals
    refine WP.ld2 (T := T) (t0 := t.toNat) (t1 := (t.toNat + 1) % 32) s.mem a ht u0 u1 (by omega) hb rfl rfl (fun e o rv tt z0 z1 m j l ho lj => ?_) fun rv tt z0 z1 a0 a1 => ?_
    · have c0 : Can T (·.r) (a + o) _ := ho ▸ c.sub j _ lj
      sail_run [modreg, tt0, t0, V_setZ_same, V_setZ_ne, ← BitVec.add_assoc]
      rename_i y0 p0 y1 p1
      simp only [← BitVec.add_assoc]
      exact ⟨_, _, y0, y1, rfl, rfl, ⟨_, p0.trans (BitVec.setWidth_eq _), fun _ _ => rfl⟩, ⟨_, p1.trans (BitVec.setWidth_eq _), fun _ _ => rfl⟩⟩
    sail_run [hc.el, hc.sample, hn, ← ha]
    post_plain; ours_simp [hr.sp, hr.x, ← ha]; wb_last
    first | with_reducible refine Regs.setSp ?_ rfl | refine Regs.setXn ?_ hn (BitVec.setWidth_eq _).symm
    with_reducible refine Regs.inter ?_ u1 hb (by omega) (by omega) a1 (by omega) (by with_reducible rfl)
    with_reducible exact Regs.inter hr.load u0 hb (by omega) (by omega) a0 (by omega) (by simp only [Nat.add_zero])
theorem xLd3 (t n : BitVec 5) (b : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    Body (execute_aarch64_instrs_memory_vector_multiple_no_wb 128 (16 / b : Nat) (8 * b) 31 .MemOp_LOAD n.toNat false 1 3 t.toNat true true) []
      (.ldn ⟨8 * b, 16 / b⟩ (regList t.toNat 3) (mode true true n 48#64)) none := by
  ldn_open
  all_goals
    refine WP.ld3 (T := T) (t0 := t.toNat) (t1 := (t.toNat + 1) % 32) (t2 := (t.toNat + 2) % 32) s.mem a ht u0 u1 u2 (by omega) (by omega) (by omega) hb rfl rfl
      (fun e o rv tt z0 z1 z2 m j l ho lj => ?_) fun rv tt z0 z1 z2 a0 a1 a2 => ?_
    · have c0 : Can T (·.r) (a + o) _ := ho ▸ c.sub j _ lj
      sail_run [modreg, tt0, t0, u3, V_setZ_same, V_setZ_ne, ← BitVec.add_assoc, BitVec.add_assoc (a + o)]
      rename_i y0 p0 y1 p1 y2 p2
      simp only [← BitVec.add_assoc, BitVec.add_assoc (a + o), BitVec.reduceAdd]
      exact ⟨_, _, y0, y1, y2, rfl, rfl, ⟨_, p0.trans (BitVec.setWidth_eq _), fun _ _ => rfl⟩, ⟨_, p1.trans (BitVec.setWidth_eq _), fun _ _ => rfl⟩, ⟨_, p2.trans (BitVec.setWidth_eq _), fun _ _ => rfl⟩⟩
    sail_run [hc.el, hc.sample, hn, ← ha]
    post_plain; ours_simp [hr.sp, hr.x, ← ha]; wb_last
    first | with_reducible refine Regs.setSp ?_ rfl | refine Regs.setXn ?_ hn (BitVec.setWidth_eq _).symm
    with_reducible refine Regs.inter ?_ u2 hb (by omega) (by omega) a2 (by omega) (by with_reducible rfl)
    with_reducible refine Regs.inter ?_ u1 hb (by omega) (by omega) a1 (by omega) (by with_reducible rfl)
    with_reducible exact Regs.inter hr.load u0 hb (by omega) (by omega) a0 (by omega) (by simp only [Nat.add_zero])

theorem structPost (Rt Rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4) (Rm : BitVec 5) (L Q : BitVec 1)
    (ok : (Rm == 31#5 && Q == 1#1 && (opcode == 8#4 && (L == 1#1 || size == 2#2 || size == 3#2) || opcode == 4#4 && L == 1#1)) = true) :
    Body (decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode Rm L Q) []
      ((if L == 1#1 then Ins.ldn else .stn) ⟨sizeBits size, qBits Q / sizeBits size⟩ (regList Rt.toNat (if opcode == 8#4 then 2 else 3))
        (mode true true Rn (BitVec.ofNat 64 ((if opcode == 8#4 then 2 else 3) * qBits Q / 8)))) none := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, ok⟩ | ⟨rfl, rfl⟩⟩ := ok
  · rcases bv1 L with rfl | rfl <;> rcases bv2 size with rfl | rfl | rfl | rfl <;> (try exact absurd ok (by decide)) <;>
      first | refine .via (xSt2 Rt Rn (2 ^ _) (by decide)) fun σ c _ K q => ?_ | refine .via (xLd2 Rt Rn (2 ^ _) (by decide)) fun σ c _ K q => ?_
    all_goals (sail_run until [execute_aarch64_instrs_memory_vector_multiple_no_wb]; exact q)
  · have hb : 2 ^ size.toNat = 1 ∨ 2 ^ size.toNat = 2 ∨ 2 ^ size.toNat = 4 ∨ 2 ^ size.toNat = 8 := by revert size; decide
    rcases bv2 size with rfl | rfl | rfl | rfl <;> refine .via (xLd3 Rt Rn _ hb) fun σ c _ K q => ?_
    all_goals (sail_run until [execute_aarch64_instrs_memory_vector_multiple_no_wb]; exact q)

end SailArm
