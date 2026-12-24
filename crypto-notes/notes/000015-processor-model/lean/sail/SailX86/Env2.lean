import SailX86.Env
/-! # Stores, fetch, registers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
theorem storeP_one (σ : St) (b : Byte) : storeP σ (T.pa va) [b] = store σ T va [b] := by unfold store store; rfl
@[sail_spec] theorem writeLin {n : Nat} {x : BitVec n} {σ0 : St} (h : Sys T σ0) (c : Can T (·.w) va (n / 8)) (hn : n % 8 = 0) (h0 : 0 < n) (l : n ≤ 512) :
    write_mem_linear (n := n) va x σ0 = .ok () (store (logged σ0 va (n / 8) true) T va (bytes (n / 8) x)) := by
  have hc0 := h.toCfg
  replace h : Sys T (logged σ0 va (n / 8) true) := h.set (by decide +kernel)
  generalize e0 : logged σ0 va (n / 8) true = σ at h ⊢
  have hc := h.toCfg; have c0 := c.head (by omega); have lt := pa_lt c0
  have t : Int.tdiv n 8 = (n / 8 : Nat) := rfl
  refine WP.eq ?_
  by_cases k : va.toNat % 4096 + n / 8 ≤ 4096
  · rw [store_eq _ _ _ (by rw [length_bytes]; exact k)]
    sail_run [and_fff, t] until [translate_addr]; rw [e0]
    sail_run! [hc.user, hc.ept] using [trans_spec (acc := .PT_Write) h c0, rawWrite (x := x) (T.pa va) (by omega) hn] <;> sail_rfl
  · sail_run [and_fff, t] until [check_crossing_pages]; rw [e0]
    sail_run [t] using [crossing_spec (acc := .PT_Write) h c (by omega) (by omega)]
    rw [show ((n / 8 : Nat) - 1 + 1 - 0 : Int).toNat = n / 8 by omega]
    refine WP.rounds (fun j _ τ => τ = store σ T va (bytes j x)) _ 0 (by unfold store; rfl) ?_ ?_
    · rintro j r τ hj rfl
      have cj := c j hj; have := pa_lt cj
      have s := h.store (bs := bytes j x) (by rw [length_bytes]; exact c.first j (by omega))
      have w := rawWrite (σ := store σ T va (bytes j x)) (x := (x >>> ((8 : Int) * j).toNat).setWidth 8) (T.pa (va + BitVec.ofNat 64 j)) (by omega) rfl
      sail_run [Int.zero_add] using [trans_spec (acc := .PT_Write) s cj, w]
      refine ⟨_, rfl, ?_⟩
      have e : bytes (8 / 8) ((x >>> ((8 : Int) * j).toNat).setWidth 8) = [x.extractLsb' (8 * j) 8] := by
        rw [show ((8 : Int) * j).toNat = 8 * j by omega]; simp only [bytes, List.range, List.range.loop, List.map]; congr 1; ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
      have := store_append (T := T) σ va (bytes j x) [x.extractLsb' (8 * j) 8]
      rw [length_bytes] at this
      rw [e, storeP_one, this]; congr 1; simp [bytes, List.range_succ]
    · rintro r τ rfl
      sail_run; sail_rfl
@[sail_spec] theorem readData {n : Nat} (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va (n / 8)) (hn : n % 8 = 0) (h0 : 0 < n) (l : n ≤ 512) :
    read_mem_linear (n := n) va .PT_Read σ = .ok ((rdMem mem va (n / 8)).setWidth n) (logged σ va (n / 8) false) :=
  readLin (acc := .PT_Read) h rfl (h.set (by decide +kernel)) c hn h0 l fun j hj => by rw [slice_wide _ (by omega), slice_rdMem _ _ _ _ hj, mem_set]; exact m _ (c j hj)
@[sail_spec] theorem readRmw {n : Nat} (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.w) va (n / 8)) (hn : n % 8 = 0) (h0 : 0 < n) (l : n ≤ 512) :
    read_mem_linear (n := n) va .PT_Write σ = .ok ((rdMem mem va (n / 8)).setWidth n) (logged σ va (n / 8) false) :=
  readLin (acc := .PT_Write) h rfl (h.set (by decide +kernel)) c hn h0 l fun j hj => by rw [slice_wide _ (by omega), slice_rdMem _ _ _ _ hj, mem_set]; exact m _ (can_r (c j hj))
theorem canonical (x : W) (h : x.toNat < 2 ^ 47) : x.extractLsb' 47 17 = 0#17 ∧ x.extractLsb' 56 8 = 0#8 := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem slice_imm (bs k n j) (h : j < n) : (imm bs k n).extractLsb' (8 * j) 8 = bs.getD (k + j) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    ext i hi; simp only [imm, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split
    · have := congrArg (·.getLsbD i) (ih (by omega)); simpa [hi] using this
    · obtain rfl : j = n := by omega
      congr 1; omega
@[sail_simp] theorem imm_one : imm bs k 1 = bs.getD k 0 := by have := slice_imm bs k 1 0 (by omega); simpa using this
@[sail_simp] theorem add_sub_self (a b : W) : a + b - a = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
attribute [sail_simp] BitVec.sub_self BitVec.add_assoc List.getD_cons_zero List.getD_cons_succ
@[sail_spec] theorem fetch_spec {n : Nat} (h : Sys T σ) (c : Code T pc bs σ) (h0 : 0 < n) (l : (get σ decode_pos - pc).toNat + n ≤ bs.length) :
    fetch n σ = .ok (imm bs (get σ decode_pos - pc).toNat n) (set σ decode_pos (get σ decode_pos + BitVec.ofNat 64 n)) := by
  have hc := h.toCfg
  obtain ⟨⟨len, cm⟩, st⟩ := c
  generalize hk : (get σ decode_pos - pc).toNat = k at *
  have dp : get σ decode_pos = pc + BitVec.ofNat 64 k := by rw [← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have b (j) (hj : j < n) := cm (k + j) _ (List.getElem?_eq_getElem (by omega))
  have b0 := (pa_lt (b 0 h0).1).2
  rw [Nat.add_zero] at b0
  have p0 := (pa_lt (cm 0 _ (List.getElem?_eq_getElem (by omega))).1).2
  have r := readLin (acc := .PT_Execute) (n := 8 * n) (x := imm bs k n) (va := pc + BitVec.ofNat 64 k) (σ := σ) h rfl h
    (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (b j (by omega)).1) (by omega) (by omega) (by omega) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, slice_imm _ _ _ _ (by omega), (b j (by omega)).2]; simp [show k + j < bs.length by omega]
  have e : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by simp at p0 ⊢; omega
  have w : ((8 : Int) * n).toNat = 8 * n := by omega
  have r' (m) (h : m = 8 * n) : read_mem_linear (n := m) (pc + BitVec.ofNat 64 k) .PT_Execute σ = .ok ((imm bs k n).setWidth m) σ := by subst h; simpa using r
  refine WP.eq ?_
  sail_run! [hc.long, st, dp, e, canonical _ b0] until [read_mem_linear]
  all_goals
    refine .of_eq (r' _ w) ?_
    sail_run [dp]
    exact ⟨BitVec.setWidth_eq _, by rw [dp, BitVec.add_assoc]⟩
@[sail_spec] theorem segLinear_spec {m : MemRef} (h : Cfg σ) (s : m.seg ≠ 4 ∧ m.seg ≠ 5)
    (a : (if get σ rip_rel_pending = true then get σ decode_pos + get σ rip_rel_disp else m.addr).toNat < 2 ^ 47) :
    seg_linear m k σ = .ok (if get σ rip_rel_pending = true then get σ decode_pos + get σ rip_rel_disp else m.addr) σ := WP.eq (by
  cases p : get σ rip_rel_pending <;> simp only [p, Bool.false_eq_true, if_true, if_false] at a ⊢ <;> have := canonical _ a <;> sail_run! [h.long, p, s, this] <;> sail_rfl)
@[sail_simp] theorem ofNat_sum (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add ..).symm
@[sail_simp] theorem ofNat_small (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by simp [h]
@[sail_simp] theorem back_one (a : W) (k : Nat) (h : 0 < k) : a + BitVec.ofNat 64 k - 1#64 = a + BitVec.ofNat 64 (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel ..
attribute [sail_simp] Nat.add_assoc Nat.add_sub_cancel

/-! ## Registers -/

theorem slice_zero (x : BitVec n) : x.extractLsb' 0 k = x.setWidth k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
@[sail_spec] theorem rg64 (h : Total σ) : read_gpr (os := 64) n σ = .ok (G σ n) σ := WP.eq (by sail_run; simp [G])
@[sail_spec] theorem rg32 (h : Total σ) : read_gpr (os := 32) n σ = .ok ((G σ n).setWidth 32) σ := WP.eq (by sail_run; simp [G, slice_zero])
@[sail_spec] theorem wg64 {v : W} (h : Total σ) : write_gpr (os := 64) n v σ = .ok () (setG σ n v) := WP.eq (by sail_run; simp [setG, vectorUpdate])
@[sail_spec] theorem wg32 {v : BitVec 32} (h : Cfg σ) : write_gpr (os := 32) n v σ = .ok () (setG σ n (v.setWidth 64)) := WP.eq (by sail_run [h.long]; simp [setG, vectorUpdate])
@[sail_spec] theorem rk (h : Total σ) : read_kreg n σ = .ok (K σ n) σ := WP.eq (by sail_run; simp [K])
@[sail_spec] theorem rz {vl : Nat} (h : Total σ) (e : vl = 128 ∨ vl = 256 ∨ vl = 512) : read_simd (vl := vl) n σ = .ok ((Z σ n).setWidth vl) σ := WP.eq (by
  rcases e with rfl | rfl | rfl <;> sail_run <;> simp [slice_zero, Z])

end SailX86
