import SailX86.KBase
/-! # pxor and movq of SSE; vzeroupper, vzeroall -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem Regs.setZMM {zs : Vector (BitVec 512) 32} (R : Regs reg σ) (o : ∀ x : Nat, x < 32 → reg' x = reg x) (z : ∀ n < 32, ∀ l < 8, reg' (Loc.v n l) = (zs[n]!).extractLsb' (l * 64) 64) :
    Regs reg' (SailX86.set σ ZMM zs) := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => ?_, fun n hn l hl => ?_⟩ <;> (try simp only [getSet, set_G, set_K])
  · rw [o n (Nat.lt_trans hn (by decide)), R.g n hn]
  · rw [o _ (by decide), R.cf]
  · rw [o _ (by decide), R.zf]
  · rw [o _ (by decide), R.sf]
  · rw [o _ (by decide), R.of]
  · rw [o _ (by decide), R.mxcsr]
  · rw [o _ (by rw [loc_kn]; omega), R.k n hn]
  · unfold Z; rw [get_set_same, z n hn l hl]
theorem k_vec (zs : Vector (BitVec 512) 32) {d n : Nat} (hd : d < 32) (hn : n < 32) (v) : (vectorUpdate zs d v)[n]! = if d = n then v else zs[n]! := by
  unfold vectorUpdate; split
  · subst_vars; simp [hd]
  · simp [*]
theorem Regs.setLow {d : Nat} {lo hi : W} {v : BitVec 128} (R0 : Regs reg σ) (R : Regs reg τ) (h : d < 32) (a : lo = v.extractLsb' 0 64) (b : hi = v.extractLsb' 64 64) :
    Regs (upd (upd reg (Loc.v d 0) lo) (Loc.v d 1) hi) (SailX86.set τ ZMM (vectorUpdate (get σ ZMM) d (BitVec.updateSubrange' (get σ ZMM)[d]! 0 128 v))) := by
  subst a b
  refine R.setZMM (fun x hx => by rw [upd_ne (by loc_omega), upd_ne (by loc_omega)]) fun n hn l hl => ?_
  have z := R0.z n hn l hl; unfold Z at z
  have u (x : BitVec 512) (k) (hk : k + 64 ≤ 128) : (BitVec.updateSubrange' x 0 128 v).extractLsb' k 64 = v.extractLsb' k 64 := by
    ext i hi; simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, hi, show k + i < 128 by omega, show k + i < 512 by omega]
  rw [k_vec _ h hn]; split
  · subst d
    rcases (by omega : l = 0 ∨ l = 1 ∨ 2 ≤ l) with rfl | rfl | l2
    · rw [upd_ne (by loc_omega), upd_same, u _ _ (by omega)]
    · rw [upd_same, u _ _ (by omega)]
    · rw [upd_ne (by loc_omega), upd_ne (by loc_omega), slice_update_other _ _ (by omega)]; exact z
  · simp (disch := loc_omega) only [upd_ne]; exact z
theorem k_xor_lane (a b : BitVec 128) (l : Nat) (h : l < 2) :
    (lanes 128 32 fun j => a.extractLsb' (j * 32) 32 ^^^ b.extractLsb' (j * 32) 32).extractLsb' (l * 64) 64 = a.extractLsb' (l * 64) 64 ^^^ b.extractLsb' (l * 64) 64 := by
  ext i hi
  have := congrArg (·.getLsbD (i % 32)) (slice_lanes (n := 128) (k := 32) (j := l * 2 + i / 32) (g := fun j => a.extractLsb' (j * 32) 32 ^^^ b.extractLsb' (j * 32) 32) (by omega))
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, show i % 32 < 32 by omega, show (l * 2 + i / 32) * 32 + i % 32 = l * 64 + i by omega, decide_true, Bool.true_and] at *
  exact this
theorem pxorReg (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xef#8 && (h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI .pxor [.v (reg4 h.r (regF bs (h.k + 1))) 128, (h.rm bs (h.k + 1)).vop 128]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.sse2] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc, binop_spec .PB_Xor 32 (· ^^^ ·) fun _ _ _ => rfl]
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) ?_ ?_
  · refine Eq.trans ?_ (k_xor_lane _ _ 0 (by omega)).symm
    split <;> rename_i e
    · rw [Operand.v.injEq] at e; rw [e.1]; simp [Vec.zero, ours]
    · simp (disch := omega) only [Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]
  · refine Eq.trans ?_ (k_xor_lane _ _ 1 (by omega)).symm
    split <;> rename_i e
    · rw [Operand.v.injEq] at e; rw [e.1]; simp [Vec.zero, ours]
    · simp (disch := omega) only [Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]
theorem movqTo (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x7e#8 && (h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI .movq [(h.rm bs (h.k + 1)).op 64, .v (reg4 h.r (regF bs (h.k + 1))) 128]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.movScalar, Rm.op, E.trunc] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc]
  post_plain
  exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [hr.z _ (reg4_lt32 ..) 0])
theorem movqLoad (bs h) (H : hd bs = some h) (ok : (!h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x7e#8 && !(h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI .movq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.movScalar, Vec.scalar, nb] at h1; subst h1
  open_access
  sail_run [hc.long, p, o, md] using [sc] until [modrm_rm]
  run_rm []
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) (by val_simp []) ?_
  ext i hi; simp [Vec.zero, ours, ← BitVec.getLsbD_eq_getElem]
theorem setAll_zero (L : List (Loc × E)) (h : ∀ p ∈ L, p.2 = Vec.zero) (y : Loc) :
    setAll reg (L.map fun p => (p.1, p.2.eval sym nx r ld)) y = if (L.map (·.1)).contains y then 0#64 else reg y := by
  induction L generalizing reg with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨l, v⟩ := p
    obtain rfl : v = Vec.zero := h _ (.head _)
    rw [List.map_cons, setAll_cons, ih fun p a => h p (.tail _ a), upd]
    by_cases e : y = l <;> simp only [List.map_cons, List.contains_cons, e, Vec.zero, ours, if_true, if_false, beq_self_eq_true, Bool.true_or, ite_self, beq_false_of_ne, ne_eq, not_false_eq_true, Bool.false_or] <;> first | rfl | exact ite_self _
theorem k_loop {body : Int → Unit → SailM (ForInStep Unit)} {Q : Unit → St → Prop} (f : BitVec 512 → BitVec 512) (t : Total σ)
    (h : ∀ (j : Nat) τ, j < 16 → Total τ → body j () τ = .ok (.yield ()) (set τ ZMM (vectorUpdate (get τ ZMM) j (f (get τ ZMM)[j]!))))
    (q : ∀ zs : Vector (BitVec 512) 32, (∀ n < 32, zs[n]! = if n < 16 then f (Z σ n) else Z σ n) → Q () (set σ ZMM zs)) : WP (SailX86.rounds body 16 0 ()) σ Q F := by
  refine WP.rounds (fun j _ τ => ∃ zs : Vector (BitVec 512) 32, τ = set σ ZMM zs ∧ ∀ n < 32, zs[n]! = if n < j then f (Z σ n) else Z σ n) 16 0
    ⟨get σ ZMM, (set_get t _).symm, fun n _ => by unfold Z; rfl⟩ ?_ ?_
  · rintro j _ _ hj ⟨zs, rfl, I⟩
    rw [Int.zero_add]
    refine .of_eq (h j _ hj (t.set _ _)) ⟨_, rfl, _, set_set .., fun n hn => ?_⟩
    rw [get_set_same, k_vec _ (by omega) hn, I j (by omega), I n hn]
    by_cases e : j = n
    · subst e; simp
    · rw [if_neg e]; congr 1; apply propext; omega
  · rintro _ _ ⟨zs, rfl, I⟩; exact q zs I
theorem set_Z' : Z (set σ decode_pos v) n = Z σ n := Z_set' _ _ _ _ (by decide +kernel)
theorem vzero (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0x77#8 && h.v == 0 && bs.length == h.k && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI (if h.l then .vzeroall else .vzeroupper) []) := by
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  dsimp only at *
  open_exec
  cases vl <;> cases h1 <;> simp only [out, touch, List.map_nil, List.append_nil] <;> refine vex_spec H hs code p (.inr ⟨rfl, rfl⟩) F ok ?_ <;> sail_run until [forIn] <;> rw [range_eq]
  · refine k_loop (fun z => BitVec.updateSubrange' z 128 384 0#384) (by sail_inv) (fun j τ hj t => WP.eq (by sail_run; exact ⟨rfl, rfl⟩)) fun zs hz => ?_
    sail_run; post_plain
    have key : ∀ y : Nat, y < 288 → (List.map (·.1) ((List.range 16).flatMap fun r => (List.range 6).map fun l => (Loc.v r (l + 2), Vec.zero))).contains y = (decide (32 ≤ y) && decide (y < 160) && decide (2 ≤ y % 8)) := by
      decide +kernel
    refine Regs.setZMM (reg := s.reg) (by sail_inv) (fun y hy => ?_) fun n hn l hl => ?_ <;> dsimp only <;> rw [setAll_zero _ (by simp only [List.mem_flatMap, List.mem_map]; rintro _ ⟨_, _, _, _, rfl⟩; rfl)]
    · exact if_neg (by rw [show _ = _ from key y (by omega)]; simp; omega)
    · rw [show _ = _ from key (Loc.v n l) (show 32 + 8 * n + l < 288 by omega), hz n hn, set_Z', loc_v]
      by_cases a : n < 16 <;> by_cases c : 2 ≤ l
      · rw [if_pos (by simp; omega), if_pos a]; ext i hi; simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, show 128 ≤ l * 64 + i by omega, show l * 64 + i < 512 by omega]
      · rw [if_neg (by simp; omega), if_pos a, slice_update_other _ _ (by omega)]; exact hr.z n hn l hl
      all_goals rw [if_neg (by simp; omega), if_neg a]; exact hr.z n hn l hl
  · refine k_loop (fun _ => 0#512) (by sail_inv) (fun j τ hj t => WP.eq (by sail_run; exact ⟨rfl, rfl⟩)) fun zs hz => ?_
    sail_run; post_plain
    have key : ∀ y : Nat, y < 288 → (List.map (·.1) ((List.range 16).flatMap fun r => Vec.setLanes r 0 fun _ => Vec.zero)).contains y = (decide (32 ≤ y) && decide (y < 160)) := by decide +kernel
    refine Regs.setZMM (reg := s.reg) (by sail_inv) (fun y hy => ?_) fun n hn l hl => ?_ <;> dsimp only <;> rw [setAll_zero _ (by simp only [Vec.setLanes, List.mem_flatMap, List.mem_map]; rintro _ ⟨_, _, _, _, rfl⟩; rfl)]
    · exact if_neg (by rw [show _ = _ from key y (by omega)]; simp; omega)
    · rw [show _ = _ from key (Loc.v n l) (show 32 + 8 * n + l < 288 by omega), hz n hn, set_Z', loc_v]
      by_cases a : n < 16
      · rw [if_pos (by simp; omega), if_pos a]; simp
      · rw [if_neg (by simp; omega), if_neg a]; exact hr.z n hn l hl

end SailX86
