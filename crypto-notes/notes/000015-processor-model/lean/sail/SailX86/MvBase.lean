import SailX86.MvStore
/-! # Lemmas for the moves -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem mv_words {v : BitVec k} {f : Nat → W} (h : ∀ i < c, f i = v.extractLsb' (i * 64) 64) (hc : n ≤ 8 * c) : bytes n v = (List.range n).map (byteOf ((List.range c).map f)) := bytes_words fun j hj => by
  have : j / 8 < c := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some, h _ this, slice_slice _ (by omega)]; congr 1; omega
theorem mv_mwords {f : Nat → W} {mask : W} (h : ∀ i < c, f i = if mask.getLsbD i then data.extractLsb' (i * 64) 64 else (rdMem mem a n).extractLsb' (i * 64) 64) (hc : n ≤ 8 * c) :
    mbytes mem a n mask data = (List.range n).map (byteOf ((List.range c).map f)) := List.map_congr_left fun j hj => by
  have hj := List.mem_range.1 hj
  have : j / 8 < c := by omega
  rw [byteOf_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some, h _ this]
  split <;> rw [slice_slice _ (by omega), show j / 8 * 64 + 8 * (j % 8) = 8 * j by omega]
  exact (slice_rdMem _ _ _ _ hj).symm
theorem mv_ne (c : Nat) (f : Nat → E) : ((List.range (c + 1)).map f).isEmpty = false := by simp
macro_rules | `(tactic| sail_side) => `(tactic| exact reg4_lt32 _ _)
attribute [sail_simp] evex_elem
theorem maskedStore' (T : Setup) (mem : Mem) (a : W) (n : Nat) (N : Int) (hN : N = n) (c : Can T (·.w) a n) (hn : n = 16 ∨ n = 32 ∨ n = 64) (σ : St) (m : MemRef) (data mask) (h : Sys T σ) (mr : MemRel T mem σ)
    (s : m.seg ≠ 4 ∧ m.seg ≠ 5) (e : (if get σ rip_rel_pending = true then get σ decode_pos + get σ rip_rel_disp else m.addr) = a) :
    evex_masked_mem_store m data mask N 8 σ = .ok () (store (set σ __log (mlog' a n mask ++ get σ __log)) T a (mbytes mem a n mask data)) := hN ▸ maskedStore h mr s e c hn
macro_rules | `(tactic| sail_side) => `(tactic| (simp only [length_mbytes]; with_reducible assumption))
theorem mv_low {d : Nat} {e : E} {z : BitVec 512} (R : Regs reg τ) (hd : d < 32) (hz : z = (e.eval sym nx r ld).setWidth 512) :
    Regs (setAll reg ((Vec.setLanes d 1 fun _ => e).map fun p => (p.1, p.2.eval sym nx r ld))) (setZ τ d z) := by
  subst hz
  refine R.setZ hd fun l hl => ?_
  split
  · obtain rfl : l = 0 := by omega
    rw [slice_wide _ (by omega), slice_zero, BitVec.setWidth_eq]
  · ext i hi; simp only [Vec.zero, ours, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (show 64 ≤ l * 64 + i by omega)]; simp
theorem mv_twice (x : BitVec n) (h : n ≤ m) : (x.setWidth m).setWidth k = x.setWidth k := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth]; have := BitVec.getLsbD_of_ge x i; grind
theorem mv_all {nm k : Nat} (e : nm * k = 512) (k0 : 0 < k) (n0 : 0 < nm) (l : nm ≤ 64) (r o : BitVec 512) : apply_writemask (⟨(kmask σ 0).setWidth nm, z⟩ : Writemask nm) r o = r := by
  rw [mask_eq' e k0 n0]
  ext i hi
  have a : i / k < 512 / k := by rw [← e, Nat.mul_div_cancel _ k0]; exact (Nat.div_lt_iff_lt_mul k0).2 (by omega)
  have b : i / k < nm := by rwa [← e, Nat.mul_div_cancel _ k0] at a
  have := congrArg (·.getLsbD (i % k)) (slice_lanes (g := fun l => if ((kmask σ 0).setWidth nm).getLsbD l then r.extractLsb' (l * k) k else if z = 1#1 then 0#k else o.extractLsb' (l * k) k) a)
  simp only [kmask, if_true, BitVec.getLsbD_setWidth, b, BitVec.getLsbD_allOnes, show i / k < 64 by omega, decide_true, Bool.and_self, BitVec.getLsbD_extractLsb', Nat.mod_lt _ k0, Bool.true_and, Nat.div_add_mod'] at this
  simpa only [kmask, if_true, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes] using this
theorem mv_z0 {a : Nat} (R : Regs reg σ) (h : a < 32) : reg (Loc.v a 0) = (Z σ a).setWidth 64 := by rw [R.z a h 0 (by omega), slice_zero]
theorem mv_max : max 64 32 = 64 ∧ max 32 32 = 32 ∧ max 16 32 = 32 := by decide
theorem Z_def (σ : St) (n : Nat) : (get σ ZMM)[n]! = Z σ n := by unfold Z; rfl
theorem due_mask {aaa : Nat} (R : Regs s.reg σ) (h : aaa < 8) (l : n ≤ 64) (b : maskBytes (.v m) = 8) (c : (Vec.memOf ops).isSome ∧ (vI m ops aaa z).readsWhole = false) : due (vI m ops aaa z) s ⟨r, a, n, true, k⟩ j ↔ j < n ∧ (kmask σ aaa).getLsbD (j / 8) := by
  have : Shows.accessMask (vI m ops aaa z) ≠ [] ↔ aaa ≠ 0 := by simp only [Shows.accessMask, c.2]; simp [vI, c.1]
  simp only [due, this]; simp only [vI, b, R.k _ h, kmask]
  refine and_congr_right fun x => ?_
  split <;> simp [*, -BitVec.reduceAllOnes]; omega
set_option hygiene false in
macro "post_mstore" : tactic => `(tactic| (
  intros; sail_closed
  refine ⟨by sail_inv, by sail_inv, by sail_inv, by sail_inv, ?_, fun p h => ?_, by simp only [sail_simp, seval, nx, p, Option.getD_none, Option.getD_some],
    ⟨_, by log_eq, tells_mlog (by omega) fun j => due_mask hr ha8 (by omega) rfl ⟨rfl, rfl⟩⟩⟩
  rotate_right
  · exact (mem_store_other _ _ _ (by simpa only [length_mbytes] using h rfl)).trans (by simp only [sail_simp])
  refine (Post.stored (r := 0) (k := []) P c (by omega) (by simp only [sail_simp]) ?_).1))
set_option hygiene false in
/-- the alignment that our step demands -/
macro "aligned" : tactic => `(tactic| try (have al := fi.1 _ rfl; ours_simp at al; rw [ha] at al))

end SailX86
