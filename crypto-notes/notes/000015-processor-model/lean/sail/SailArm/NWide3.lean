import SailArm.GoVShift
/-! # uaddlv, umaxv: execution -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem mv_hi' (x : BitVec n) (h : n ≤ 64) : (x.setWidth 128).extractLsb' 64 64 = 0#64 := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge x _ (show n ≤ 64 + i by omega)]
theorem nw_low (x : BitVec n) : (x.setWidth 128).extractLsb' 0 64 = x.setWidth 64 := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 128 by omega]
theorem nw_fit {s : Nat} (h : s < 2 ^ k) : BitVec.ofNat 64 s = (BitVec.ofNat k s).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]
theorem nw_max (a b : Nat) : max (a : Int) b = (max a b : Nat) := by omega
theorem nw_sum (l : List E) (a : E) : (l.foldl .add a).eval sym nx reg ld = BitVec.ofNat 64 (l.foldl (fun s e => s + (e.eval sym nx reg ld).toNat) (a.eval sym nx reg ld).toNat) := by
  suffices ∀ s, a.eval sym nx reg ld = BitVec.ofNat 64 s → (l.foldl .add a).eval sym nx reg ld = BitVec.ofNat 64 (l.foldl (fun s e => s + (e.eval sym nx reg ld).toNat) s) from this _ (by simp)
  induction l generalizing a with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun s h => ih _ _ (by rw [eval_add, h, BitVec.ofNat_add]; simp)
theorem nw_most (l : List E) (a : E) : (l.foldl (fun a b => .mux (.op2 .ltu a b) b a) a).eval sym nx reg ld =
    BitVec.ofNat 64 (l.foldl (fun s e => max s (e.eval sym nx reg ld).toNat) (a.eval sym nx reg ld).toNat) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]; congr 2
    rw [eval_mux, eval_op2]; generalize a.eval sym nx reg ld = p; generalize x.eval sym nx reg ld = q
    by_cases c : p.toNat < q.toNat <;> simp [Op.eval, W.ofBool, BitVec.ult, c] <;> omega
set_option hygiene false in
macro "nw_across " l:term : tactic => `(tactic| (
  open_body
  simp only [A64.sem, across] at h1
  split at h1; · cases h1
  cases h1
  obtain ⟨rfl, rfl⟩ := step_plain h2
  rcases hN with rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> (try (exact absurd h (by decide)))
  all_goals
    open_does
    sail_run [subr7, subr15, subr31, subr63]
    post_plain
    rename_i z hz
    rw [setAll_vset64, $l:term]
    refine hr.setZ d.isLt ?_ (by rw [hz]; exact (mv_hi' _ (by omega)).symm)
    rw [hz, nw_low]
    simp (disch := omega) only [List.range, List.range.loop, List.map, List.tail, List.headD, List.foldl, Nat.reduceDiv, hr.el, gv_wide, sail_simp, seval]
    simp only [nw_max, ← Int.natCast_add, gv_ofNat]
    try refine nw_fit ?_))
theorem xUaddlv (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 8 ∨ k = 16 ∨ k = 32) (h : 4 ≤ N / k) :
    Body (execute_aarch64_instrs_vector_reduce_add_long d.toNat N (N / k : Nat) k n.toNat true) [] (.across .uaddlv ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nw_across nw_sum
  all_goals omega
theorem xUmaxv (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 8 ∨ k = 16 ∨ k = 32) (h : 4 ≤ N / k) :
    Body (execute_aarch64_instrs_vector_reduce_int_max d.toNat N (N / k : Nat) k false n.toNat true) [] (.across .umaxv ⟨k, N / k⟩ d.toNat n.toNat) none := by
  nw_across nw_most
  all_goals simp only [Nat.max_lt, BitVec.isLt, and_self]

end SailArm
