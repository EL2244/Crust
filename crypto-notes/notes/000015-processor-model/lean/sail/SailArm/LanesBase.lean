import SailArm.VShift
/-! # Helpers for tbl, ext, permutations, products by element -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem update_self (x : BitVec N) (h : lo + k ≤ N) : BitVec.updateSubrange' x lo k (x.extractLsb' lo k) = x := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_extractLsb']; split
  · rename_i c; simp [hi, show i - lo < k by omega, show lo + (i - lo) = i by omega]
  · rfl
/-- As WP.elems; round e also knows that element e is still the first one. -/
theorem WP.elems0 {β : Type} {Q : β → St → Prop} {b0 : β} {N k n : Nat} {body : Int → β → SailM (ForInStep β)} (p : β → BitVec N) (g : Nat → BitVec k) (hn : n * k ≤ N)
    (hs : ∀ (e : Nat) b, e < n → e * k + k ≤ N → ((e : Int) + 1) * k ≤ N → (p b).extractLsb' (e * k) k = (p b0).extractLsb' (e * k) k →
      WP (body e b) σ (fun r τ => τ = σ ∧ ∃ v, r = .yield v ∧ p v = BitVec.updateSubrange' (p b) (e * k) k (g e)) never)
    (q : ∀ v, (∀ e < n, (p v).extractLsb' (e * k) k = g e) → Q v σ) : WP (SailArm.rounds body n 0 b0) σ Q F := by
  refine WP.rounds (fun j v τ => τ = σ ∧ (∀ e < j, (p v).extractLsb' (e * k) k = g e) ∧ ∀ e, j ≤ e → (p v).extractLsb' (e * k) k = (p b0).extractLsb' (e * k) k) n 0
    ⟨rfl, nofun, fun _ _ => rfl⟩ ?_ fun v τ h => h.1 ▸ q v h.2.1
  rintro j b τ hj ⟨rfl, h, h'⟩
  have : (j + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hj
  have c : ((j : Int) + 1) * k ≤ N := by exact_mod_cast Nat.le_trans this hn
  rw [Nat.add_mul] at this
  rw [Int.zero_add]
  refine (hs j b hj (by omega) c (h' j (Nat.le_refl _))).mono ?_
  rintro r τ ⟨rfl, v, rfl, e⟩
  refine ⟨v, rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    · have : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right _ l
      rw [Nat.add_mul] at this
      rw [slice_update_other _ _ (by omega), h i l]
    · exact slice_update_same _ _ (by omega)
  · have : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this
    rw [e, slice_update_other _ _ (by omega), h' i (by omega)]
theorem slice_upd_in (x : BitVec w) (y : BitVec k) (h : lo ≤ l ∧ l + n ≤ lo + k ∧ lo + k ≤ w) : (BitVec.updateSubrange' x lo k y).extractLsb' l n = y.extractLsb' (l - lo) n := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, hi, show lo ≤ l + i ∧ l + i < lo + k by omega, show l + i < w by omega, show l + i - lo = l - lo + i by omega]
@[sail_simp] theorem fmod32 (n : Nat) : fmod_int ((n : Int) + 1) 32 = (((n + 1) % 32 : Nat) : Int) := by
  unfold fmod_int fdiv_int
  rw [if_neg (by simp; omega), if_neg (by simp), Int.tdiv_eq_ediv_of_nonneg (by omega)]; dsimp only; omega
theorem cases16 {j : Nat} (h : j < 16) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
@[sail_spec] theorem urange_spec (q : Q 0 σ) : WP (undefined_range 0 7) σ Q F := by unfold WP; exact q
theorem subr15 (i : Int) : @Eq (BitVec 16) (integer_subrange i 15 0) (BitVec.ofInt 16 i) := by simpa using subrange_low i 15 16 rfl
theorem subr31 (i : Int) : @Eq (BitVec 32) (integer_subrange i 31 0) (BitVec.ofInt 32 i) := by simpa using subrange_low i 31 32 rfl
theorem subr63 (i : Int) : @Eq (BitVec 64) (integer_subrange i 63 0) (BitVec.ofInt 64 i) := by simpa using subrange_low i 63 64 rfl
theorem op_mul (x y c : W) : Op.eval .mul x y c = x * y := rfl
set_option hygiene false in
/-- After an unrolled loop: element by element, for N bits in elements of k -/
macro "lanes_each " N:term:max k:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  post_plain
  refine Regs.vec (N := $N) (k := $k) hr (by omega) (by omega) (by unfold isEsize; omega) ‹_› fun j hj => ?_
  rcases cases16 (j := j) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
    simp (disch := omega) only [ours, hr.el, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.setWidth_setWidth_of_le, narrow_add, narrow_sub, sail_simp, seval, $ls,*]))

end SailArm
