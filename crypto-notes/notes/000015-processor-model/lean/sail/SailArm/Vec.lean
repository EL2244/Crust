import SailArm.Mem
/-! # Vectors: elements, lanes -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem Regs.lane {v l : Nat} (R : Regs reg σ) (h : v < 32) (hl : l < 2) : (lane v l).eval sym nx reg ld = (V σ v).extractLsb' (l * 64) 64 := by
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · exact R.lo v h
  · exact R.hi v h
theorem Regs.el {v k j : Nat} (R : Regs reg σ) (h : v < 32) (hk : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) (hj : j * k + k ≤ 128) :
    (el v k j).eval sym nx reg ld = ((V σ v).extractLsb' (j * k) k).setWidth 64 := by
  unfold A64.el
  rcases hk with rfl | rfl | rfl | rfl <;> simp (disch := omega) only [Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, ours, R.lane, slice_slice, BitVec.setWidth_eq] <;>
    congr 2 <;> omega
/-- A write of N bits whose elements of k bits are the values of f -/
theorem Regs.vec {N k d : Nat} {x : BitVec N} {z : BitVec 2048} (R : Regs reg σ) (hd : d < 32) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hz : z.extractLsb' 0 128 = x.setWidth 128)
    (h : ∀ j, j < N / k → ((f j).eval sym nx r ld).setWidth k = x.extractLsb' (j * k) k) :
    Regs (setAll reg ((vset d N (pack k f)).map fun p => (p.1, E.eval sym nx r ld p.2))) (SailArm.setZ σ d z) := by
  have b (l j) (hl : l * 64 + 64 ≤ N) (a : j < (l + 1) * (64 / k)) : j < N / k := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  rcases hN with rfl | rfl
  · rw [setAll_vset64]; refine R.setZ hd ?_ ?_ <;> rw [hz]
    · rw [eval_pack (z := x) hk 0 fun j _ a => h j (b 0 j (by omega) a), slice_wide _ (by omega)]
    · ext i hi; simp [← BitVec.getLsbD_eq_getElem]
  · rw [setAll_vset128]; refine R.setZ hd ?_ ?_ <;> rw [hz, BitVec.setWidth_eq]
    · exact eval_pack (z := x) hk 0 fun j _ a => h j (b 0 j (by omega) a)
    · exact eval_pack (z := x) hk 1 fun j _ a => h j (b 1 j (by omega) a)

/-- The loop of an instruction that computes element after element: round e sets element e of the result to g e; p reads the result from the variables of the loop. -/
theorem WP.elems {β : Type} {Q : β → St → Prop} {b : β} {N k n : Nat} {body : Int → β → SailM (ForInStep β)} (p : β → BitVec N) (g : Nat → BitVec k) (hn : n * k ≤ N)
    (hs : ∀ (e : Nat) b, e < n → e * k + k ≤ N → ((e : Int) + 1) * k ≤ N → WP (body e b) σ (fun r τ => τ = σ ∧ ∃ v, r = .yield v ∧ p v = BitVec.updateSubrange' (p b) (e * k) k (g e)) never)
    (q : ∀ v, (∀ e < n, (p v).extractLsb' (e * k) k = g e) → Q v σ) : WP (SailArm.rounds body n 0 b) σ Q F := by
  refine WP.rounds (fun j v τ => τ = σ ∧ ∀ e < j, (p v).extractLsb' (e * k) k = g e) n 0 ⟨rfl, nofun⟩ ?_ fun v τ h => h.1 ▸ q v h.2
  rintro j b τ hj ⟨rfl, h⟩
  have : (j + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hj
  have c : ((j : Int) + 1) * k ≤ N := by exact_mod_cast Nat.le_trans this hn
  rw [Nat.add_mul] at this
  rw [Int.zero_add]
  refine (hs j b hj (by omega) c).mono ?_
  rintro r τ ⟨rfl, v, rfl, e⟩
  refine ⟨v, rfl, rfl, fun i hi => ?_⟩
  rw [e]; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
  · have : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right _ l
    rw [Nat.add_mul] at this
    rw [slice_update_other _ _ (by omega), h i l]
  · exact slice_update_same _ _ (by omega)
@[sail_simp] theorem count_eq (n : Nat) : ((n : Int) - 1 + 1 - 0).toNat = n := by omega
theorem arr_bits (hN : N = 64 ∨ N = 128) (hk : isEsize k) : k * (N / k) = N := by rcases hN with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> rfl
@[sail_simp] theorem slice_zeros : (0#n).extractLsb' lo k = 0#k := by simp
/-- an element of the low N bits -/
theorem slice_low (x : BitVec 128) (h : lo + k ≤ N) : (x.setWidth N).extractLsb' lo k = x.extractLsb' lo k := slice_wide x h

set_option hygiene false in
/-- At the loop over the elements, for ours vset d N (pack k f) with hN, hk, hb : k * (N / k) = N: the equation of element e is left.  p reads the result from the loop's variables. -/
macro "vec_loop " p:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply WP.elems (p := $p) (k := k) (n := N / k)
  case hn => rw [Nat.mul_comm, hb]; exact Nat.le_refl _
  case q =>
    intro v hv
    sail_run; post_plain
    exact Regs.vec hr (BitVec.isLt _) hN hk ‹_› fun j hj => (hv j hj).symm
  intro e b he he1 he2
  have k0 : 0 < k := by unfold isEsize at hk; omega
  have he3 : e * k + k ≤ 128 := by omega
  sail_run [$ls,*]
  refine ⟨rfl, _, rfl, ?_⟩
  try dsimp only
  refine congrArg _ ?_))

end SailArm
