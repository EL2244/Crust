import OptimalRounds.Sparse.Masks
import Shared.Algebra.Groups.Alternating

/-!
# No difference and no mask passes the S-box with certainty

This is Lemma 12.4(a). A linear structure or an affine component of the S-box would be respected by the key additions
before and after it. By (Generation) every even permutation of a word would then respect it too, and a 3-cycle does not.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset AESIndependence

variable {b : ℕ} {S : Perm (Word b)}

/-- The 3-cycle through `0`, `d` and a third word. -/
theorem exists_even_moving_zero (hb : 2 ≤ b) {d : Word b} (nonzero : d ≠ 0) :
    ∃ g ∈ alternatingGroup (Word b), g 0 = d ∧ g d ≠ 0 ∧ ∃ w, g w = w := by
  have another (z : Word b) : ∃ w, w ≠ 0 ∧ w ≠ d ∧ w ≠ z := by
    have four : 2 ^ 2 ≤ #(univ : Finset (Word b)) := by simpa using Nat.pow_le_pow_right two_pos hb
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := {0, d, z}) (card_le_three.trans_lt four)
    exact ⟨w, by simpa using hw⟩
  obtain ⟨z, z0, zd, -⟩ := another 0
  obtain ⟨w, w0, wd, wz⟩ := another z
  refine ⟨_, (Perm.isThreeCycle_threeCycle nonzero.symm z0.symm zd.symm).mem_alternatingGroup, ?_, ?_, w, ?_⟩ <;>
    simp [Perm.threeCycle_apply nonzero.symm z0.symm zd.symm, nonzero, z0, w0, wd, wz]

/-- Under (Generation), a property that products and inverses inherit passes from the two groups of keys to all even
permutations. -/
theorem forall_even_of_generation (generation : Generation S) {P : Perm (Word b) → Prop}
    (before : ∀ u, P (addKey u)) (after : ∀ u, ∀ g : Perm (Word b), (∀ y, S (g y) = S y + u) → P g)
    (mul : ∀ g h, P g → P h → P (g * h)) (inv : ∀ g, P g → P g⁻¹) : ∀ g ∈ alternatingGroup (Word b), P g := by
  intro g even
  rw [← generation] at even
  induction even using Subgroup.closure_induction with
  | mem g key =>
    obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := key
    exacts [before u, after u _ fun y => S.apply_symm_apply _]
  | one => exact after 0 1 fun y => (add_zero _).symm
  | mul g h _ _ => exact mul g h ‹_› ‹_›
  | inv g _ => exact inv g ‹_›

/-- The S-box has no linear structure. -/
theorem no_linear_structure (hb : 2 ≤ b) (generation : Generation S) {d d' : Word b}
    (certain : ∀ y, S (y + d) = S y + d') : d = 0 := by
  by_contra nonzero
  have commutes : ∀ g ∈ alternatingGroup (Word b), ∀ y, g (y + d) = g y + d := by
    refine forall_even_of_generation generation (fun u y => add_right_comm y d u) (fun u g key y => S.injective ?_)
      (fun g h hg hh y => ?_) fun g hg y => g.injective ?_
    · rw [key, certain, certain, key, add_right_comm]
    · rw [Perm.mul_apply, hh, hg, Perm.mul_apply]
    · simp [hg]
  obtain ⟨g, even, first, second, -⟩ := exists_even_moving_zero hb nonzero
  exact second (by simpa [first, ZModModule.add_self] using commutes g even 0)

/-- The S-box has no affine component. -/
theorem no_affine_component (hb : 2 ≤ b) (generation : Generation S) {α : Word b} (β : Word b →+ ZMod 2) {e : ZMod 2}
    (affine : ∀ y, α ⬝ᵥ y + β (S y) = e) : α = 0 := by
  by_contra nonzero
  have keeps_halves : ∀ g ∈ alternatingGroup (Word b), ∃ c, ∀ y, α ⬝ᵥ g y = α ⬝ᵥ y + c := by
    refine forall_even_of_generation generation (fun u => ⟨_, fun y => dotProduct_add α y u⟩)
      (fun u g key => ⟨-β u, fun y => ?_⟩) (fun g h ⟨c, hg⟩ ⟨c', hh⟩ => ⟨c' + c, fun y => ?_⟩)
      fun g ⟨c, hg⟩ => ⟨-c, fun y => ?_⟩
    · have moved := affine (g y)
      rw [key, map_add] at moved
      linear_combination moved - affine y
    · rw [Perm.mul_apply, hg, hh, add_assoc]
    · rw [eq_add_neg_iff_add_eq, ← hg]
      simp
  obtain ⟨d, hd⟩ := exists_dotProduct_eq_one nonzero
  obtain ⟨g, even, first, -, w, fixed⟩ := exists_even_moving_zero hb (d := d) (by rintro rfl; simp at hd)
  obtain ⟨c, hc⟩ := keeps_halves g even
  have swaps : 1 = c := by simpa [first, hd] using hc 0
  simpa [fixed, ← swaps] using hc w

end OptimalRounds.Sparse
