import BraidConjugacy.Algorithms.Relax
import BraidConjugacy.Loops.Boundary
import BraidConjugacy.Loops.Tree
import BraidConjugacy.Circle.Crossings
import BraidConjugacy.Circle.Tactic

/-!
# A simple loop has an inside and an outside

This is the Jordan curve theorem for loops in the plane with pegs. It is enough to prove it for round loops, where it is
a statement about the place at which a word first changes from the letters inside to those outside.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup

variable {lo k n : ℕ} {x z : F}

theorem exists_first_exit (a b : ℕ) (h : x ∉ Fr a b) : ∃ u ∈ Fr a b, dir (u⁻¹ * x) ≤ 2 * a ∨ 2 * b < dir (u⁻¹ * x) := by
  induction x using letter_induction with
  | one => exact absurd (one_mem _) h
  | cons l x hx ih =>
    by_cases hl : a ≤ l.1 ∧ l.1 < b
    · have mem : (mk [l] : F) ∈ Fr a b := mk_mem_Fr (by simpa using hl)
      obtain ⟨u, hu, e⟩ := ih fun k => h (mul_mem mem k)
      exact ⟨mk [l] * u, mul_mem mem hu, by rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [inv_one, one_mul, dir_letter_mul.2 hx]
      obtain ⟨i, _ | _⟩ := l <;> simp only [side_true, side_false] at hl ⊢ <;> omega

theorem around_inv_lt (h : 2 * k < dir x) : (around lo k)⁻¹ < x :=
  lt_of_dir_lt (by have := dir_of_mem_Fr (inv_mem (around_mem_Fr (le_refl lo) (le_refl k))); omega)

/-- A loop that starts inside a round loop and does not cross it stays inside. -/
theorem mem_inside_of_apart (lt : lo < k) (le : k ≤ n) (hx : x ∈ Fr lo n) (h : Apart (around lo k) x)
    (h₁ : around lo k < x) (h₂ : x < (around lo k)⁻¹) : x ∈ Fr lo k := Classical.byContradiction fun out => by
  obtain ⟨u, hu, e⟩ := exists_first_exit lo k out
  have ne : dir (u⁻¹ * x) ≠ 0 := fun i => out (inv_mul_eq_one.1 (dir_eq_zero.1 i) ▸ hu)
  have := dir_of_mem_Fr (mul_mem (inv_mem (Fr_mono le_rfl le hu)) hx)
  have exit : (around lo k)⁻¹ < u⁻¹ * x := around_inv_lt (by omega)
  obtain i | i := (le_around_inv (inv_mem hu)).lt_or_eq
  · refine h.inv_left u⁻¹ (mem_crossings.2 (.inl ⟨one_lt_of_ne fun j => ?_, i, exit⟩))
    exact lt_asymm h₂ (by rwa [j, one_mul] at exit)
  · have := CircularGroup.cyc_mul (around lo k) (.inl ⟨one_lt_of_lt h₂, exit⟩)
    rw [i, mul_one, mul_inv_cancel, mul_inv_cancel_left] at this
    exact this.elim (not_lt_of_ge (one_le_loop _) ·.1) (·.elim (lt_asymm h₁ ·.2) (lt_asymm h₁ ·.1))

/-- A loop that starts and ends to the right of a round loop and does not cross it stays to its right. -/
theorem mem_outside_of_apart (lt : lo < k) (hx : x ∈ Fr lo n) (h : Apart (around lo k) x)
    (h₁ : (around lo k)⁻¹ < x) (h₂ : (around lo k)⁻¹ < x⁻¹) : x ∈ Fr k n := Classical.byContradiction fun out => by
  obtain ⟨u, hu, e⟩ := exists_first_exit k n out
  have ne : u⁻¹ * x ≠ 1 := fun i => out (inv_mul_eq_one.1 i ▸ hu)
  have mem := mul_mem (inv_mem (Fr_mono lt.le le_rfl hu)) hx
  have := dir_of_mem_Fr mem
  have exit : u⁻¹ * x ≤ (around lo k)⁻¹ := le_around_inv_of_dir mem (by omega)
  have : dir u⁻¹ ≠ 0 := fun i => not_lt_of_ge exit (by rwa [dir_eq_zero.1 i, one_mul])
  have start : (around lo k)⁻¹ < u⁻¹ := around_inv_lt (by have := dir_of_mem_Fr (inv_mem hu); omega)
  obtain i | i := exit.lt_or_eq
  · exact h.inv_left u⁻¹ (mem_crossings.2 (.inr ⟨one_lt_of_ne ne, i, start⟩))
  · have := CircularGroup.cyc_mul (around lo k) (.inl ⟨one_lt_of_ne (i ▸ ne), start⟩)
    rw [mul_one, mul_inv_cancel, eq_mul_inv_of_mul_eq i, mul_inv_cancel_left] at this
    have h₂ := (le_around_inv (around_mem_Fr (le_refl lo) (le_refl k))).trans_lt h₂
    exact this.elim (not_lt_of_ge (one_le_loop _) ·.1) (·.elim (lt_asymm h₂ ·.2) (lt_asymm h₂ ·.1))

/-- The ends of two disjoint loops do not alternate at the base point. -/
theorem not_cross_ends (hx : IsLoop n x) (hz : z ∈ Fr 0 n) (h : Apart x z) : ¬ Cross x x⁻¹ z z⁻¹ := by
  obtain ⟨β, hβ, k, pos, le, e⟩ := hx.exists_braid
  obtain ⟨z, rfl⟩ := MulAction.surjective β z
  replace hz : z ∈ Fr 0 n := by simpa using smul_mem_Fr (inv_mem hβ) hz
  have key (h : Apart (around 0 k) z) :
      ¬ Cross (around 0 k) (around 0 k)⁻¹ z z⁻¹ ∧ ¬ Cross (around 0 k)⁻¹ (around 0 k) z z⁻¹ := by
    have both {z : F} (hz : z ∈ Fr 0 n) (h : Apart (around 0 k) z) (h₁ : around 0 k < z) (h₂ : z < (around 0 k)⁻¹) :
        around 0 k ≤ z⁻¹ ∧ z⁻¹ ≤ (around 0 k)⁻¹ :=
      have := inv_mem (mem_inside_of_apart pos le hz h h₁ h₂)
      ⟨around_le this (inv_ne_one.2 (one_lt_of_lt h₁).ne'), le_around_inv this⟩
    have h₁ := both hz h
    have h₂ := both (inv_mem hz) h.inv_right
    have h₃ := le_around_inv (around_mem_Fr (le_refl 0) (le_refl k))
    rw [inv_inv] at h₂
    by_picture [h₃, h₁, h₂]
  obtain rfl | rfl := e
  · simpa only [← smul_inv', Braid.cross_smul] using (key (β.apart_smul.1 h)).1
  · simpa only [← smul_inv', inv_inv, Braid.cross_smul] using (key (β.apart_smul.1 (by simpa using h.inv_left))).2

end BraidConjugacy.Rotation
