import TestableCodes.Central.Brackets

/-!
# The elements `hᵢ` (Appendix B, the computations of Step 5)

Let `m = 6 l`. The commutator `hᵢ` of the opposite matrices `X = 1 + E_{i-1, i}` and `Y = 1 + c t ^ l E_{i, i-1}` has
the diagonal leading part `c t ^ l (E_{i-1, i-1} + E_{i, i})`, of height `3 l`. The three leading parts add up to zero.
We compute two brackets with `hᵢ`: that of `Y`, which will be the class of `hᵢ²`, and that of `hᵢ₊₁`.

Below, `i = a + 1`, and `k = 3 l - 1` is the height of the entry of `Y`.
-/

noncomputable section

namespace TestableCodes.Central
open Tanner.Twists.Periodic
open scoped commutatorElement

variable {F : Type} [Field F] {ν k m : ℕ} {β : G F ν → G F ν → ZMod 2}

variable (ν) in
/-- The element `hᵢ = [X, Y]`. -/
def coroot (k : ℕ) (c : F) (a : ZMod 3) : G F ν := ⁅elem ν a 1 (1 : F), elem ν (a + 1) k c⁆

theorem coroot_mem (k : ℕ) (c : F) (a : ZMod 3) : coroot ν k c a ∈ series _ (k + 1) :=
  commutator_mem_series_succ _ (elem_mem (a + 1) k c)

variable [Fintype F] [Alphabet F]

/-! ## Their entries -/

section
variable (hk : k % 3 = 2) (le : 2 * k + 2 ≤ 3 * ν) (c : F) (a : ZMod 3)
include hk le

theorem part_coroot (b : ZMod 3) : part (k + 1) (coroot ν k c a) b = if b = a + 2 then 0 else c := by
  rw [coroot, part_commutator_step (elem_mem _ k c) hk (by omega), part_elem (by omega) (by omega), ite_eq_left rfl, one_mul]

/-- **The leading parts of `h₀, h₁, h₂` cancel.** -/
theorem prod_coroot_mem : coroot ν k c 0 * (coroot ν k c 1 * coroot ν k c 2) ∈ series _ (k + 2) := by
  refine mem_series_iff.2 fun b n hn => ?_
  simp only [part_mul (coroot_mem k c _) (Nat.le_of_lt_succ hn)]
  obtain low | rfl := Nat.lt_succ_iff_lt_or_eq.1 hn
  · simp only [mem_series_iff.1 (coroot_mem k c _) b n low, add_zero]
  · obtain rfl | rfl | rfl := rows b <;> simp +decide [part_coroot hk le, CharTwo.add_self_eq_zero]

/-- The next term of `hᵢ` is `c t ^ l E_{i-1, i}`, which is opposite to `Y`. We multiply out `hᵢ = X Y X Y`. -/
theorem part_coroot_succ : part (k + 2) (coroot ν k c a) a = c := by
  have rows : ∀ a : ZMod 3, a + 1 ≠ a ∧ a ≠ a + 1 ∧ a + 1 + 2 = a := by decide
  simp only [part, coroot, commutatorElement_def, elem_inv, map_mul, mat_elem (n := 1) (by omega),
    mat_elem (n := k) (by omega)]
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single, Nat.cast_add, Nat.cast_one, natCast_eq_two hk,
    ← add_assoc, rows, ite_true, ite_false, add_zero]
  -- Only one of the terms has the row a and the height k + 2.
  simp only [entry_sub, entry_add, entry_one, entry_single (show k + 2 ≤ 3 * ν by omega), rows, true_and, false_and]
  simp (disch := omega) [ite_eq_left, ite_eq_right]

/-- The leading part of `hᵢ` commutes with `Y`, because it has the same entry in the row and in the column of `Y`. So
their commutator lies one level deeper than the degrees promise. -/
theorem commutator_coroot_mem (y : F) : ⁅elem ν (a + 1) k y, coroot ν k c a⁆ ∈ series _ (2 * k + 2) := by
  have rows : ∀ a : ZMod 3, a + 1 + 2 ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
  refine mem_series_iff.2 fun b n hn => ?_
  obtain low | high := Nat.lt_or_ge n (k + (k + 1))
  · exact mem_series_iff.1 (commutator_mem_series (elem_mem _ k y) (coroot_mem k c a) le_rfl) b n low
  rw [part_commutator (elem_mem _ k y) (coroot_mem k c a), add_natCast_eq_self.2 (show 3 ∣ k + 1 by omega),
    part_elem (by omega) (by omega), natCast_eq_two hk]
  split_ifs with row
  · simp only [row, part_coroot hk le, rows, ite_false, mul_comm, sub_self]
  · simp

end

/-! ## Their brackets -/

namespace IsBracket
variable (hβ : IsBracket (2 * k + 2) β) (hk : k % 3 = 2) (le : 2 * k + 2 ≤ 3 * ν) (c : F) (a : ZMod 3)
include hβ hk le

/-- **The bracket of `Y` and `hᵢ` sees the next term,** since the leading part is diagonal and commutes with `Y`. -/
theorem elem_coroot : β (elem ν (a + 1) k c) (coroot ν k c a) = β (elem ν (a + 1) k c) (elem ν a (k + 2) c) := by
  have column : a + 1 + k = a := by rw [natCast_eq_two hk]; revert a; decide
  have diagonal : DiagonalBelow (k + 2) (coroot ν k c a) := fun b l _ _ =>
    mem_series_iff.1 (coroot_mem k c a) b l (by omega)
  rw [hβ.eq_opposite_entry (by omega) (by omega) (by omega) column diagonal (commutator_coroot_mem hk le c a),
    part_coroot_succ hk le]

/-- **The bracket of `hᵢ` and `hᵢ₊₁`** is `Bᵢ (c²)` plus the bracket of `Y` and `hᵢ`. -/
theorem coroot_coroot : β (coroot ν k c a) (coroot ν k c (a + 1)) =
    basic β (2 * k + 2) a (c * c) + β (elem ν (a + 1) k c) (coroot ν k c a) := by
  have rows : ∀ a : ZMod 3, a + 1 + 2 = a ∧ a + 1 ≠ a := by decide
  have column : a + 1 + k = a := by rw [natCast_eq_two hk, (rows a).1]
  have diagonal (b : ZMod 3) : b + (k + 1 : ℕ) = b := add_natCast_eq_self.2 (by omega)
  have hX := elem_mem (ν := ν) a 1 (1 : F)
  have hY := elem_mem (ν := ν) (a + 1) k c
  have hh := coroot_mem (ν := ν) k c (a + 1)
  -- The commutator with hᵢ₊₁ multiplies the entries of X and Y by c t ^ l.
  have scalesX : part (k + 2) ⁅coroot ν k c (a + 1), elem ν a 1 (1 : F)⁆ a = c := by
    rw [part_commutator hh hX, diagonal, part_elem (by omega) (by omega)]
    simp only [part_coroot hk le, Nat.cast_one, rows, ite_true, ite_false, zero_mul, one_mul, zero_sub, CharTwo.neg_eq]
  have scalesY : part (k + (k + 1)) ⁅elem ν (a + 1) k c, coroot ν k c (a + 1)⁆ (a + 1) = c * c := by
    rw [part_commutator hY hh, diagonal, part_elem (by omega) (by omega)]
    simp only [part_coroot hk le, column, rows, ite_true, ite_false, mul_zero, zero_sub, CharTwo.neg_eq]
  calc β (coroot ν k c a) (coroot ν k c (a + 1))
    _ = β (elem ν a 1 1) ⁅elem ν (a + 1) k c, coroot ν k c (a + 1)⁆ +
        β (elem ν (a + 1) k c) ⁅coroot ν k c (a + 1), elem ν a 1 (1 : F)⁆ := hβ.jacobi hX hY hh (by omega)
    _ = basic β (2 * k + 2) a (c * c) + β (elem ν (a + 1) k c) (elem ν a (k + 2) c) := by
      rw [hβ.step_eq (by omega) (by omega) (commutator_mem_series hY hh le_rfl), ite_eq_left (by omega), scalesY, one_mul,
        hβ.eq_opposite_entry_of_mem (j := k + 2) (by omega) (by omega) (by omega) column (commutator_mem_series hh hX),
        scalesX]
    _ = _ := by rw [hβ.elem_coroot hk le]

end IsBracket

end TestableCodes.Central
