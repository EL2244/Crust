import TestableCodes.Construction.Torus
import TestableCodes.TannerCode.Series

/-!
# Elementary matrices

If `3` does not divide `n`, then the matrices `1 + x E_{a, a + n}` lie in `G`, being iterated commutators of steps. They
multiply by adding their entries `x`, and the torus scales `x` by `α_{a, a + n}`. The remaining entries, whose heights
are multiples of `3`, lie on the diagonal of the `3 × 3` matrix over `F[[t]]`, and the torus fixes them.
-/

noncomputable section

namespace TestableCodes.Central
open Tanner.Twists.Periodic
open scoped commutatorElement

variable {F : Type} [Field F] {ν i j n : ℕ} {a b : ZMod 3} {x y : F} {g h : G F ν}

/-! ## Rows and heights modulo three -/

theorem rows : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem sum_rows (f : ZMod 3 → ZMod 2) : ∑ a, f a = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem add_natCast_eq_self : a + n = a ↔ 3 ∣ n := by rw [add_eq_left, ZMod.natCast_eq_zero_iff]

theorem add_add_natCast_eq_self : a + i + j = a ↔ 3 ∣ i + j := by rw [add_assoc, ← Nat.cast_add, add_natCast_eq_self]

theorem row_ne_column (hn : ¬3 ∣ n) : a ≠ a + n := fun same => hn (add_natCast_eq_self.1 same.symm)

theorem natCast_eq_two (hn : n % 3 = 2) : (n : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, hn, Nat.cast_ofNat]

/-- A height that is not a multiple of `3` is `1`, or the sum of two smaller ones that are congruent. -/
@[elab_as_elim]
theorem height_induction {P : ∀ n, ¬3 ∣ n → Prop} (one : P 1 (by omega))
    (add : ∀ i j (hi : ¬3 ∣ i) (same : i % 3 = j % 3), P i hi → P j (by omega) → P (i + j) (by omega)) (n : ℕ)
    (hn : ¬3 ∣ n) : P n hn := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  obtain rfl | ne := eq_or_ne n 1
  · exact one
  obtain ⟨i, j, rfl, hi, same⟩ : ∃ i j, n = i + j ∧ ¬3 ∣ i ∧ i % 3 = j % 3 := ⟨3 - n % 3, n - (3 - n % 3), by omega⟩
  exact add i j hi same (ih i (by omega) hi) (ih j (by omega) (by omega))

/-! ## The matrices -/

/-- The commutator of `1 + x E_{a, b}` and `1 + y E_{b, c}` is `1 + x y E_{a, c}`, if `a, b, c` differ modulo `3`. -/
theorem mat_commutator (hg : mat g = 1 + single _ a i x) (hh : mat h = 1 + single _ (a + i) j y) (hi : ¬3 ∣ i)
    (same : i % 3 = j % 3) : mat ⁅g, h⁆ = 1 + single _ a (i + j) (x * y) := by
  have near : a + i + j ≠ a + i := mt add_natCast_eq_self.1 (by omega)
  have far : a + i + j ≠ a := mt add_add_natCast_eq_self.1 (by omega)
  have swap : mat (g * h) = (1 + single _ a (i + j) (x * y)) * mat (h * g) := by
    simp only [map_mul, hg, hh, mul_add, add_mul, one_mul, mul_one, single_mul_single, Nat.cast_add, ← add_assoc, near,
      far, ite_true, ite_false, add_zero]
    abel
  rw [show ⁅g, h⁆ = g * h * (h * g)⁻¹ by simp [commutatorElement_def, mul_assoc], map_mul, swap, mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, mul_one]

theorem exists_mat_eq (hn : ¬3 ∣ n) (a : ZMod 3) (x : F) : ∃ g : G F ν, mat g = 1 + single _ a n x := by
  induction n, hn using height_induction generalizing a x with
  | one => exact ⟨u (a + 1) x, by rw [mat_u, add_sub_cancel_right]⟩
  | add i j hi same first second =>
    obtain ⟨g, hg⟩ := first a x
    obtain ⟨h, hh⟩ := second (a + i) 1
    exact ⟨⁅g, h⁆, by rw [mat_commutator hg hh hi same, mul_one]⟩

variable (ν) in
/-- The **elementary matrix** `1 + x E_{a, a + n}`. If `3` divides `n`, we take the identity in its place. -/
def elem (a : ZMod 3) (n : ℕ) (x : F) : G F ν := if hn : 3 ∣ n then 1 else (exists_mat_eq hn a x).choose

theorem elem_of_dvd (hn : 3 ∣ n) : elem ν a n x = 1 := dite_eq_left hn

theorem mat_elem (hn : ¬3 ∣ n) : mat (elem ν a n x) = 1 + single _ a n x := by
  rw [elem, dite_eq_right hn, (exists_mat_eq hn a x).choose_spec]

theorem u_eq_elem (a : ZMod 3) (x : F) : u (a + 1) x = elem ν a 1 x :=
  mat_injective (by rw [mat_u, mat_elem (by omega), add_sub_cancel_right])

theorem elem_mem (a : ZMod 3) (n : ℕ) (x : F) : elem ν a n x ∈ series (G F ν) n := by
  by_cases hn : 3 ∣ n
  · simp [elem_of_dvd hn]
  · simpa [mem_series_iff_vanishesBelow, mat_elem hn] using vanishesBelow_single x

theorem elem_add (a : ZMod 3) (n : ℕ) (x y : F) : elem ν a n (x + y) = elem ν a n x * elem ν a n y := by
  by_cases hn : 3 ∣ n
  · simp [elem_of_dvd hn]
  · refine mat_injective ?_
    simp only [map_mul, mat_elem hn, single_add, mul_add, add_mul, one_mul, mul_one, single_mul_single,
      add_natCast_eq_self, ite_eq_right hn, add_zero, add_assoc]

theorem commutator_elem (column : a + i = b) (hi : ¬3 ∣ i) (same : i % 3 = j % 3) :
    ⁅elem ν a i x, elem ν b j y⁆ = elem ν a (i + j) (x * y) := by
  refine mat_injective ?_
  rw [← column, mat_commutator (mat_elem hi) (mat_elem (by omega)) hi same, mat_elem (by omega)]

theorem part_elem (hn : ¬3 ∣ n) (le : n ≤ 3 * ν) : part n (elem ν a n x) b = if b = a then x else 0 := by
  simp [part, mat_elem hn, entry_single le]

/-! ## The torus -/

theorem smul_elem (τ : Torus F) : τ • elem ν a n x = elem ν a n (root a (a + n) τ * x) := by
  by_cases hn : 3 ∣ n
  · simp only [elem_of_dvd hn, smul_one]
  · exact mat_injective (by simp only [mat_smul, mat_elem hn, map_add, map_one, conjugate_single])

/-- Below the height `n`, the element `g` is diagonal as a `3 × 3` matrix. -/
def DiagonalBelow (n : ℕ) (g : G F ν) : Prop := ∀ a, ∀ l < n, ¬3 ∣ l → part l g a = 0

theorem DiagonalBelow.of_mem (hg : g ∈ series (G F ν) n) : DiagonalBelow n g := fun a l hl _ =>
  mem_series_iff.1 hg a l hl

/-- The torus fixes such an element modulo `Gₙ`. -/
theorem DiagonalBelow.inv_mul_smul_mem (hg : DiagonalBelow n g) (τ : Torus F) : g⁻¹ * τ • g ∈ series (G F ν) n := by
  refine inv_mul_mem_series fun a l hl => ?_
  rw [part, mat_smul, ← map_one (conjugate τ), ← map_sub, entry_conjugate, ← part]
  by_cases diagonal : 3 ∣ l
  · rw [add_natCast_eq_self.2 diagonal, root_self, one_mul]
  · rw [hg a l hl diagonal, mul_zero]

/-! ## Characteristic two -/

variable [CharP F 2]

theorem elem_sq (a : ZMod 3) (n : ℕ) (x : F) : elem ν a n x ^ 2 = 1 := by
  rw [sq, ← elem_add, CharTwo.add_self_eq_zero, ← mul_eq_left (a := elem ν a n 0), ← elem_add, add_zero]

theorem elem_inv (a : ZMod 3) (n : ℕ) (x : F) : (elem ν a n x)⁻¹ = elem ν a n x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, elem_sq])

/-- Three elementary matrices clear the entries of height `n` that are off the diagonal. -/
theorem DiagonalBelow.clear (hg : DiagonalBelow n g) (le : n ≤ 3 * ν) :
    let e (a : ZMod 3) := elem ν a n (part n g a)
    DiagonalBelow (n + 1) (e 0 * (e 1 * (e 2 * g))) := fun a l hl off => by
  simp only [part_mul (elem_mem _ n _) (Nat.le_of_lt_succ hl)]
  obtain low | rfl := Nat.lt_succ_iff_lt_or_eq.1 hl
  · simp only [mem_series_iff.1 (elem_mem _ n _) a l low, hg a l low off, add_zero]
  · obtain rfl | rfl | rfl := rows a <;> simp +decide [part_elem off le, CharTwo.add_self_eq_zero]

/-- The bracket of `x E_{a, a + 1}` with the opposite entry `y E_{a + 1, a + 3 l}` is the diagonal matrix
`x y t ^ l (E_{a, a} + E_{a + 1, a + 1})`. The other entries of that height commute with it. -/
theorem part_commutator_step (hg : g ∈ series (G F ν) n) (hn : n % 3 = 2) (le : n < 3 * ν) (b : ZMod 3) :
    part (n + 1) ⁅elem ν a 1 x, g⁆ b = if b = a + 2 then 0 else x * part n g (a + 1) := by
  have rows : ∀ a b : ZMod 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rw [part_commutator (elem_mem a 1 x) hg, part_elem (by omega) (by omega), part_elem (by omega) (by omega),
    natCast_eq_two hn]
  obtain rfl | rfl | rfl := rows a b <;> simp +decide [add_assoc, CharTwo.neg_eq, mul_comm]

end TestableCodes.Central
