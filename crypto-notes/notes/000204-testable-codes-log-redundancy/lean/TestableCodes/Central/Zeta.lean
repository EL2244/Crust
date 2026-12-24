import TestableCodes.Central.Brackets
import TestableCodes.Central.Functionals

/-!
# The obstruction `ζ` (Appendix B, the end of Step 1, and Step 2)

Let `3` divide `m`. The quotient `Gₘ / Gₘ₊₁` consists of the diagonal matrices of trace zero, and in it the three basic
brackets add up to zero. So the sum `ζ = B₀ + B₁ + B₂` measures how far a bracket is from being a bracket of `G` itself.

By the Jacobi identity, every bracket of opposite matrices is a sum of values of the `Bᵢ`. This shows that `ζ = 0` if
`m` is odd.
-/

noncomputable section

namespace TestableCodes.Central
open Finset
open scoped commutatorElement

variable {F : Type} [Field F] {ν k l m n : ℕ} {a b : ZMod 3} {β : G F ν → G F ν → ZMod 2}

/-- The map `ζ = B₀ + B₁ + B₂`. -/
def zeta (β : G F ν → G F ν → ZMod 2) (m : ℕ) (c : F) : ZMod 2 := basic β m 0 c + basic β m 1 c + basic β m 2 c

namespace IsBracket

/-- **If `ζ = 0`, then the brackets with the steps come from a functional on `G`.** It reads two of the three diagonal
entries, and the relation `ζ = 0` accounts for the third. -/
theorem exists_functional_of_zeta [Fintype F] [Alphabet F] (hβ : IsBracket (k + 1) β) (three : 3 ∣ k + 1)
    (le : k + 1 ≤ 3 * ν) (zero : ∀ c, zeta β (k + 1) c = 0) :
    ∃ ψ, IsFunctional (k + 1) ψ ∧ ∀ a x, ∀ h ∈ series _ k, β (elem ν a 1 x) h = ψ ⁅elem ν a 1 x, h⁆ := by
  refine ⟨fun g => basic β (k + 1) 0 (part (k + 1) g 0) + basic β (k + 1) 1 (part (k + 1) g 2),
    ⟨fun hg _ => ?_, fun hg => ?_⟩, fun a x h hh => ?_⟩
  · simp only [part_mul hg le_rfl, hβ.basic_add]
    ring
  · simp only [mem_series_iff.1 hg _ (k + 1) (by omega), hβ.basic_zero, add_zero]
  · have third (c : F) : basic β (k + 1) 0 c + basic β (k + 1) 1 c = basic β (k + 1) 2 c :=
      CharTwo.add_eq_zero.1 (zero c)
    simp only [hβ.step_eq (by omega) (by omega) hh, ite_eq_left three, part_commutator_step hh (by omega) le]
    obtain rfl | rfl | rfl := rows a <;> simp +decide [hβ.basic_zero, third]

variable (hβ : IsBracket m β)
include hβ

/-- **Equation (B.1).** Write the first matrix as a commutator, and use the Jacobi identity. -/
theorem eq_sum_basic (three : 3 ∣ m) (hn : ¬3 ∣ n) (sum : n + l = m) (column : a + n = b) (x y : F) :
    β (elem ν a n x) (elem ν b l y) = ∑ s ∈ range n, basic β m (a + s) (x * y) := by
  induction n, hn using height_induction generalizing l a b x y with
  | one => simpa [← column] using hβ.step_eq_basic three sum x y
  | add i j hi same first second =>
    have back : b + l = a := column ▸ add_add_natCast_eq_self.2 (sum ▸ three)
    rw [Nat.cast_add, ← add_assoc] at column
    calc β (elem ν a (i + j) x) (elem ν b l y)
      _ = β ⁅elem ν a i x, elem ν (a + i) j (1 : F)⁆ (elem ν b l y) := by rw [commutator_elem rfl hi same, mul_one]
      _ = β (elem ν a i x) (elem ν (a + i) (j + l) y) + β (elem ν (a + i) j 1) (elem ν b (l + i) (x * y)) := by
        rw [hβ.jacobi (elem_mem a i x) (elem_mem (a + i) j 1) (elem_mem b l y) sum,
          commutator_elem column (by omega) (by omega), commutator_elem back (by omega) (by omega), one_mul, mul_comm]
      _ = ∑ s ∈ range (i + j), basic β m (a + s) (x * y) := by
        rw [first (by omega) rfl, second (by omega) column]
        simp only [sum_range_add, Nat.cast_add, add_assoc, one_mul]

/-- **If `m` is odd, then `ζ = 0`.** The bracket is symmetric, so (B.1) gives `(m / 3) ζ = 0`. -/
theorem zeta_eq_zero_of_odd (odd : m % 6 = 3) (c : F) : zeta β m c = 0 := by
  have rounds (k : ℕ) : ∑ s ∈ range (3 * k), basic β m s c = k * zeta β m c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_one_mul, zeta]
      simp [sum_range_succ, show (3 : ZMod 3) = 0 by decide]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have column : (n : ZMod 3) = 2 := natCast_eq_two (by omega)
  calc zeta β (n + 1) c
    _ = ((n + 1) / 3 : ℕ) * zeta β (n + 1) c := by
      rw [ZMod.natCast_eq_one_iff_odd.2 (Nat.odd_iff.2 (by omega)), one_mul]
    _ = ∑ s ∈ range n, basic β (n + 1) s c + basic β (n + 1) 2 c := by
      rw [← rounds, Nat.mul_div_cancel' (by omega), sum_range_succ, column]
    _ = β (elem ν 0 n c) (elem ν 2 1 1) + β (elem ν 2 1 1) (elem ν 0 n c) := by
      rw [hβ.eq_sum_basic (n := n) (by omega) (by omega) rfl ((zero_add _).trans column)]
      simp only [zero_add, mul_one]
      rfl
    _ = 0 := by rw [hβ.symm (commutator_mem_series (elem_mem 0 n c) (elem_mem 2 1 1)), CharTwo.add_self_eq_zero]

end IsBracket

end TestableCodes.Central
