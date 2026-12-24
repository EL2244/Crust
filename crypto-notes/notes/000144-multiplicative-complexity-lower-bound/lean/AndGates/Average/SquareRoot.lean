import AndGates.Background.Fields
import AndGates.Background.Signs
import Shared.Algebra.Fields.Trace
import Shared.Complexity.Math.F2

/-!
# The square-root bound (Lemma 5.5)

A derivative of `Tr(x ^ 7)` is a quadratic function whose bilinear form has a radical of at most 16 elements. Such a
function is nearly balanced on every large affine subspace.

The paper finds the rank of the form from Lemma 3.2 and quotes the theory of quadratic forms. Here the radical is found
as the set of roots of a polynomial of degree 16, and the sum is bounded by squaring it.
-/

namespace AndGates

open Complexity Finset Signs
open scoped fwdDiff

/-- Let `h` be a quadratic function with the bilinear form `B`. The square of the sum of `(-1) ^ h` over a subspace is at
most the size of the whole space times the size of the radical of `B`. -/
private theorem sq_sum_quadratic_le {G : Type} [AddCommGroup G] [Module 𝔽₂ G] [Fintype G] {h : G → 𝔽₂} {B : G → G → 𝔽₂}
    (polar : ∀ a b, h b + h (a + b) = h 0 + h a + B a b) (add : ∀ a b c, B a (b + c) = B a b + B a c)
    (U : Submodule 𝔽₂ G) [Fintype U] : (∑ a : U, bitSign (h a)) ^ 2 ≤ #{a | ∀ b, B a b = 0} * Fintype.card G := by
  have symm (a b) : B a b = B b a := by
    have := polar a b
    have := polar b a
    grind
  have extend {φ : G → ℝ} (nonneg : ∀ a, 0 ≤ φ a) : ∑ a : U, φ a ≤ ∑ a, φ a :=
    (sum_map univ (.subtype (· ∈ U)) φ).ge.trans (sum_le_univ_sum_of_nonneg nonneg)
  have nonneg (a) : 0 ≤ ∑ b : U, bitSign (B a b) := sum_additive_nonneg fun _ _ => add ..
  calc (∑ a : U, bitSign (h a)) ^ 2
      = ∑ b : U, ∑ a : U, bitSign (h b + h (a + b)) := by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun b _ => (Fintype.sum_equiv (.addRight b) _ _ fun a => bitSign_add ..).symm
    _ = ∑ a : U, bitSign (h 0 + h a) * ∑ b : U, bitSign (B a b) := by
        rw [sum_comm]
        simp only [polar, bitSign_add _ (B _ _), mul_sum]
    -- The inner sums are not negative, so we may drop the signs and let each variable in turn range over everything.
    _ ≤ ∑ a : U, ∑ b : U, bitSign (B a b) :=
        sum_le_sum fun a _ => mul_le_of_le_one_left (nonneg a) (le_of_abs_le (abs_bitSign _).le)
    _ ≤ ∑ a, ∑ b : U, bitSign (B a b) := extend nonneg
    _ = ∑ a : U, ∑ b, bitSign (B a b) := by rw [sum_comm]; simp only [symm]
    _ ≤ ∑ a, ∑ b, bitSign (B a b) := extend fun a => sum_additive_nonneg (add a)
    _ = #{a | ∀ b, B a b = 0} * Fintype.card G := by simp [sum_additive (add _), ← sum_filter]

variable {r : ℕ} (L : BinaryField r)

/-- The bilinear form of the derivative of `Tr(x ^ 7)` in direction `d`. -/
private noncomputable def form (d a b : L) : 𝔽₂ :=
  Algebra.trace 𝔽₂ L
    ((d * a ^ 2 + d ^ 2 * a) * b ^ 4 + (d * a ^ 4 + d ^ 4 * a) * b ^ 2 + (d ^ 2 * a ^ 4 + d ^ 4 * a ^ 2) * b)

/-- Squaring does not change the trace, so all three terms of the form can be made multiples of `b ^ 4`. -/
private theorem form_eq (d a b : L) : form L d a b =
    Algebra.trace 𝔽₂ L ((d ^ 2 * a + (d + d ^ 8) * a ^ 2 + (d ^ 2 + d ^ 16) * a ^ 8 + d ^ 8 * a ^ 16) * b ^ 4) := by
  have square (x y z : L) : Algebra.trace 𝔽₂ L (x + y + z) = Algebra.trace 𝔽₂ L (x + y ^ 2 + (z ^ 2) ^ 2) := by
    have (y : L) : Algebra.trace 𝔽₂ L (y ^ 2) = Algebra.trace 𝔽₂ L y := FiniteField.algebraTrace_pow_card 𝔽₂ L y
    simp only [map_add, this]
  rw [form, square]
  congr 1
  grind

private theorem card_radical_le {d : L} (hd : d ≠ 0) : #{a | ∀ b, form L d a b = 0} ≤ 2 ^ 4 := by
  refine FiniteField.card_le_of_linearized_eq_zero (c := ![d ^ 2, d + d ^ 8, 0, d ^ 2 + d ^ 16, d ^ 8]) one_lt_two
    (fun h => pow_ne_zero 8 hd (congrFun h 4)) fun a ha => FiniteField.eq_of_forall_trace_mul_eq 𝔽₂ fun b => ?_
  have root : Function.Surjective fun b : L => b ^ 2 := surjective_frobenius L 2
  obtain ⟨b, rfl⟩ := root.comp root b
  simpa [form_eq, Fin.sum_univ_succ, ← pow_mul, add_assoc] using (mem_filter.1 ha).2 b

/-- **Lemma 5.5.** On every affine subspace `x + U` of the field with `2 ^ r` elements, the signs of a derivative of
`Tr(x ^ 7)` add up to at most `2 ^ (r/2 + 2)` in absolute value. -/
theorem square_root_bound {d : L} (hd : d ≠ 0) (x : L) (U : Submodule 𝔽₂ L) [Fintype U] :
    (∑ a : U, bitSign (Δ_[d] (fun a => Algebra.trace 𝔽₂ L (a ^ 7)) (x + a))) ^ 2 ≤ 2 ^ (r + 4) := by
  refine (sq_sum_quadratic_le (h := fun a => Δ_[d] (fun a => Algebra.trace 𝔽₂ L (a ^ 7)) (x + a)) (B := form L d)
    (fun a b => ?_) (fun a b c => ?_) U).trans ?_
  · simp only [fwdDiff, form, ← map_add, ← map_sub]
    exact congrArg _ (by grind)
  · simp only [form, ← map_add]
    exact congrArg _ (by grind)
  · rw [L.card_eq, pow_add, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left _ (card_radical_le L hd)

end AndGates
