import AaronsonAmbainis.Basics.Uniform
import AaronsonAmbainis.DisjointSupports

/-!
# Rational degree (Corollary 9.2)

If the two supports cover the cube, then finding a function that vanishes tells which support the input is in.
-/

noncomputable section
namespace AaronsonAmbainis
open scoped Real

/-- **Corollary 9.2, the first bound.** -/
theorem nondeterministic_degree_bound : NondeterministicDegreeBound := by
  intro n A B f p q degree_p support_p degree_q support_q
  obtain ⟨t, depth, vanishes⟩ := find_vanishing (.uniform (Fin n) Bool) ℝ ℝ p q A B (.of_polynomial degree_p)
    (.of_polynomial degree_q) fun x => by grind
  have computes : t.eval = f := funext fun x => by have := vanishes x; grind
  exact computes ▸ t.hasDecisionTree depth

/-- The first bound is at most `5 rdeg(f)³`. If `f = p / q`, then `p` and `q - p` have the supports `f⁻¹(1)` and `f⁻¹(0)`. -/
theorem nondeterministic_le_rational {n d : ℕ} {f : (Fin n → Bool) → Bool} {p q : (Fin n → Bool) → ℝ}
    (degree_p : HasCubeDegreeLE p d) (degree_q : HasCubeDegreeLE q d)
    (quotient : ∀ x, q x ≠ 0 ∧ p x / q x = if f x then 1 else 0) :
    ∃ (A B : ℕ) (a b : (Fin n → Bool) → ℝ), HasCubeDegreeLE a A ∧ (∀ x, a x ≠ 0 ↔ f x = true) ∧
      HasCubeDegreeLE b B ∧ (∀ x, b x ≠ 0 ↔ f x = false) ∧ π ^ 2 * A ^ 2 * B / 2 ≤ 5 * d ^ 3 := by
  have value (x) : p x = if f x then q x else 0 := by simpa using (div_eq_iff (quotient x).1).1 (quotient x).2
  refine ⟨d, d, p, fun x => q x - p x, degree_p, fun x => by simp [value, (quotient x).1],
    degree_q.sub degree_p, fun x => by cases h : f x <;> simp [value, h, (quotient x).1], ?_⟩
  have ten : π ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  linear_combination (d : ℝ) ^ 3 / 2 * ten

/-- **Corollary 9.2, the second bound.** -/
theorem rational_degree_bound : RationalDegreeBound := by
  intro n d f p q degree_p degree_q quotient
  obtain ⟨A, B, a, b, degree_a, support_a, degree_b, support_b, le⟩ := nondeterministic_le_rational degree_p degree_q quotient
  obtain ⟨t, depth, computes⟩ := nondeterministic_degree_bound n A B f a b degree_a support_a degree_b support_b
  exact ⟨t, depth.trans (Nat.floor_le_of_le (by exact_mod_cast le)), computes⟩

end AaronsonAmbainis
