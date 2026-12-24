import Foundations.Prob.Moments

/-! Sums of products of independent uniform bits and their bias. -/

noncomputable section

namespace Pke

theorem F2.sign_sum {ι : Type} (s : Finset ι) (b : ι → F2) : F2.sign (∑ i ∈ s, b i) = ∏ i ∈ s, F2.sign (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, F2.sign_add, ih]

/-- Adding a function of fresh coins to a uniform group element does not change expectations. -/
theorem ex_unif_add {Ω Ξ : Type} [AddGroup Ω] [Finite Ω] [Finite Ξ] [Nonempty Ξ] (s : Ξ → Ω) (φ : Ω → ℝ) :
    (unif Ω).ex φ = (unif Ω).ex fun ω => (unif Ξ).ex fun ξ => φ (ω + s ξ) := by
  have shift (ξ : Ξ) : ((unif Ω).ex fun ω => φ (ω + s ξ)) = (unif Ω).ex φ :=
    congrArg (·.ex φ) (law_add_right (s ξ))
  simp only [Law.ex_comm (unif Ω), shift, Law.ex_const]

/-- For independent bits, the bias of the sum equals the product of the individual biases. -/
theorem ex_sign_sum {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] (b : ι → Ω → F2) :
    ((unif (ι → Ω)).ex fun ω => F2.sign (∑ i, b i (ω i))) = ∏ i, (unif Ω).ex fun a => F2.sign (b i a) := by
  simp only [F2.sign_sum, ← ex_unif_prod (Ω := fun _ : ι => Ω)]

theorem ex_sign_mul_add (a b : F2) : ((unif F2).ex fun y => F2.sign (a * (b + y))) = if a = 1 then 0 else 1 := by
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
    simp [ex_unif_F2, CharTwo.add_self_eq_zero]

/-- The bias of the product of two independent uniform bits is one half. -/
theorem ex_sign_add_mul_add (a b : F2) : ((unif (F2 × F2)).ex fun y => F2.sign ((a + y.1) * (b + y.2))) = 1 / 2 := by
  simp only [ex_unif_pair, ex_sign_mul_add, ex_unif_F2 fun y => if a + y = 1 then (0 : ℝ) else 1]
  rcases F2.eq_zero_or_one a with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]

end Pke
