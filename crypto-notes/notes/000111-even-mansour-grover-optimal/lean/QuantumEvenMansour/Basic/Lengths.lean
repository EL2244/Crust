import Shared.Probability.Basic
import Shared.LinearAlgebra.Positivity

/-! # Means, lengths and contractions

Inside the proof all amplitudes are real: a complex amplitude is kept as two real ones. -/

noncomputable section
namespace QuantumEvenMansour
open Matrix Finset
open scoped BigOperators
variable {ι κ α Ω Ω' : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype Ω] [Fintype Ω']

/-! ## Means -/

theorem expect_prod_type (f : Ω × Ω' → ℝ) : 𝔼 p, f p = 𝔼 ω, 𝔼 ω', f (ω, ω') := expect_product univ univ f

theorem expect_comp (e : Ω' ≃ Ω) (f : Ω → ℝ) : 𝔼 ω, f (e ω) = 𝔼 ω, f ω := Fintype.expect_equiv e _ _ fun _ => rfl

/-- The expectation under the shared library's uniform law is Mathlib's mean. -/
theorem ex_eq_expect [Nonempty Ω] (f : Ω → ℝ) : (unif Ω).ex f = 𝔼 ω, f ω := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]

theorem pr_eq_expect [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] : (unif Ω).pr E = 𝔼 ω, if E ω then 1 else 0 := by
  rw [Law.pr_eq, ex_eq_expect]

theorem expect_comp_of_uniform [Nonempty Ω] [Nonempty Ω'] {e : Ω' → Ω} (h : law e = unif Ω) (f : Ω → ℝ) :
    𝔼 ω, f (e ω) = 𝔼 ω, f ω := by
  simpa only [ex_eq_expect] using ex_unif_comp h f

/-! ## Lengths -/

/-- The squared length of a vector. -/
def sqLen (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

theorem sqLen_nonneg (v : ι → ℝ) : 0 ≤ sqLen v := sum_nonneg fun _ _ => sq_nonneg _

positivity_lemma sqLen_nonneg

@[simp] theorem sqLen_zero : sqLen (0 : ι → ℝ) = 0 := by simp [sqLen]

theorem sqLen_sub_comm (u v : ι → ℝ) : sqLen (u - v) = sqLen (v - u) :=
  sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem sq_mul_le_of_abs_le_one {a : ℝ} (h : |a| ≤ 1) (x : ℝ) : (a * x) ^ 2 ≤ x ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg x) ((sq_le_one_iff_abs_le_one a).2 h)

theorem sqLen_mul_le {a : ι → ℝ} (h : ∀ i, |a i| ≤ 1) (v : ι → ℝ) : sqLen (fun i => a i * v i) ≤ sqLen v :=
  sum_le_sum fun i _ => sq_mul_le_of_abs_le_one (h i) _

/-- The triangle inequality. -/
theorem sqrt_sqLen_add_le (u v : ι → ℝ) : √(sqLen (u + v)) ≤ √(sqLen u) + √(sqLen v) := by
  simpa [EuclideanSpace.norm_eq, sqLen] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- A linear map of norm at most one. -/
def IsContraction (M : Matrix κ ι ℝ) : Prop := ∀ v, sqLen (M *ᵥ v) ≤ sqLen v

theorem IsContraction.mul {M : Matrix α κ ℝ} {M' : Matrix κ ι ℝ} (h : IsContraction M) (h' : IsContraction M') :
    IsContraction (M * M') := fun v => by
  rw [← mulVec_mulVec]
  exact (h _).trans (h' v)

theorem isContraction_diagonal [DecidableEq ι] {a : ι → ℝ} (h : ∀ i, |a i| ≤ 1) : IsContraction (diagonal a) :=
  fun v => by simpa only [sqLen, mulVec_diagonal] using sqLen_mul_le h v

theorem expect_sqLen (f : Ω → ι → ℝ) : 𝔼 ω : Ω, sqLen (f ω) = ∑ i, 𝔼 ω : Ω, f ω i ^ 2 := expect_sum_comm _ _ _

/-- The triangle inequality for the root mean square. -/
theorem sqrt_expect_sqLen_add_le (f g : Ω → ι → ℝ) :
    √(𝔼 ω : Ω, sqLen (f ω + g ω)) ≤ √(𝔼 ω : Ω, sqLen (f ω)) + √(𝔼 ω : Ω, sqLen (g ω)) := by
  have flat (f : Ω → ι → ℝ) :
      √(𝔼 ω : Ω, sqLen (f ω)) = √(sqLen fun p : Ω × ι => f p.1 p.2) / √(Fintype.card Ω) := by
    rw [← Real.sqrt_div (sqLen_nonneg _), Fintype.expect_eq_sum_div_card]
    simp only [sqLen, Fintype.sum_prod_type]
  rw [flat, flat, flat, ← add_div]
  gcongr
  exact sqrt_sqLen_add_le (fun p : Ω × ι => f p.1 p.2) fun p => g p.1 p.2

/-- The same for a mean over two variables. -/
theorem sqrt_expect_expect_sqLen_add_le (f g : Ω → Ω' → ι → ℝ) :
    √(𝔼 ω : Ω, 𝔼 ω' : Ω', sqLen (f ω ω' + g ω ω')) ≤
      √(𝔼 ω : Ω, 𝔼 ω' : Ω', sqLen (f ω ω')) + √(𝔼 ω : Ω, 𝔼 ω' : Ω', sqLen (g ω ω')) := by
  simpa only [expect_prod_type] using sqrt_expect_sqLen_add_le (fun p : Ω × Ω' => f p.1 p.2) fun p => g p.1 p.2

end QuantumEvenMansour
