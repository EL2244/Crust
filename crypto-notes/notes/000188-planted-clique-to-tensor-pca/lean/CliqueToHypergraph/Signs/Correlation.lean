import CliqueToHypergraph.Signs.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Weakly correlated inputs give weakly correlated scores (for Lemma 5.3)

The bound does not grow with the number of signs. The proof expands the score in products of centered signs, in which
basis the correlation is diagonal.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {ι : Type} [Fintype ι]

/-- The mean of a function of independent signs is a multilinear polynomial in their means, around any center `η`. -/
private theorem exists_expansion (φ : (ι → Bool) → ℝ) (η : ι → ℝ) : ∃ c : Finset ι → ℝ,
    ∀ m : ι → ℝ, (∀ i, |m i| ≤ 1) → (signs m).ex φ = ∑ S, c S * ∏ i ∈ S, (m i - η i) := by
  classical
  refine ⟨fun S => ∑ y, φ y * ((∏ i ∈ S, sgn (y i) / 2) * ∏ i ∈ univ \ S, (1 + sgn (y i) * η i) / 2), fun m hm => ?_⟩
  have mass (i : ι) (b : Bool) : (randomSign (m i)).mass b = sgn b / 2 * (m i - η i) + (1 + sgn b * η i) / 2 := by
    rw [Law.mass_def, Law.pr_eq, ex_randomSign, clip_of_abs_le (hm i)]
    cases b <;> simp <;> ring
  simp only [sum_mul]
  rw [Law.ex_eq_sum_mass, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [signs, Law.mass_pi, mass, prod_add, powerset_univ, sum_mul, prod_mul_distrib]
  exact sum_congr rfl fun S _ => by ring

/-- Different monomials in independent centered variables are uncorrelated. -/
private theorem ex_polynomial_mul {Ω : Type} (μ : ι → Law Ω) (c : Finset ι → ℝ) (a b : ι → Ω → ℝ)
    (ha : ∀ i, (μ i).ex (a i) = 0) (hb : ∀ i, (μ i).ex (b i) = 0) :
    ((Law.pi μ).ex fun ω => (∑ S, c S * ∏ i ∈ S, a i (ω i)) * ∑ S, c S * ∏ i ∈ S, b i (ω i))
      = ∑ S, c S ^ 2 * ∏ i ∈ S, (μ i).ex fun ω => a i ω * b i ω := by
  classical
  simp only [sum_mul_sum, Law.ex_sum, mul_mul_mul_comm (c _), Law.ex_const_mul]
  refine sum_congr rfl fun S _ => (sum_eq_single_of_mem S (mem_univ _) fun T _ ne => ?_).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.ext ne)
    have split := Law.ex_pi_prod μ fun i ω => (if i ∈ S then a i ω else 1) * if i ∈ T then b i ω else 1
    simp only [prod_mul_distrib, prod_ite_mem, univ_inter] at split
    rw [split, prod_eq_zero (mem_univ i), mul_zero]
    by_cases hS : i ∈ S
    · simpa only [hS, show i ∉ T by tauto, ite_true, ite_false, mul_one] using ha i
    · simpa only [hS, show i ∈ T by tauto, ite_true, ite_false, one_mul] using hb i
  · simp only [← prod_mul_distrib, pow_two]
    exact congrArg _ (Law.ex_pi_prod_finset μ S fun i ω => a i ω * b i ω)

/-- Let the pairs of means `(m i, m' i)` be independent, with the same expectations `η i` and with
covariances at most `γ`. Then the mean values of a bounded function under `m` and under `m'` have covariance at most
`2 γ`. -/
theorem ex_signs_mul_ex_signs_le {Ω : Type} (μ : ι → Law Ω) (m m' : ι → Ω → ℝ) {η : ι → ℝ} {γ : ℝ}
    {φ : (ι → Bool) → ℝ} (hφ : ∀ y, |φ y| ≤ 1) (hm : ∀ i ω, |m i ω| ≤ 1) (hm' : ∀ i ω, |m' i ω| ≤ 1)
    (mean : ∀ i, (μ i).ex (m i) = η i) (mean' : ∀ i, (μ i).ex (m' i) = η i) (hη : ∀ i, |η i| ≤ 1 / 2) (hγ : 0 ≤ γ)
    (weak : ∀ i, |(μ i).covariance (m i) (m' i)| ≤ γ) :
    ((Law.pi μ).ex fun ω => (signs fun i => m i (ω i)).ex φ * (signs fun i => m' i (ω i)).ex φ)
      ≤ (signs η).ex φ ^ 2 + 2 * γ := by
  classical
  obtain large | small := le_total 1 (2 * γ)
  · refine Law.ex_le_const _ fun ω => (le_abs_self _).trans (le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_ large))
    rw [abs_mul]
    exact mul_le_one₀ (Law.abs_ex_le_const _ hφ) (abs_nonneg _) (Law.abs_ex_le_const _ hφ)
  have hη₁ (i : ι) : |η i| ≤ 1 := (hη i).trans (by norm_num)
  have spread (i : ι) : 1 / 2 ≤ 1 - η i ^ 2 := by
    linarith [sq_abs (η i), pow_le_pow_left₀ (abs_nonneg _) (hη i) 2]
  obtain ⟨c, expand⟩ := exists_expansion φ η
  have constant : (signs η).ex φ = c ∅ := by
    rw [expand η hη₁, sum_eq_single_of_mem ∅ (mem_univ _) fun S _ ne => by simp [ne], prod_empty, mul_one]
  -- Parseval's identity is the case in which both means are the signs themselves.
  have parseval : ∑ S, c S ^ 2 * ∏ i ∈ S, (1 - η i ^ 2) ≤ 1 := by
    have moment (i : ι) : ((randomSign (η i)).ex fun b => sgn b - η i) = 0 ∧
        ((randomSign (η i)).ex fun b => (sgn b - η i) * (sgn b - η i)) = 1 - η i ^ 2 := by
      simp only [ex_randomSign, clip_of_abs_le (hη₁ i), sgn_true, sgn_false]
      constructor <;> ring
    have := ex_polynomial_mul _ c _ _ (fun i => (moment i).1) fun i => (moment i).1
    simp only [fun i => (moment i).2] at this
    refine this.ge.trans (Law.ex_le_const _ fun y => ?_)
    rw [← expand (fun i => sgn (y i)) fun _ => (abs_sgn _).le, signs_sgn, Law.ex_pure, ← abs_mul_abs_self]
    exact mul_le_one₀ (hφ y) (abs_nonneg _) (hφ y)
  have term (S : Finset ι) : c S ^ 2 * ∏ i ∈ S, (μ i).covariance (m i) (m' i)
      ≤ (if S = ∅ then c S ^ 2 else 0) + 2 * γ * (c S ^ 2 * ∏ i ∈ S, (1 - η i ^ 2)) := by
    split_ifs with empty
    · simp only [empty, prod_empty, mul_one]; exact le_add_of_nonneg_right (by positivity)
    rw [zero_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc _ ≤ ∏ i ∈ S, |(μ i).covariance (m i) (m' i)| := (le_abs_self _).trans_eq (abs_prod _ _)
      _ ≤ ∏ i ∈ S, 2 * γ * (1 - η i ^ 2) := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          linarith [weak i, mul_le_mul_of_nonneg_left (spread i) hγ]
      _ ≤ _ := by
          rw [prod_mul_distrib, prod_const]
          exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by linarith) small (mt card_eq_zero.1 empty))
            (prod_nonneg fun i _ => by linarith [spread i])
  calc _ = ∑ S, c S ^ 2 * ∏ i ∈ S, (μ i).covariance (m i) (m' i) := by
        simp only [Law.covariance, mean, mean']
        rw [← ex_polynomial_mul μ c (fun i ω => m i ω - η i) (fun i ω => m' i ω - η i)
          (fun i => by rw [Law.ex_sub, Law.ex_const, mean, sub_self])
          fun i => by rw [Law.ex_sub, Law.ex_const, mean', sub_self]]
        exact Law.ex_congr _ fun ω => by rw [expand _ fun i => hm i _, expand _ fun i => hm' i _]
    _ ≤ _ := sum_le_sum fun S _ => term S
    _ ≤ _ := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, constant]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by linarith) parseval)

end CliqueToHypergraph
