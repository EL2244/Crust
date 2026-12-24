import OneInstance.Solver.SpareRows
import OneInstance.Solver.Trials
import OneInstance.Solver.UniformMatrices

/-!
# Mixing gives a new matrix (Section 2.3)

The solver has only one matrix `H`. But when its spare rows are mixed into the others, a test almost always accepts at
nearly the rate that it would have on new matrices.
-/

noncomputable section
namespace OneInstance
open Matrix

variable {F rows spare columns : Type} [Field F] [Fintype F] [Fintype rows] [Fintype spare] [Fintype columns]
  (T : SystemTest F rows columns) (e : columns → F)

/-- The rate of a trial: the probability that the test accepts a mixture of the one system `(H, H e)`. -/
def rate (H : Matrix (rows ⊕ spare) columns F) : ℝ := (mixed T (H, H *ᵥ e)).mass true

/-- An error that is small compared with `√b` is a small error in the square root. -/
theorem mean_square_of_roots {Ω : Type} {μ : Law Ω} {a : Ω → ℝ} {b c : ℝ} (a_nonneg : ∀ ω, 0 ≤ a ω) (b_nonneg : 0 ≤ b)
    (c_nonneg : 0 ≤ c) (error : (μ.ex fun ω => (a ω - b) ^ 2) ≤ b * c) : (μ.ex fun ω => (√(a ω) - √b) ^ 2) ≤ c := by
  obtain rfl | b_pos := b_nonneg.eq_or_lt
  · have vanishes := (μ.ex_eq_zero_iff fun ω => sq_nonneg (a ω - 0)).1
      (le_antisymm (error.trans (zero_mul c).le) (μ.ex_nonneg _ fun _ => sq_nonneg _))
    refine μ.ex_le_const_support fun ω possible => ?_
    simpa [show a ω = 0 by simpa using vanishes ω possible] using c_nonneg
  · refine le_of_mul_le_mul_left (le_trans ?_ error) b_pos
    rw [← Law.ex_const_mul]
    refine μ.ex_mono fun ω => ?_
    calc b * (√(a ω) - √b) ^ 2
      _ = (0 + √b) ^ 2 * (√(a ω) - √b) ^ 2 := by rw [zero_add, Real.sq_sqrt b_nonneg]
      _ ≤ (√(a ω) + √b) ^ 2 * (√(a ω) - √b) ^ 2 := by gcongr; exact Real.sqrt_nonneg _
      _ = (√(a ω) ^ 2 - √b ^ 2) ^ 2 := by ring
      _ = (a ω - b) ^ 2 := by rw [Real.sq_sqrt b_nonneg, Real.sq_sqrt (a_nonneg ω)]

/-- The square root of the rate differs from its ideal value by at most `q ^ (-r₊)` in mean square. -/
theorem rate_near_idealRate :
    ((unif (Matrix (rows ⊕ spare) columns F)).ex fun H => (√(rate T e H) - √(idealRate T e)) ^ 2)
      ≤ 1 / Fintype.card F ^ Fintype.card spare := by
  let ψ (M : Matrix rows columns F) : ℝ := (T (M, M *ᵥ e)).mass true
  -- Adding equations leaves their solution unchanged.
  have rate_eq (H₁) (H₂ : Matrix spare columns F) :
      rate T e (fromRows H₁ H₂) = (unif (Matrix rows spare F)).ex fun B => ψ (H₁ + B * H₂) := by
    simp only [ψ, add_mulVec, ← mulVec_mulVec]
    rfl
  -- The values of `ψ` lie between 0 and 1, so its variance is at most its mean.
  have variance : (unif _).variance ψ ≤ idealRate T e := by
    rw [Law.variance_eq]
    refine (sub_le_self _ (sq_nonneg _)).trans (Law.ex_mono _ fun M => ?_)
    exact (sq _).le.trans (mul_le_of_le_one_left (Law.mass_nonneg _ _) (Law.mass_le_one _ _))
  refine mean_square_of_roots (a := rate T e) (fun _ => Law.mass_nonneg _ _)
    (Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _) (by positivity) ?_
  rw [ex_unif_fromRows, mul_one_div]
  simp only [rate_eq]
  exact (spare_rows F rows spare columns ψ).trans (by gcongr)

/-- So it is rarely off by more than `x`. -/
theorem pr_rate_off_le {x : ℝ} (x_pos : 0 < x) :
    ((unif (Matrix (rows ⊕ spare) columns F)).pr fun H => x < |√(rate T e H) - √(idealRate T e)|)
      ≤ 1 / Fintype.card F ^ Fintype.card spare / x ^ 2 := calc
  _ ≤ (unif (Matrix (rows ⊕ spare) columns F)).pr fun H => x ^ 2 ≤ (√(rate T e H) - √(idealRate T e)) ^ 2 :=
    Law.pr_mono _ fun _ off => (pow_le_pow_left₀ x_pos.le off.le 2).trans (sq_abs _).le
  _ ≤ _ := (Law.pr_ge_le _ (fun _ => sq_nonneg _) (pow_pos x_pos 2)).trans
    (div_le_div_of_nonneg_right (rate_near_idealRate T e) (sq_nonneg x))

end OneInstance
