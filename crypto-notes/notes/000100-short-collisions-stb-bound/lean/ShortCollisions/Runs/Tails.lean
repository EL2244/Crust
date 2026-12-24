import ShortCollisions.Runs.Counting
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Estimates

/-!
# The price of conditioning

Conditioning on an event of probability `e⁻ˢ` adds at most `s` to the mean of a variable with an exponential tail. If the
variable is chosen with hindsight, the price goes up by the length of the hint that chooses it. A hint is a set of items from a
finite type `H`, and each item costs `ln |H|`; this takes the place of the paper's prefix-free codes.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Γ H : Type} [Finite Ω] [Nonempty Ω] [Fintype H] {X Y : Ω → ℝ} {μ : Law Ω} {s L : ℝ}

/-- `E exp X ≤ 1` for a uniform oracle. -/
def ExpTail (X : Ω → ℝ) : Prop := ((unif Ω).ex fun F => exp (X F)) ≤ 1

/-- The law `μ` has density at most `exp s` with respect to the uniform law. -/
def Dense (μ : Law Ω) (s : ℝ) : Prop := ∀ φ : Ω → ℝ, (∀ F, 0 ≤ φ F) → μ.ex φ ≤ exp s * (unif Ω).ex φ

theorem ExpTail.mono (h : ExpTail Y) (le : ∀ F, X F ≤ Y F) : ExpTail X :=
  (Law.ex_mono _ fun F => exp_le_exp.2 (le F)).trans h

/-- An average of variables with exponential tails has one, however they are correlated. -/
theorem ExpTail.average (ν : Law Γ) {X : Γ → Ω → ℝ} (h : ∀ γ, ExpTail (X γ)) : ExpTail fun F => ν.ex (X · F) :=
  (Law.ex_mono _ fun _ => ν.jensen_exp _).trans ((Law.ex_comm _ _ _).le.trans (ν.ex_le_const h))

theorem ExpTail.pr_le (h : ExpTail X) (z : ℝ) : ((unif Ω).pr fun F => z ≤ X F) ≤ exp (-z) := by
  simp only [← exp_le_exp (x := z)]
  exact (Law.pr_ge_le _ (fun F => (exp_pos (X F)).le) (exp_pos z)).trans (by rw [exp_neg, ← one_div]; gcongr; exact h)

theorem dense_cond {W : Ω → Prop} (likely : exp (-s) ≤ (unif Ω).pr W) : Dense ((unif Ω).cond W) s := fun φ nonneg => by
  classical
  rw [Law.ex_cond ((exp_pos _).trans_le likely), mul_comm, ← div_inv_eq_mul, ← exp_neg]
  exact div_le_div₀ (Law.ex_nonneg _ _ nonneg) (Law.ex_mono _ fun F => by split_ifs; exacts [le_rfl, nonneg F])
    (exp_pos _) likely

/-- Kraft's inequality for hints. -/
theorem kraft (small : card H ≤ exp L) (hints : Finset (H → Prop)) : ∑ τ ∈ hints, exp (-(L * count τ)) ≤ exp 1 := by
  classical
  calc ∑ τ ∈ hints, exp (-(L * count τ)) ≤ ∑ τ : H → Prop, exp (-(L * count τ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (exp_pos _).le
    _ = ∏ _x : H, ∑ p : Prop, exp (-(L * ind p)) := by
        simp only [count, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
        rw [Finset.prod_univ_sum, piFinset_univ]
    _ = (1 + exp (-L)) ^ card H := by simp [add_comm]
    _ ≤ exp (card H * exp (-L)) := one_add_pow_le_exp_mul (by linarith [exp_pos (-L)]) _
    _ ≤ exp 1 := by rwa [exp_le_exp, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]

/-- A variable that is chosen with hindsight keeps its tail, once the length of the hint is subtracted. -/
theorem ExpTail.hint {X : (H → Prop) → Ω → ℝ} (h : ∀ τ, ExpTail (X τ)) (small : card H ≤ exp L) (σ : Ω → H → Prop) :
    ExpTail fun F => X (σ F) F - L * count (σ F) - 1 := by
  classical
  calc ((unif Ω).ex fun F => exp (X (σ F) F - L * count (σ F) - 1))
      ≤ (unif Ω).ex fun F => ∑ τ : H → Prop, exp (-(L * count τ)) / exp 1 * exp (X τ F) := Law.ex_mono _ fun F => by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun τ => exp (-(L * count τ)) / exp 1 * exp (X τ F))
          (fun _ _ => by positivity) (Finset.mem_univ (σ F)))
        simp only [← exp_sub, ← exp_add]; congr 1; ring
    _ ≤ ∑ τ : H → Prop, exp (-(L * count τ)) / exp 1 := by
        rw [Law.ex_sum]
        exact Finset.sum_le_sum fun τ _ => by rw [Law.ex_const_mul]; exact mul_le_of_le_one_right (by positivity) (h τ)
    _ ≤ 1 := by rw [← Finset.sum_div, div_le_one (exp_pos _)]; exact kraft small _

/-- The union bound over all hints. -/
theorem ExpTail.pr_exists_hint {X : (H → Prop) → Ω → ℝ} (h : ∀ τ, ExpTail (X τ)) (small : card H ≤ exp L) (z : ℝ) :
    ((unif Ω).pr fun F => ∃ τ, z + 1 + L * count τ ≤ X τ F) ≤ exp (-z) :=
  le_trans (Law.pr_mono _ fun _ some => by linarith [Classical.epsilon_spec some])
    ((ExpTail.hint h small fun F => Classical.epsilon fun τ => z + 1 + L * count τ ≤ X τ F).pr_le z)

theorem Dense.ex_le (dense : Dense μ s) (h : ExpTail X) : μ.ex X ≤ s :=
  exp_le_exp.1 ((μ.jensen_exp X).trans ((dense _ fun _ => (exp_pos _).le).trans (mul_le_of_le_one_right (exp_pos _).le h)))

/-- **Change of measure.** -/
theorem Dense.change_of_measure (dense : Dense μ s) {X Y : (H → Prop) → Ω → ℝ} (h : ∀ τ, ExpTail fun F => X τ F - Y τ F)
    (small : card H ≤ exp L) (σ : Ω → H → Prop) :
    (μ.ex fun F => X (σ F) F) ≤ (μ.ex fun F => Y (σ F) F) + s + L * (μ.ex fun F => count (σ F)) + 1 := by
  have := dense.ex_le (ExpTail.hint h small σ)
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_const] at this
  linarith

end ShortCollisions
