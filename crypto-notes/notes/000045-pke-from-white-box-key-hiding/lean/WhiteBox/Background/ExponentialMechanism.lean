import Shared.Probability.Duality.Weights

/-!
# The exponential mechanism

McSherry and Talwar choose a candidate with a probability that falls exponentially with its loss. The choice is nearly the
best, and its distribution hardly moves when all losses change a little.
-/

noncomputable section
namespace WhiteBox
open Real

variable {ι : Type} [Fintype ι] [Nonempty ι] {κ : ℝ}

/-- The law that gives `i` a probability proportional to `exp (-κ · loss i)`. -/
def exponentialMechanism (κ : ℝ) (loss : ι → ℝ) : Law ι := (unif ι).hedge κ loss

/-- It is insensitive to the losses. -/
theorem statDist_exponentialMechanism_le (hκ : 0 ≤ κ) {loss loss' : ι → ℝ} {d : ℝ} (close : ∀ i, |loss i - loss' i| ≤ d) :
    statDist (exponentialMechanism κ loss) (exponentialMechanism κ loss') ≤ 2 * κ * d := by
  classical
  refine (close_of_pr_le fun E => ?_).statDist_le
  -- The weight of the event, and the total weight, each change by a factor of at most `exp (κ d)`.
  have kept : exp (-(κ * d) - κ * d) * (exponentialMechanism κ loss).pr E ≤ (exponentialMechanism κ loss').pr E := by
    simp only [exponentialMechanism, Law.pr_eq, Law.ex_hedge, exp_sub, div_mul_div_comm, ← Law.ex_const_mul, ← mul_assoc,
      ← exp_add]
    refine div_le_div₀ (Law.ex_nonneg _ _ fun _ => by positivity) ?_ (Law.ex_pos _ fun _ => exp_pos _) ?_ <;>
      gcongr with i <;> nlinarith [abs_le.1 (close i)]
  have small : 0 ≤ κ * d := mul_nonneg hκ ((abs_nonneg _).trans (close (Classical.arbitrary ι)))
  nlinarith [add_one_le_exp (-(κ * d) - κ * d), (exponentialMechanism κ loss).pr_nonneg E,
    (exponentialMechanism κ loss).pr_le_one E]

/-- It rarely does much worse than any given candidate. -/
theorem pr_exponentialMechanism_le (hκ : 0 ≤ κ) (loss : ι → ℝ) (best : ι) (ε : ℝ) :
    ((exponentialMechanism κ loss).pr fun i => loss best + ε < loss i) ≤ Fintype.card ι * exp (-(κ * ε)) := by
  rw [exponentialMechanism, Law.pr_eq, Law.ex_hedge]
  calc _ ≤ exp (-κ * loss best + -(κ * ε)) / ((unif ι).mass best * exp (-κ * loss best)) := by
        refine div_le_div₀ (exp_nonneg _) (Law.ex_le_const _ fun i => ?_) (by rw [mass_unif]; positivity)
          ((unif ι).mass_mul_le_ex (fun i => exp_nonneg (-κ * loss i)) best)
        split_ifs with worse
        · rw [mul_one, exp_le_exp]
          nlinarith
        · exact (mul_zero _).trans_le (exp_nonneg _)
    _ = _ := by rw [mass_unif, exp_add]; field_simp

end WhiteBox
