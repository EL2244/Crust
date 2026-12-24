import Shared.Probability.Concentration.Jensen

/-!
# The product of the factors (Step 3 of Section 8.2)

Each of some nonnegative factors is at most `g` plus a deviation of mean zero and size at most `d`. Their product has
the largest mean if they are all equal, and take the values `g + d` and `g - d` equally often.
-/

noncomputable section
namespace EarlyWarning.Failure

/-- The mean of the `m`-th powers of `g + d` and `g - d`, where a negative number counts as zero. -/
def meanPower (m : ℕ) (g d : ℝ) : ℝ := (max 0 (g + d) ^ m + max 0 (g - d) ^ m) / 2

variable {Λ ι : Type} (μ : Law Λ) {g d : ℝ}

/-- A power is convex, so it lies below its chord. -/
theorem ex_pow_le {X D : Λ → ℝ} (nonneg : ∀ a, 0 ≤ X a) (le : ∀ a, X a ≤ g + D a) (mean : μ.ex D = 0) (small : ∀ a, |D a| ≤ d)
    (m : ℕ) : (μ.ex fun a => X a ^ m) ≤ meanPower m g d := by
  have chord (a : Λ) : X a ^ m ≤ (1 + D a / d) / 2 * max 0 (g + d) ^ m + (1 - D a / d) / 2 * max 0 (g - d) ^ m := by
    have d0 : 0 ≤ d := (abs_nonneg _).trans (small a)
    have ratio : |D a / d| ≤ 1 := by rw [abs_div, abs_of_nonneg d0]; exact div_le_one_of_le₀ (small a) d0
    have back : D a / d * d = D a := div_mul_cancel_of_imp fun zero => abs_nonpos_iff.1 (zero ▸ small a)
    generalize D a / d = s at ratio back ⊢
    have up : 0 ≤ (1 + s) / 2 := by linarith [(abs_le.1 ratio).1]
    have down : 0 ≤ (1 - s) / 2 := by linarith [(abs_le.1 ratio).2]
    refine le_trans (pow_le_pow_left₀ (nonneg a) ?_ m)
      ((convexOn_pow m).2 (le_max_left 0 (g + d)) (le_max_left 0 (g - d)) up down (by ring))
    simp only [smul_eq_mul]
    linarith [le a, mul_le_mul_of_nonneg_left (le_max_right 0 (g + d)) up,
      mul_le_mul_of_nonneg_left (le_max_right 0 (g - d)) down]
  refine (μ.ex_mono chord).trans_eq ?_
  simp only [Law.ex_add, Law.ex_sub, Law.ex_mul_const, Law.ex_div_const, Law.ex_const, mean, meanPower]
  ring

/-- By Hölder's inequality, the same bound holds for a product of `m` such factors. -/
theorem ex_prod_le [Fintype ι] [Nonempty ι] {X D : ι → Λ → ℝ} (nonneg : ∀ i a, 0 ≤ X i a) (le : ∀ i a, X i a ≤ g + D i a)
    (mean : ∀ i, μ.ex (D i) = 0) (small : ∀ i a, |D i a| ≤ d) :
    (μ.ex fun a => ∏ i, X i a) ≤ meanPower (Fintype.card ι) g d := by
  have power (i : ι) := ex_pow_le μ (nonneg i) (le i) (mean i) (small i) (Fintype.card ι)
  have power_nonneg (i : ι) := μ.ex_nonneg _ fun a => pow_nonneg (nonneg i a) (Fintype.card ι)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) ((power_nonneg i).trans (power i)) ?_
  exact (μ.holder_prod Finset.univ X fun i _ a _ => nonneg i a).trans
    ((Finset.prod_le_prod₀ (fun i _ => power_nonneg i) fun i _ => power i).trans_eq (Finset.prod_const _))

end EarlyWarning.Failure
