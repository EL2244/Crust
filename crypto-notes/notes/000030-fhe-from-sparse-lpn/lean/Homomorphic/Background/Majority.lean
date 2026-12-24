import Homomorphic.Background.Vectors
import Shared.Complexity.Circuit.Majority

/-! # Majority votes -/

noncomputable section
namespace Homomorphic
open Complexity Finset

variable {ι : Type} [Fintype ι] {A : ι → Type}

/-- The outcome of a vote in which one may abstain. A tie gives 0. -/
def tally (vote : ι → Option F2) : F2 := if #{i | vote i = some 0} < #{i | vote i = some 1} then 1 else 0

theorem majority_eq_tally (x : ι → F2) : majority x = tally fun i => some (x i) := by
  have total := card_zero_add_hammingNorm x
  simp only [hammingNorm, bit_ne_zero] at total
  simp only [majority, tally, Option.some.injEq]
  exact if_congr (by omega) rfl rfl

/-- Markov's inequality for `θ ^ (right votes - wrong votes)`, when the voters are independent. -/
theorem pr_tally_ne_le (μ : ∀ i, Law (A i)) (vote : ∀ i, A i → Option F2) (b : F2) {θ c : ℝ} (pos : 0 < θ) (le : θ ≤ 1)
    (h : ∀ i, 1 - (1 - θ) * (μ i).pr (vote i · = some b) + (θ⁻¹ - 1) * (μ i).pr (vote i · = some (b + 1)) ≤ c) :
    ((Law.pi μ).pr fun x => tally (fun i => vote i (x i)) ≠ b) ≤ c ^ Fintype.card ι := by
  let φ (i : ι) (a : A i) : ℝ := (if vote i a = some b then θ else 1) * if vote i a = some (b + 1) then θ⁻¹ else 1
  have nonneg (i a) : 0 ≤ φ i a := by simp only [φ]; split_ifs <;> positivity
  have mean (i) : (μ i).ex (φ i) ≤ c := by
    have linear (a) : φ i a = 1 - (1 - θ) * (if vote i a = some b then 1 else 0) +
        (θ⁻¹ - 1) * if vote i a = some (b + 1) then 1 else 0 := by
      by_cases right : vote i a = some b
      · simp [φ, right]
      · simp only [φ, ite_eq_right right]; split_ifs <;> ring
    simpa only [Law.ex_congr _ linear, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq] using h i
  calc _ ≤ (Law.pi μ).ex fun x => ∏ i, φ i (x i) := by
        refine Law.pr_le_ex _ (fun x => prod_nonneg fun i _ => nonneg _ _) fun x wrong => ?_
        have fewer : #{i | vote i (x i) = some b} ≤ #{i | vote i (x i) = some (b + 1)} := by
          rcases F2.eq_zero_or_one b with rfl | rfl
          · exact le_of_lt (by simpa [tally] using wrong)
          · simpa [tally, CharTwo.add_self_eq_zero] using wrong
        simp only [φ, prod_mul_distrib, ← prod_filter, prod_const, inv_pow]
        rw [← div_eq_mul_inv, one_le_div (pow_pos pos _)]
        exact pow_le_pow_of_le_one pos.le le fewer
    _ ≤ ∏ _i : ι, c := (Law.ex_pi_prod μ φ).trans_le (prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ (nonneg i)) fun i _ => mean i)
    _ = _ := by simp

/-- **Inequality (8.8).** If `R` independent bits are each wrong with probability at most `1/10`, then their majority is wrong
with probability at most `(3/5) ^ R`. -/
theorem pr_majority_ne_le (μ : ∀ i, Law (A i)) (vote : ∀ i, A i → F2) (b : F2) (h : ∀ i, (μ i).pr (vote i · ≠ b) ≤ 1 / 10) :
    ((Law.pi μ).pr fun x => majority (fun i => vote i (x i)) ≠ b) ≤ (3 / 5) ^ Fintype.card ι := by
  simp only [majority_eq_tally]
  refine pr_tally_ne_le μ (fun i a => some (vote i a)) b (θ := 1 / 3) (by norm_num) (by norm_num) fun i => ?_
  have flipped : ∀ x b : F2, x = b + 1 ↔ ¬x = b := by decide
  have wrong := h i
  simp only [Option.some.injEq, flipped, ne_eq, Law.pr_not] at wrong ⊢
  norm_num
  linarith

section
variable {α : Type} {e : α → Tree} {R : α → ℕ}

@[ptime] theorem ptime_tally {x : ∀ a, Fin (R a) → Option F2} (hx : PTime e x) : PTime e fun a => tally (x a) := by
  have := hx.listed
  unfold tally
  ptime

@[ptime] theorem ptime_majority {x : ∀ a, Fin (R a) → F2} (hx : PTime e x) : PTime e fun a => majority (x a) := by
  have := hx.listed
  unfold majority
  ptime

end

end Homomorphic
