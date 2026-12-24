import QuantumMerkle.Quantum.Exponential

/-!
# Adversary matrices bound the advantage (Lemmas 5.7 and 6.2)

The mean of `(-1) ^ b'` for the output `b'` of an algorithm is `1 - 2 * acceptance`.
-/

noncomputable section
namespace QuantumMerkle
open Matrix Complexity Cryptography Shared.Quantum Adversary
variable {ι Ω X : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] {b : ℕ} {β ρ : ℝ}

/-- The zero matrix is an adversary matrix for any problem, with a useless `α`. -/
theorem isAdversaryMatrix_zero (μ : Law Ω) (H : Ω → F2 → X → Str b) (hβ : 0 ≤ β) : IsAdversaryMatrix μ H 1 β 0 :=
  ⟨isEffect_zero, by simp [meanIn], fun _ _ => by simpa [Ring.lie_def] using hβ⟩

private theorem exp_sq_pow (β ρ : ℝ) (T : ℕ) : (Real.exp (β / (2 * ρ)) ^ 2) ^ T = Real.exp (β * T / ρ) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  exact congrArg _ (by push_cast; ring)

variable [Fintype X] [DecidableEq X]

/-- **Lemma 5.7.** -/
theorem IsAdversaryMatrix.correlation_le {μ : Law Ω} {H : Ω → F2 → X → Str b} {α : ℝ} {Γ : Op Ω}
    (h : IsAdversaryMatrix μ H α β Γ) (hρ : ρ ∈ Set.Ioc 0 1) (A : QueryAlgorithm (X × Str b) Bool) :
    |μ.ex fun ω => (unif F2).ex fun c => bitSign c * (1 - 2 * A.acceptance (standardOracle (H ω c)))| ≤
      (α + ρ) * Real.exp (β * A.queries / ρ) := by
  obtain ⟨M, multiplicative⟩ := exists_isMultiplicative h hρ
  exact exp_sq_pow β ρ _ ▸ multiplicative.correlation_le A

/-- The correlation of the output with the XOR of the hidden bits of several problems, given their values `ω`. -/
def xorCorrelation (A : QueryAlgorithm ((ι × X) × Str b) Bool) (H : ι → Ω → F2 → X → Str b) (ω : ι → Ω) : ℝ :=
  (unif (ι → F2)).ex fun c =>
    bitSign (∑ j, c j) * (1 - 2 * A.acceptance (standardOracle fun x => H x.1 (ω x.1) (c x.1) x.2))

/-- **Lemma 6.2**, with a separate `α` for each problem. -/
theorem xorCorrelation_le {μ : ι → Law Ω} {H : ι → Ω → F2 → X → Str b} {α : ι → ℝ}
    (h : ∀ j, ∃ Γ, IsAdversaryMatrix (μ j) (H j) (α j) β Γ) (hρ : ρ ∈ Set.Ioc 0 1)
    (A : QueryAlgorithm ((ι × X) × Str b) Bool) :
    |(Law.pi μ).ex (xorCorrelation A H)| ≤ (∏ j, (α j + ρ)) * Real.exp (β * A.queries / ρ) := by
  choose M multiplicative using fun j => exists_isMultiplicative (h j).choose_spec hρ
  have bound := (IsMultiplicative.pi multiplicative).correlation_le A
  rwa [exp_sq_pow, Law.pi_prod, ← unif_pi] at bound

open Classical in
/-- Lemma 6.2 when the outcomes in which some `ω j` is bad are discarded, as in (6.1). The good part of `μ j` is `μ j` minus a
point mass at each bad outcome. We expand the product, and give the point masses the zero matrix. -/
theorem xorCorrelation_discarding_le {μ : ι → Law Ω} {H : ι → Ω → F2 → X → Str b} {α : ℝ}
    (h : ∀ j, ∃ Γ, IsAdversaryMatrix (μ j) (H j) α β Γ) (hβ : 0 ≤ β) (hρ : ρ ∈ Set.Ioc 0 1) (Bad : ι → Ω → Prop)
    (A : QueryAlgorithm ((ι × X) × Str b) Bool) :
    |(Law.pi μ).ex fun ω => if ∃ j, Bad j (ω j) then 0 else xorCorrelation A H ω| ≤
      (∏ j, (α + ρ + (μ j).pr (Bad j) * (1 + ρ))) * Real.exp (β * A.queries / ρ) := by
  let part (j : ι) (o : Option Ω) : Law Ω := o.elim (μ j) .pure
  let coefficient (j : ι) (o : Option Ω) : ℝ := o.elim 1 fun ω => -((μ j).mass ω * if Bad j ω then 1 else 0)
  have good (j : ι) (ω : Ω) : ∑ o, coefficient j o * (part j o).mass ω = if Bad j ω then 0 else (μ j).mass ω := by
    rw [Fintype.sum_option, Finset.sum_eq_single ω (by simp +contextual [part, Law.mass_pure]) (by simp)]
    by_cases bad : Bad j ω <;> simp [coefficient, part, Law.mass_pure, bad]
  have expand : ((Law.pi μ).ex fun ω => if ∃ j, Bad j (ω j) then 0 else xorCorrelation A H ω) =
      ∑ o : ι → Option Ω, (∏ j, coefficient j (o j)) * (Law.pi fun j => part j (o j)).ex (xorCorrelation A H) := by
    simp only [Law.ex_eq_sum_mass, Law.mass_pi, Finset.mul_sum, ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, ← Fintype.prod_sum fun j o => coefficient j o * (part j o).mass (ω j)]
    simp only [good]
    split_ifs with bad
    · obtain ⟨j, bad⟩ := bad
      rw [mul_zero, Finset.prod_eq_zero (Finset.mem_univ j) (by exact ite_eq_left bad), zero_mul]
    · simp [not_exists.1 bad]
  have cost (j : ι) : α + ρ + (μ j).pr (Bad j) * (1 + ρ) = ∑ o, |coefficient j o| * (o.elim α (fun _ => 1) + ρ) := by
    have nonneg (ω : Ω) : 0 ≤ (μ j).mass ω * if Bad j ω then 1 else 0 := mul_nonneg ((μ j).mass_nonneg ω) (by split <;> simp)
    simp only [Fintype.sum_option, coefficient, Option.elim, abs_one, one_mul, abs_neg, abs_of_nonneg (nonneg _), Law.pr_eq,
      Law.ex_eq_sum_mass, Finset.sum_mul]
  simp only [expand, cost, Fintype.prod_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  rw [abs_mul, Finset.abs_prod, Finset.prod_mul_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left (xorCorrelation_le (fun j => ?_) hρ A) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  cases o j
  exacts [h j, ⟨0, isAdversaryMatrix_zero _ _ hβ⟩]

end QuantumMerkle
