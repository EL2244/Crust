import AffineExtractors.Sources
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Fourier.Binary

/-!
# Almost independent events

Two general facts behind Lemma 9.7. Strings are almost independent if every nontrivial parity of their bits is almost
unbiased. And if any few events of a family are almost independent, then by the Bonferroni inequalities the chance that
none of them happens is hardly larger than for independent events.
-/

namespace AffineExtractors.Election

open Finset

variable {Ω ι : Type*} {μ : Law Ω} {δ p : ℝ}

/-- Fourier inversion. -/
theorem pr_forall_eq_of_bias [Fintype ι] {b : ℕ} {Y : ι → Ω → BitString b} (nonneg : 0 ≤ δ)
    (unbiased : ∀ c : ι → BitString b, c ≠ 0 → (bias μ fun ω => ∑ i, c i ⬝ᵥ Y i ω) ≤ δ) (β : BitString b) :
    |(μ.pr fun ω => ∀ i, Y i ω = β) - (2⁻¹ ^ b) ^ Fintype.card ι| ≤ δ := by
  classical
  have actual : (μ.pr fun ω => ∀ i, Y i ω = β) = (unif (ι → BitString b)).ex fun c =>
      (μ.ex fun ω => bitSign (∑ i, c i ⬝ᵥ Y i ω)) * bitSign (∑ i, c i ⬝ᵥ β) := by
    simp only [← Law.ex_mul_const, ← bitSign_sub, ← sum_sub_distrib, ← dotProduct_sub]
    rw [Law.ex_comm, Law.pr_eq]
    refine μ.ex_congr fun ω => ?_
    simp only [bitSign_sum, dotProduct_comm _ (Y _ ω - β)]
    rw [ex_unif_prod fun i (c : BitString b) => bitSign ((Y i ω - β) ⬝ᵥ c)]
    simp only [Cube.ex_bitSign_dotProduct, sub_eq_zero, prod_boole, mem_univ, forall_const]
  have ideal : (2⁻¹ ^ b : ℝ) ^ Fintype.card ι = (unif (ι → BitString b)).ex fun c => if c = 0 then 1 else 0 := by
    rw [← Law.pr_eq, pr_unif_eq]
    simp
  rw [actual, ideal]
  refine Law.abs_ex_sub_le_const _ fun c => ?_
  by_cases zero : c = 0
  · simpa [zero] using nonneg
  · rw [ite_eq_right zero, sub_zero, abs_mul, abs_bitSign, mul_one]
    exact unbiased c zero

/-- The Bonferroni inequalities: the partial sums of the expansion of `(1 - p) ^ N` are alternately too small and too
large. -/
theorem bonferroni (p0 : 0 ≤ p) (p1 : p ≤ 1) (N t : ℕ) :
    0 ≤ (-1) ^ t * ((1 - p) ^ N - ∑ j ∈ range t, (-1) ^ j * (N.choose j * p ^ j)) := by
  induction N generalizing t with
  | zero => cases t <;> simp [sum_range_succ']
  | succ N ih =>
    obtain _ | t := t
    · simpa using pow_nonneg (sub_nonneg.2 p1) _
    have pascal : ∑ j ∈ range (t + 1), (-1) ^ j * ((N + 1).choose j * p ^ j) =
        ∑ j ∈ range (t + 1), (-1) ^ j * (N.choose j * p ^ j) - p * ∑ j ∈ range t, (-1) ^ j * (N.choose j * p ^ j) := by
      rw [sum_range_succ', sum_range_succ', add_sub_right_comm, mul_sum, ← sum_sub_distrib]
      exact congrArg₂ _ (sum_congr rfl fun j _ => by push_cast [Nat.choose_succ_succ']; ring) (by simp)
    refine (add_nonneg (ih (t + 1)) (mul_nonneg p0 (ih t))).trans_eq ?_
    rw [pascal]
    ring

/-- If any `2L` of the events happen together with almost the probability of independent events, then it is unlikely
that none of them happens. -/
theorem pr_none_le {G : Finset ι} {A : ι → Ω → Prop} {L : ℕ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (almost : ∀ I ⊆ G, #I ≤ 2 * L → |(μ.pr fun ω => ∀ i ∈ I, A i ω) - p ^ #I| ≤ δ) :
    (μ.pr fun ω => ∀ i ∈ G, ¬A i ω) ≤
      Real.exp (-(#G * p)) + (#G * p) ^ (2 * L) / (2 * L).factorial + (#G + 1) ^ (2 * L) * δ := by
  classical
  have nonneg : 0 ≤ δ := (abs_nonneg _).trans (almost ∅ (empty_subset _) (by simp))
  have moment {j} (le : j ≤ 2 * L) :
      |(μ.ex fun ω => (#{i ∈ G | A i ω}).choose j) - (#G).choose j * p ^ j| ≤ (#G).choose j * δ := by
    have count (ω) : (#{i ∈ G | A i ω}).choose j = #{I ∈ powersetCard j G | ∀ i ∈ I, A i ω} := by
      rw [← card_powersetCard]
      exact congrArg card (by ext I; simp only [mem_powersetCard, mem_filter, subset_iff]; grind)
    simp only [count]
    rw [μ.ex_card_filter _ fun (I : Finset ι) ω => ∀ i ∈ I, A i ω]
    simp only [← card_powersetCard, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I h => ?_)
    obtain ⟨subset, rfl⟩ := mem_powersetCard.1 h
    exact almost I subset le
  calc (μ.pr fun ω => ∀ i ∈ G, ¬A i ω)
      ≤ μ.ex fun ω => 0 ^ #{i ∈ G | A i ω} :=
        μ.pr_le_ex (fun _ => pow_nonneg le_rfl _) fun ω none => by simp [filter_false_of_mem none]
    _ ≤ ∑ j ∈ range (2 * L + 1), (-1) ^ j * μ.ex fun ω => (#{i ∈ G | A i ω}).choose j := by
        simp only [← Law.ex_const_mul, ← Law.ex_sum]
        exact μ.ex_mono fun ω => by simpa [pow_succ] using bonferroni zero_le_one le_rfl #{i ∈ G | A i ω} (2 * L + 1)
    _ ≤ ∑ j ∈ range (2 * L + 1), ((-1) ^ j * ((#G).choose j * p ^ j) + (#G).choose j * δ) := sum_le_sum fun j h => by
        have := abs_le.1 (moment (Nat.le_of_lt_succ (mem_range.1 h)))
        obtain sign | sign := neg_one_pow_eq_or ℝ j <;> rw [sign] <;> linarith [this.1, this.2]
    _ ≤ (1 - p) ^ #G + (#G).choose (2 * L) * p ^ (2 * L) + (∑ j ∈ range (2 * L + 1), ((#G).choose j : ℝ)) * δ := by
        rw [sum_add_distrib, sum_range_succ, sum_mul]
        simpa using bonferroni p0 p1 #G (2 * L)
    _ ≤ _ := by
        rw [mul_pow, mul_div_right_comm]
        gcongr ?_ + ?_ * _ + ?_ * _
        exacts [Real.one_sub_pow_le_exp_neg_mul p1 _, Nat.choose_le_pow_div _ _,
          mod_cast Nat.sum_choose_le_add_one_pow _ _]

end AffineExtractors.Election
