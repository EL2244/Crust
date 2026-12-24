import Shared.Probability.Concentration.Chernoff
import Shared.Probability.Bernoulli
import Shared.LinearAlgebra.Estimates

/-! # A random sample meets all heavy sets and has few members in each light set -/

namespace ParityInterpolation

open Finset Real

/-- Take each `x` with probability `q x`. Some outcome meets each of `s` sets in which `ln 2s` members are expected, and has
fewer than `a f` members in each set `light f` in which at most `a f / 6` are expected, provided that each `a f` exceeds the
number of light sets by at least 1. -/
theorem exists_sample {U ι κ : Type} [Fintype U] [DecidableEq U] (q : U → ℝ) (nonneg : ∀ x, 0 ≤ q x) (le_one : ∀ x, q x ≤ 1)
    {s : ℕ} (pos : 0 < s) (Z : Finset ι) (small : #Z ≤ s) (heavy : ι → Finset U)
    (isHeavy : ∀ u ∈ Z, log (2 * s) ≤ ∑ x ∈ heavy u, q x)
    (F : Finset κ) (light : κ → Finset U) (a : κ → ℝ) (isLight : ∀ f ∈ F, 6 * ∑ x ∈ light f, q x ≤ a f)
    (large : ∀ f ∈ F, #F + 1 ≤ a f) :
    ∃ S : Finset U, (∀ u ∈ Z, ∃ x ∈ heavy u, x ∈ S) ∧ ∀ f ∈ F, #(light f ∩ S) < a f := by
  let μ := Law.pi fun x => coin (q x)
  have taken (x : U) := pr_coin (nonneg x) (le_one x)
  have s_pos : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have missed : ∀ u ∈ Z, (μ.pr fun ω => ∀ x ∈ heavy u, ¬ω x = true) ≤ 1 / (2 * s) := fun u hu =>
    calc _ = ∏ x ∈ heavy u, (1 - q x) := by
          rw [Law.pr_pi_forall_mem _ _ fun _ b => ¬b = true]
          exact prod_congr rfl fun x _ => by rw [Law.pr_not, taken]
      _ ≤ exp (-∑ x ∈ heavy u, q x) := prod_one_sub_le_exp_neg_sum _ fun x _ => le_one x
      _ ≤ exp (-log (2 * s)) := exp_le_exp.2 (neg_le_neg (isHeavy u hu))
      _ = 1 / (2 * s) := by rw [exp_neg, exp_log (by positivity), one_div]
  have crowded : ∀ f ∈ F, (μ.pr fun ω => a f ≤ #{x ∈ light f | ω x = true}) ≤ 1 / 2 ^ (#F + 1) := fun f hf =>
    calc _ ≤ (2 : ℝ) ^ (-a f) := (Law.subPoisson_count _ (light f) fun _ b => b = true).six_times
          (by simpa only [taken] using isLight f hf) (by linarith [large f hf, (Nat.cast_nonneg #F : (0 : ℝ) ≤ _)])
      _ ≤ 2 ^ (-((#F + 1 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [large f hf])
      _ = 1 / 2 ^ (#F + 1) := by rw [rpow_neg two_pos.le, rpow_natCast, one_div]
  have half₁ : #Z * (1 / (2 * s) : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith [(Nat.cast_le.2 small : (#Z : ℝ) ≤ s)]
  have half₂ : #F * (1 / 2 ^ (#F + 1) : ℝ) < 1 / 2 := by
    have : (#F : ℝ) < 2 ^ #F := by exact_mod_cast Nat.lt_two_pow_self
    rw [mul_one_div, div_lt_div_iff₀ (pow_pos two_pos _) two_pos, pow_succ]
    linarith
  obtain ⟨ω, -, good⟩ := μ.exists_not_of_pr_lt_one <| (μ.pr_or_le _ _).trans_lt <|
    (add_le_add (μ.pr_exists_mem_le_card_mul Z missed) (μ.pr_exists_mem_le_card_mul F crowded)).trans_lt (by linarith)
  refine ⟨univ.filter (ω · = true), fun u hu => by_contra fun no => good (.inl ⟨u, hu, by simpa using no⟩), fun f hf =>
    not_le.1 fun le => good (.inr ⟨f, hf, le.trans_eq ?_⟩)⟩
  congr 2
  ext x
  simp

end ParityInterpolation
