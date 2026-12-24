import Mathlib
import Shared.Probability.Basic
import Shared.Probability.Divergence.KullbackLeibler
import Shared.Probability.Duality.Weights

/-!
# Boosting replaces the span

This is Step 3 of Lemma 10.8. A model `ν` of the true law `μ` is corrected whenever a test tells the two apart. Each
correction brings it closer in relative entropy, so there are few.

The paper goes through the coalitions in order. Here we take a largest set of corrections that have all made
progress, and so get one model that is right about every other coalition.
-/

noncomputable section

namespace SuperlinearShares

open Finset Real

variable {Ω ι : Type} {μ ν : Law Ω} {η κ : ℝ}

/-- The law proportional to `ν · exp f`. -/
def reweight (ν : Law Ω) (f : Ω → ℝ) : Law Ω := ν.hedge (-1) f

theorem ex_reweight (ν : Law Ω) (f φ : Ω → ℝ) :
    (reweight ν f).ex φ = (ν.ex fun ω => exp (f ω))⁻¹ * ν.ex fun ω => exp (f ω) * φ ω := by
  simp [reweight, Law.ex_hedge, div_eq_inv_mul]

/-- How much closer to `μ`, in relative entropy, `reweight ν f` is than `ν`. -/
def progress (μ ν : Law Ω) (f : Ω → ℝ) : ℝ := μ.ex f - log (ν.ex fun ω => exp (f ω))

theorem progress_le (close : KLAtMost μ ν κ) (f : Ω → ℝ) : progress μ ν f ≤ κ := by
  unfold progress
  linarith [ex_le_klDiv_add_log_ex_exp close.1 f, close.2]

/-- A correction by a test with advantage `η` makes progress `2η²`, by Hoeffding's lemma. -/
theorem progress_correction (hη : 0 ≤ η) (f : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    (tells : (reweight ν f).pr E + η ≤ μ.pr E) :
    progress μ ν f + 2 * η ^ 2 ≤ progress μ ν fun ω => f ω + 4 * η * if E ω then 1 else 0 := by
  set p := (reweight ν f).pr E
  have pos : 0 < ν.ex fun ω => exp (f ω) := ν.ex_pos fun _ => exp_pos _
  have hoeffding : ((reweight ν f).ex fun ω => exp (4 * η * if E ω then 1 else 0)) ≤
      exp (p * (4 * η) + (4 * η) ^ 2 / 8) := by
    refine (Law.ex_exp_le_coin (fun ω _ => by split_ifs <;> norm_num) _).trans ?_
    rw [← Law.pr_eq]
    exact one_sub_add_mul_exp_le (Law.pr_nonneg _ _) (Law.pr_le_one _ _) _
  rw [ex_reweight, inv_mul_le_iff₀ pos] at hoeffding
  simp only [← exp_add] at hoeffding
  have normalizer := log_le_log (ν.ex_pos fun _ => exp_pos _) hoeffding
  rw [log_mul pos.ne' (exp_pos _).ne', log_exp] at normalizer
  rw [progress, progress, μ.ex_add, μ.ex_const_mul, ← μ.pr_eq]
  linarith [mul_le_mul_of_nonneg_left tells hη]

/-- **Boosting.** If `ν` is within relative entropy `κ` of `μ`, then after corrections by tests on at most `κ / 2η²` of
the views, it is within statistical distance `η` of `μ` on every other view. -/
theorem boosting [Fintype ι] {α : ι → Type} (view : ∀ k, Ω → α k) (hη : 0 ≤ η) (close : KLAtMost μ ν κ) :
    ∃ (corrected : Finset ι) (test : ∀ k, α k → Bool), 2 * η ^ 2 * #corrected ≤ κ ∧
      ∀ k ∉ corrected, Close η (μ.map (view k))
        ((reweight ν fun ω => 4 * η * #{k' ∈ corrected | test k' (view k' ω)}).map (view k)) := by
  classical
  let score (C : Finset ι) (test : ∀ k, α k → Bool) (ω : Ω) : ℝ := 4 * η * #{k ∈ C | test k (view k ω)}
  obtain ⟨C, hC, largest⟩ := exists_max_image
    (univ.filter fun C : Finset ι => ∃ test, 2 * η ^ 2 * #C ≤ progress μ ν (score C test)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun _ _ => false, by simp [progress, score]⟩⟩
  obtain ⟨test, made⟩ := (mem_filter.1 hC).2
  refine ⟨C, test, made.trans (progress_le close _), fun k hk => close_of_pr_le fun E => ?_⟩
  by_contra tells
  -- Otherwise `E` would be one more correction.
  let test' := Function.update test k fun x => decide (E x)
  have step : score (insert k C) test' = fun ω => score C test ω + 4 * η * if E (view k ω) then 1 else 0 := by
    funext ω
    have same : {k' ∈ C | test' k' (view k' ω)} = {k' ∈ C | test k' (view k' ω)} :=
      filter_congr fun k' hk' => by simp only [test', Function.update_of_ne (ne_of_mem_of_not_mem hk' hk)]
    have new : test' k (view k ω) = decide (E (view k ω)) := by simp [test']
    simp only [score, filter_insert, same, new, decide_eq_true_eq]
    split_ifs <;> simp [hk, mul_add]
  have more := largest (insert k C) <| mem_filter.2 ⟨mem_univ _, test', by
    rw [step, card_insert_of_notMem hk]
    push_cast
    linarith [progress_correction (μ := μ) (ν := ν) hη (score C test) (fun ω => E (view k ω)) (not_le.1 tells).le]⟩
  rw [card_insert_of_notMem hk] at more
  omega

end SuperlinearShares
