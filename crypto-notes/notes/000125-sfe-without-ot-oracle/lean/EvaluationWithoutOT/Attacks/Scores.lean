import EvaluationWithoutOT.Attacks.Records

/-!
# Scoring an attack

To carry an attack over to one oracle, we need an experiment with few queries that measures its success. Each of our
three attacks gives a *score* to an execution, and proves that the mean score is high and that a high score means
success.
-/

noncomputable section
namespace EvaluationWithoutOT

variable {Q R S : Type} {ok : Set Q} {t q : ℕ}

/-- Enough queries to make and to score each of our attacks on a protocol of size `t`, if a record takes `q`. -/
def attackCost (t q : ℕ) : ℕ := 2 * q + 20 * moves t

theorem le_attackCost (t q : ℕ) : 2 * (moves t + q) + 10 * (t * t + t) ≤ attackCost t q := by
  have := le_moves t
  unfold attackCost
  omega

theorem score_error_le {n : ℕ} (le : n ≤ t) (q : ℕ) : 10 / (attackCost t q + 1 : ℝ) ≤ 10 / (20000 * (n + 1)) := by
  have large : 20000 * (n + 1) ≤ attackCost t q + 1 := by have := le_moves t; unfold attackCost; omega
  gcongr
  exact_mod_cast large

/-- To attack on average, it is enough to give a bounded score `s` of the secrets and the oracle, whose mean is at least
`c`, such that the goal is met with every oracle that scores nearly `c`. -/
theorem Goal.onAverage_of_score (G : Goal) {μ : Law (Q → R)} {π : QueryProtocol Q R Bool} {secrets : Law S} {c : ℝ}
    (A : ℕ × View → (Q → R) → Bool) (s : S → (Q → R) → ℝ) (mean : c ≤ (μ.prod secrets).ex fun ω => s ω.2 ω.1)
    (attack : ∀ x, Queryable ok q (A x)) (score : ∀ r, Queryable ok q (s r)) (bounded : ∀ r O, |s r O| ≤ 5)
    (met : ∀ O, c - 10 / (q + 1) ≤ secrets.ex (s · O) → G.Met (π.run O) (A · O)) : G.OnAverage μ π ok q := by
  choose B cheap runs using attack
  -- An experiment has its output in [0, 1], so the score is rescaled.
  have scale {S : Type} (ρ : Law S) (f : S → ℝ) : (ρ.ex fun r => (f r + 5) / 10) = (ρ.ex f + 5) / 10 := by
    rw [Law.ex_div_const, Law.ex_add, Law.ex_const]
  refine ⟨B, fun O => (secrets.ex (s · O) + 5) / 10, cheap,
    ⟨secrets.map fun r O => (s r O + 5) / 10, fun g hg => ?_, fun O => (scale ..).symm⟩, fun O h => ?_⟩
  · obtain ⟨r, -, rfl⟩ := Law.mem_support_map.1 hg
    refine ⟨(score r).map fun x => (x + 5) / 10, fun O => ?_⟩
    obtain ⟨low, high⟩ := abs_le.1 (bounded r O)
    constructor <;> linarith
  · simp only [runs]
    refine met O ?_
    rw [Law.ex_prod] at mean
    rw [scale] at h
    rw [← mul_one_div]
    linarith

end EvaluationWithoutOT
