import MerkleOptimal.Batches.Families

/-!
# Eve's progress

`Ψ_A` and `Ψ_B` measure how many of the parties' queries Eve has found (Section 11). A query counts through the measure
`ω` at the moment when it is asked, and once more at the time `τ`. Progress is bounded, and asking more never lowers it.
-/

noncomputable section
namespace MerkleOptimal.Stepwise.Family
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} (F : S.Family) (i : Party) {φ ψ : S.Execution → ℕ → Q → ℝ}

/-- The queries of party `i`, counted as in `Ψ`, if the query `x` is worth `φ e s x` at time `s` of the execution
`e`. -/
def score (φ : S.Execution → ℕ → Q → ℝ) : ℝ :=
  (S.law.ex fun e => ∑ s ∈ range S.T, ∑ q ∈ e.asks i s, ∑ x, O.ω q x * φ e s x) +
    F.mean fun e τ => ∑ x ∈ O.answered (e.knows i S.T), φ e τ x

/-- `Ψ_A` and `Ψ_B`. A query is worth 1 once it is in the family. -/
def progress : ℝ := F.score i fun e s x => 𝟙[x ∈ F.queries e s]

theorem score_mono (le : ∀ e s x, φ e s x ≤ ψ e s x) : F.score i φ ≤ F.score i ψ := by
  simp only [score, mean]
  gcongr <;> apply le

theorem score_zero : (F.score i fun _ _ _ => 0) = 0 := by simp [score, mean]

theorem score_add : (F.score i fun e s x => φ e s x + ψ e s x) = F.score i φ + F.score i ψ := by
  simp only [score, mean, mul_add, sum_add_distrib, Law.ex_add]
  ring

theorem score_sub : (F.score i fun e s x => φ e s x - ψ e s x) = F.score i φ - F.score i ψ :=
  eq_sub_of_add_eq (by simp only [← score_add, sub_add_cancel])

theorem score_mul (c : ℝ) : (F.score i fun e s x => c * φ e s x) = c * F.score i φ := by
  simp only [score, mean, mul_left_comm _ c, ← mul_sum, Law.ex_const_mul, mul_add]

theorem score_sum (k : ℕ) (φ : ℕ → S.Execution → ℕ → Q → ℝ) :
    (F.score i fun e s x => ∑ j ∈ range k, φ j e s x) = ∑ j ∈ range k, F.score i (φ j) := by
  induction k <;> simp only [range_zero, sum_empty, score_zero, sum_range_succ, score_add, *]

/-- There is only so much to find. -/
theorem score_one_le : (F.score i fun _ _ _ => 1) ≤ (O.J + O.β) * S.budget i := by
  rw [add_comm, add_mul]
  refine add_le_add (S.law.ex_le_const fun e => ?_) (S.law.ex_le_const fun e => Law.ex_le_const _ fun _ => ?_)
  · calc _ ≤ ∑ s ∈ range S.T, ∑ _q ∈ e.asks i s, (O.β : ℝ) :=
          sum_le_sum fun s _ => sum_le_sum fun q _ => by simpa using O.sum_ω_le q
      _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, ← sum_mul]
          rw [mul_comm]
          exact_mod_cast Nat.mul_le_mul_left _ (e.sum_card_asks_le i S.T)
  · simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast e.card_answered_le i S.T

theorem progress_le : F.progress i ≤ (O.J + O.β) * S.budget i :=
  (F.score_mono i fun _ _ _ => ind_le_one _).trans (F.score_one_le i)

theorem progress_empty : (empty S).progress i = 0 := by simp [progress, empty, score_zero]

/-- The queries of a larger family, counted at the old `τ`, are worth at most its progress, because its own `τ` is no
earlier. -/
theorem score_le_progress {F' : S.Family} (more : ∀ e s, F.queries e s ⊆ F'.queries e s) :
    (F.score i fun e s x => 𝟙[x ∈ F'.queries e s]) ≤ F'.progress i :=
  add_le_add le_rfl <| S.law.ex_mono fun e => ex_τ_mono e (more e) fun _ _ le =>
    sum_le_sum fun _ _ => ind_mono fun mem => F'.mono e le mem

end MerkleOptimal.Stepwise.Family
