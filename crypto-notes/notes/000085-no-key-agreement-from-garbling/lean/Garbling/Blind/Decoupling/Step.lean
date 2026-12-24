import Garbling.Blind.Decoupling.Numbers

/-!
# The decoupling step

Eve wants to publish every plain query that a party is likely to hold, with a threshold far below the weights of both
parties. Doing so openly would tie the two views together. So she hides them in a crowd of decoys, whose answers
overwrite her copy of the table, and conditions only on a record that does not tell the real views from the decoys.

The proof has three parts, of which the first two know nothing about garbling.

* **The crowd.** `Crowd` defines the learner. It treats all seats alike (`Symmetry`), and is usually finished when it
  stops (`Learning`). Given its record the views are nearly independent (`Pinning`, Lemma A.8), and no weight is much
  above one over the number of seats (`Sparse`).
* **The count** (Lemmas A.20 and A.21). The decoys make some evaluations heavy, and we must show that the remaining
  rounds mostly avoid these. Before the step, the rounds of `d²` pairs of views are independent of any other view
  (`Continuation`). The published answers can lead them to it only by rare detours (`Frequent`, `Detours`, `OffTrack`).
  So they are hardly more likely than before to meet a fresh view (`Count`, `Transfer`).
* **The step.** `Decoys` forms the crowd of a state. Eve can compute its record with the real oracle (`Follow`),
  unnoticed by the parties (`Resampling`). What is left heavy is a short list of evaluations (`Cleanup`, `Outcome`). The
  count applies (`Shrinking`) and bounds both potentials (`Drift`). `Numbers` adds up the errors.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical Decoupling

variable {σ : Setting} {S : State σ} {i k : ℕ}

/-- **The decoupling step.** Eve can move to a random new state in which, apart from deferred queries, only a small set
`W` of evaluations is heavy, and plain queries have weight at most `ε₁`. On average the potential `Φ` hardly grows, the
remaining rounds make few of the heavy evaluations (`Ψ`), the parties are hardly more likely to have reserved a common
query (`Γ`), and the slack does not grow. -/
theorem decouple (tuned : σ.Tuned) (ready : S.Ready i k σ.ε₄) (few : k ≤ σ.n ^ 396) :
    ∃ μ : Law (State σ), Leads S μ (σ.n ^ 809) (σ.inv 5) ∧
      (∀ S' ∈ μ.support, S'.Ready i k σ.ρ ∧ ∃ W, W.card ≤ σ.n ^ 390 ∧ S'.Decoupled W σ.ε₁ σ.ε₂) ∧
      μ.ex (·.Φ σ.d σ.ε₄) ≤ (1 + σ.inv 3) * S.Φ σ.d σ.ε₄ + σ.drift ∧
      μ.ex (·.Ψ σ.d σ.ε₄) ≤ σ.n / σ.ε₄ * (2 * S.Φ σ.d σ.ε₄ + σ.drift) ∧
      μ.ex State.Γ ≤ S.Γ + σ.inv 9 ∧ μ.ex State.slack ≤ S.slack := by
  have le₁ : σ.ε₁ ≤ σ.ε₂ := tuned.inv_le 794 388
  have le₂ : σ.ε₂ ≤ σ.ε₄ := tuned.inv_le 388 363
  have count := counted tuned ready
  have total := sum_counted_le tuned ready
  refine ⟨S.decoupled (seating tuned) σ.ε₂ σ.ρ, leads tuned ready few, ?weights, ?Φ, ?Ψ, ?Γ, State.ex_slack_le⟩
  case weights => exact fun _ => ready.of_mem_decoupled (tuned.inv_pos _).le le₁ (no_room tuned few)
  case Φ => exact (State.ex_Φ_le (tuned.inv_pos _).le count).trans total
  case Ψ =>
    have nonneg : 0 ≤ S.Φ σ.d σ.ε₄ := Finset.sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ =>
      le_min zero_le_one (Finset.sum_nonneg fun _ _ => Crowd.sum_pr_nonneg _ _)
    refine (State.ex_Ψ_le ready.proper (tuned.inv_pos _) tuned.n_pos le₁ le₂ count).trans
      (mul_le_mul_of_nonneg_left (total.trans ?_) (div_pos (n_pos tuned) (tuned.inv_pos _)).le)
    linarith [mul_le_mul_of_nonneg_right (Decoupling.inv_le_one tuned 3) nonneg]
  case Γ =>
    refine (State.ex_Γ_le (nearly_independent tuned ready.proper)).trans ?_
    linarith [tuned.inv_small 14 9, tuned.inv_pos 9]

end Garbling.Blind
