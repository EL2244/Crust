import AdaptiveCoinFlipping.Definitions
import Shared.Probability.Basic

/-!
# The value `V`

An imaginary adversary plays for tails and may dictate any number of messages. Its loss is 1 for heads and `ε²` for
tails, multiplied by a penalty of `e^δ` for each dictated message. The value of a node is the least expected loss that
it can achieve from there (Section 2.2).
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol

variable {n : ℕ} {M : Type}

/-- The loss for an outcome, before penalties. -/
def loss (ε : ℝ) (b : Bool) : ℝ := if b then 1 else ε ^ 2

/-- Equation (2.1): either let the speaker talk, or pay a penalty and dictate the best message. -/
def value (ε δ : ℝ) : Protocol n M → ℝ
  | output b => loss ε b
  | message _ μ next =>
    min (μ.ex fun a => value ε δ (next a)) (exp δ * μ.support.inf' μ.support_nonempty fun a => value ε δ (next a))

variable {ε δ : ℝ} (i : Fin n) (μ : Law M) (next : M → Protocol n M)

theorem loss_pos (hε : 0 < ε) (b : Bool) : 0 < loss ε b := by
  unfold loss
  split_ifs <;> positivity

theorem sq_le_loss (hε : 0 < ε) (hε1 : ε ≤ 1) (b : Bool) : ε ^ 2 ≤ loss ε b := by
  cases b
  exacts [le_rfl, pow_le_one₀ hε.le hε1]

/-- The value does not fall on average. -/
theorem value_le_ex : value ε δ (message i μ next) ≤ μ.ex fun a => value ε δ (next a) := min_le_left _ _

/-- No message cuts the value by more than one penalty. -/
theorem value_le_penalty {a : M} (ha : a ∈ μ.support) : value ε δ (message i μ next) ≤ exp δ * value ε δ (next a) :=
  (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) (exp_pos δ).le)

/-- One of the two options attains the value. -/
theorem value_attained : value ε δ (message i μ next) = (μ.ex fun a => value ε δ (next a)) ∨
    ∃ a ∈ μ.support, value ε δ (message i μ next) = exp δ * value ε δ (next a) := by
  obtain ⟨a, ha, least⟩ := Finset.exists_mem_eq_inf' μ.support_nonempty fun a => value ε δ (next a)
  rw [value, least]
  exact (min_choice _ _).imp_right fun h => ⟨a, ha, h⟩

theorem value_pos (hε : 0 < ε) (P : Protocol n M) : 0 < value ε δ P := by
  induction P with
  | output b => exact loss_pos hε b
  | message i μ next ih => exact lt_min (μ.ex_pos ih) (mul_pos (exp_pos δ) ((Finset.lt_inf'_iff _).2 fun a _ => ih a))

theorem value_le_one (hε : 0 < ε) (hε1 : ε ≤ 1) (P : Protocol n M) : value ε δ P ≤ 1 := by
  induction P with
  | output b => cases b; exacts [pow_le_one₀ hε.le hε1, le_rfl]
  | message i μ next ih => exact (value_le_ex i μ next).trans (μ.ex_le_const ih)

end AdaptiveCoinFlipping
