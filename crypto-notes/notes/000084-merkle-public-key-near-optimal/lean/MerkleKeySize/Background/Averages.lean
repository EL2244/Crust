import Shared.Probability.Basic
import Shared.Probability.MarkovChain
import Shared.Probability.Concentration.Jensen

/-! # Square roots, averages and telescoping sums -/

namespace MerkleKeySize
open Real Finset

variable {α : Type}

/-- The best choice of the scale in `x ≤ a / c + c b / 2`. -/
theorem le_sqrt_of_forall_scale {x a b : ℝ} (h : ∀ c, 0 ≤ c → c * x ≤ a + c ^ 2 * b / 2) : x ≤ √(2 * a * b) := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (sqrt_nonneg _)
  have : discrim (b / 2) (-x) a ≤ 0 := discrim_le_zero fun c => by
    linarith [sq_abs c ▸ h |c| (abs_nonneg c), mul_le_mul_of_nonneg_right (le_abs_self c) hx]
  exact le_sqrt_of_sq_le (by rw [discrim] at this; linarith)

/-- Cauchy–Schwarz. -/
theorem ex_sqrt_mul_le (μ : Law α) {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (μ.ex fun a => √(f a * g a)) ≤ √(μ.ex f * μ.ex g) := by
  simpa only [sq_sqrt (hf _), sq_sqrt (hg _), sqrt_mul (hf _), sqrt_mul (μ.ex_nonneg f hf)] using
    (le_abs_self _).trans (μ.abs_ex_mul_le_sqrt (fun a => √(f a)) fun a => √(g a))

/-- Jensen's inequality, for the square root in Pinsker's inequality. -/
theorem ex_sqrt_half_le (μ : Law α) {f : α → ℝ} {c : ℝ} (hf : ∀ a, 0 ≤ f a) (h : μ.ex f ≤ c) :
    (μ.ex fun a => √(f a / 2)) ≤ √(c / 2) :=
  (μ.jensen_sqrt fun a _ => div_nonneg (hf a) zero_le_two).trans (sqrt_le_sqrt (by rw [Law.ex_div_const]; linarith))

/-- The chain `K`, started from `μ` and stopped after a uniform number `j < t` of steps. -/
noncomputable def stopAtRandom (μ : Law α) (K : α → Law α) (t : ℕ) [NeZero t] : Law α :=
  (unif (Fin t)).bind fun j => μ.steps K j

variable {μ : Law α} {K : α → Law α} {Φ f : α → ℝ}

theorem ex_steps_le (h : ∀ a, (K a).ex Φ ≤ Φ a) (n : ℕ) : (μ.steps K n).ex Φ ≤ μ.ex Φ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Law.ex_mono _ h).trans ih

theorem ex_steps_eq (h : ∀ a, (K a).ex Φ = Φ a) (n : ℕ) : (μ.steps K n).ex Φ = μ.ex Φ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Law.ex_congr _ h).trans ih

theorem ex_stopAtRandom_eq (h : ∀ a, (K a).ex Φ = Φ a) (t : ℕ) [NeZero t] : (stopAtRandom μ K t).ex Φ = μ.ex Φ := by
  simp only [stopAtRandom, Law.ex_bind, ex_steps_eq h, Law.ex_const]

/-- A quantity that does not grow on average is no larger when the chain stops. -/
theorem ex_stopAtRandom_le (h : ∀ a, (K a).ex Φ ≤ Φ a) (t : ℕ) [NeZero t] : (stopAtRandom μ K t).ex Φ ≤ μ.ex Φ :=
  Law.ex_le_const (unif (Fin t)) fun j => ex_steps_le h j

/-- If each step uses up an amount `f` of the potential `Φ`, then a random one of `t` steps uses up at most `Φ / t`. -/
theorem ex_stopAtRandom_le_div (nonneg : ∀ a, 0 ≤ Φ a) (h : ∀ a, f a + (K a).ex Φ ≤ Φ a) (t : ℕ) [NeZero t] :
    (stopAtRandom μ K t).ex f ≤ μ.ex Φ / t := by
  have telescope n : ∑ j ∈ range n, (μ.steps K j).ex f + (μ.steps K n).ex Φ ≤ μ.ex Φ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := (μ.steps K n).ex_mono h
      rw [Law.ex_add] at this
      rw [sum_range_succ, Law.steps_succ, Law.ex_bind]
      linarith
  rw [stopAtRandom, Law.ex_bind, ex_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun j => (μ.steps K j).ex f]
  exact div_le_div_of_nonneg_right (by linarith [telescope t, (μ.steps K t).ex_nonneg Φ nonneg]) t.cast_nonneg

theorem ex_unif_fin_val (t : ℕ) [NeZero t] : ((unif (Fin t)).ex fun j => ((j : ℕ) : ℝ)) = (t - 1) / 2 := by
  have gauss := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two t)
  push_cast [Nat.cast_pred (NeZero.pos t), sum_range] at gauss
  rw [ex_unif, Fintype.card_fin, div_eq_iff (NeZero.ne _)]
  linarith

end MerkleKeySize
