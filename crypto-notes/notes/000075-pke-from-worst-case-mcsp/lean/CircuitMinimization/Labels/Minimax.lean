import Mathlib
import CircuitMinimization.Basic
import Shared.Probability.Duality.LinearProgram

/-! # The minimax theorem for uniform coins

The library proves the minimax theorem for mixed strategies with real weights. Our strategies are functions of uniform coins, so we
round the weights. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

/-- **Rounding.** One set of coins serves to approximate every distribution w on a finite set. -/
theorem exists_coins_near (α : Type) [Fintype α] {ε : ℝ} (pos : 0 < ε) :
    ∃ Ξ : Coins, ∀ w : α → ℝ, (∀ a, 0 ≤ w a) → ∑ a, w a = 1 → ∃ D : Ξ → α, ∀ φ : α → ℝ, (∀ a, 0 ≤ φ a) → (∀ a, φ a ≤ 1) →
      |∑ a, w a * φ a - (unif Ξ).ex fun ξ => φ (D ξ)| ≤ ε := by
  obtain ⟨M, large⟩ := exists_nat_gt (Fintype.card α / ε)
  have M_pos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) large
  have : Nonempty (Fin M) := ⟨⟨0, Nat.cast_pos.1 M_pos⟩⟩
  refine ⟨.of (Fin M), fun w nonneg total => ?_⟩
  obtain ⟨a₀, -⟩ := nonempty_of_sum_ne_zero (total.trans_ne one_ne_zero)
  -- The outcome a gets ⌊M w a⌋ of the M values of the coins, and a₀ gets the rest.
  obtain ⟨c, below, above⟩ : ∃ c : α → ℕ, (∀ a, c a ≤ M * w a) ∧ ∀ a, M * w a < c a + 1 :=
    ⟨fun a => ⌊M * w a⌋₊, fun a => Nat.floor_le (mul_nonneg M_pos.le (nonneg a)), fun a => Nat.lt_floor_add_one _⟩
  have used : ∑ a, c a ≤ M := by
    have := sum_le_sum (s := univ) fun a _ => below a
    rw [← mul_sum, total, mul_one] at this
    exact_mod_cast this
  obtain ⟨rest, split⟩ := Nat.exists_eq_add_of_le used
  obtain ⟨e⟩ : Nonempty (Fin M ≃ (Σ a, Fin (c a)) ⊕ Fin rest) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, split])).symm⟩
  refine ⟨fun i : Fin M => (e i).elim Sigma.fst fun _ => a₀, fun φ low high => ?_⟩
  have listed : ∑ i : Fin M, φ ((e i).elim Sigma.fst fun _ => a₀) = ∑ a, c a * φ a + rest * φ a₀ := by
    simp [e.sum_comp fun t => φ (t.elim Sigma.fst fun _ => a₀), Fintype.sum_sigma]
  have mean := Fintype.card_mul_expect fun i : Fin M => φ ((e i).elim Sigma.fst fun _ => a₀)
  rw [listed, Fintype.card_fin, ← ex_unif] at mean
  have split' : (M : ℝ) = ∑ a, (c a : ℝ) + rest := by exact_mod_cast split
  have gap : ∑ a, (M * w a - c a) * (φ a - φ a₀) =
      M * (∑ a, w a * φ a - (unif (Fin M)).ex fun i => φ ((e i).elim Sigma.fst fun _ => a₀)) := by
    rw [mul_sub (M : ℝ), mean]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, ← sum_mul, total]
    rw [split']; ring
  have small : |∑ a, (M * w a - c a) * (φ a - φ a₀)| ≤ Fintype.card α := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1) fun a _ => ?_).trans (by simp))
    have := low a; have := low a₀; have := high a; have := high a₀; have := below a; have := above a
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [gap, abs_mul, abs_of_pos M_pos] at small
  exact le_of_mul_le_mul_left (small.trans ((div_lt_iff₀ pos).1 large).le) M_pos

/-- **The minimax theorem.** If every random challenge has an answer with mean loss at most v, then one random answer has a mean loss
hardly above v on every challenge. -/
theorem minimax {Answer Challenge : Type} [Finite Answer] [Nonempty Answer] [Finite Challenge] [Nonempty Challenge]
    {loss : Answer → Challenge → ℝ} (low : ∀ A k, 0 ≤ loss A k) (high : ∀ A k, loss A k ≤ 1) {v ε : ℝ} (pos : 0 < ε)
    (answers : ∀ (Ω : Coins) (k : Ω → Challenge), ∃ A, ((unif Ω).ex fun ω => loss A (k ω)) ≤ v) :
    ∃ (R : Coins) (A : R → Answer), ∀ k, ((unif R).ex fun r => loss (A r) k) ≤ v + 2 * ε := by
  have := Fintype.ofFinite Answer
  have := Fintype.ofFinite Challenge
  obtain ⟨value, p, q, p_nonneg, p_total, q_nonneg, q_total, at_most, at_least⟩ := matrix_game_value loss
  -- The best random challenge, once rounded, has an answer. So the value of the game is at most v + ε.
  obtain ⟨Ω, round⟩ := exists_coins_near Challenge pos
  obtain ⟨challenge, q_near⟩ := round q q_nonneg q_total
  obtain ⟨B, good⟩ := answers Ω challenge
  have value_le : value ≤ v + ε := by linarith [at_least B, (abs_le.1 (q_near (loss B) (low B) (high B))).2]
  -- Rounding the best random answer costs another ε.
  obtain ⟨R, round⟩ := exists_coins_near Answer pos
  obtain ⟨A, p_near⟩ := round p p_nonneg p_total
  exact ⟨R, A, fun k => by linarith [at_most k, (abs_le.1 (p_near (loss · k) (low · k) (high · k))).1]⟩

end CircuitMinimization
