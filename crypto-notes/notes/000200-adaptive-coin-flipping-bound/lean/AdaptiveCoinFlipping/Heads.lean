import AdaptiveCoinFlipping.Suspicion
import Shared.LinearAlgebra.Estimates

/-!
# Case 2: if the value is large, tilt toward heads

We steer by `V`. Along the steered conversation there are two supermartingales:

* `1 / V`, which shows that tails is unlikely;
* `∏ cosh(u_i / 2) / √V`, which shows that few players are corrupted.

The paper works under the honest distribution, with the likelihood ratio (4.1) and the product of the `Φ_i`. These are
the same two estimates, with the change of measure made one message at a time.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol Function
open scoped NNReal

variable {n : ℕ} {M : Type} {ε δ : ℝ} {μ : Law M} {τ : Steering n M δ}

/-! ## Tails is unlikely -/

/-- Tails has probability at most `ε² / V₀`, because `1 / V` is a supermartingale that ends at `1 / ε²` for tails. -/
theorem Steering.Follows.pr_tails_le (hτ : τ.Follows (value ε δ)) (hε : 0 < ε) (P : Protocol n M) (u : Fin n → ℝ≥0) :
    (τ.run P u).pr (·.1 ≠ true) ≤ ε ^ 2 / value ε δ P := by
  induction P generalizing u with
  | output b => cases b <;> simp [Steering.run, Law.pr_pure, value, loss, hε.ne', sq_nonneg]
  | message i μ next ih =>
    rw [Steering.run, Law.pr_bind, Tilt.ex_law]
    refine μ.ex_le_const_support fun a ha => ?_
    have before := value_pos (δ := δ) hε (message i μ next)
    have after := value_pos (δ := δ) hε (next a)
    exact (mul_le_mul (hτ i μ next a ha) (ih a _) (Law.pr_nonneg _ _) (by positivity)).trans_eq (by field_simp)

/-! ## Few players are corrupted -/

/-- How far the suspicions have wandered. It stands in for the sum of squares of Section 3. -/
def potential (u : Fin n → ℝ≥0) : ℝ := ∏ i, cosh (u i / 2)

theorem potential_zero : potential (0 : Fin n → ℝ≥0) = 1 := by simp [potential]

theorem potential_pos (u : Fin n → ℝ≥0) : 0 < potential u := Finset.prod_pos fun _ _ => cosh_pos _

/-- Without the top-up the left side would be `√ρ cosh((u + ln ρ) / 2)`, which is the affine function of `ρ` on the
right. The top-up only lowers it. -/
theorem sqrt_mul_cosh_nextLevel_le {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ≥0) :
    √ρ * cosh (nextLevel u ρ / 2) ≤ (ρ * exp (u / 2) + exp (-(u / 2))) / 2 := by
  have top_up : cosh (nextLevel u ρ / 2) ≤ cosh ((u + log ρ) / 2) := by
    rcases max_choice (u + log ρ) 0 with h | h <;> simp [nextLevel, h, one_le_cosh]
  have root_pos := sqrt_pos.2 hρ
  refine (mul_le_mul_of_nonneg_left top_up root_pos.le).trans_eq ?_
  rw [cosh_eq, exp_neg, exp_neg, add_div (u : ℝ), ← log_sqrt hρ.le, exp_add, exp_log root_pos]
  field_simp
  rw [sq_sqrt hρ.le, mul_comm]

/-- Under the honest distribution, `√ρ` times the new potential has mean at most the old potential. This is one step of
the paper's supermartingale `∏ Φ_i`, divided by `∏ √L_i`. -/
theorem Tilt.ex_potential_le (t : Tilt δ μ) (u : Fin n → ℝ≥0) (i : Fin n) :
    (μ.ex fun a => √(t.ρ a) * potential (update u i (nextLevel (u i) (t.ρ a)))) ≤ potential u := by
  let others := ∏ j ∈ Finset.univ.erase i, cosh (u j / 2)
  have split (x : ℝ≥0) : potential (update u i x) = cosh (x / 2) * others := by
    rw [potential, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have speaker : (μ.ex fun a => √(t.ρ a) * cosh (nextLevel (u i) (t.ρ a) / 2)) ≤ cosh (u i / 2) :=
    (μ.ex_mono fun a => sqrt_mul_cosh_nextLevel_le (t.ρ_pos a) (u i)).trans_eq <| by
      rw [Law.ex_div_const, Law.ex_add, Law.ex_mul_const, t.ex_ρ, Law.ex_const, one_mul, cosh_eq]
  calc _ = (μ.ex fun a => √(t.ρ a) * cosh (nextLevel (u i) (t.ρ a) / 2)) * others := by
        simp only [split, ← mul_assoc, μ.ex_mul_const _ others]
    _ ≤ cosh (u i / 2) * others := mul_le_mul_of_nonneg_right speaker (Finset.prod_pos fun _ _ => cosh_pos _).le
    _ = potential u := by rw [← split, update_eq_self]

/-- The potential grows on average by a factor of at most `1 / √V₀`, because `potential / √V` is a supermartingale and
`V` is at most 1. -/
theorem Steering.Follows.ex_potential_le (hτ : τ.Follows (value ε δ)) (hε : 0 < ε) (hε1 : ε ≤ 1) (P : Protocol n M)
    (u : Fin n → ℝ≥0) : ((τ.run P u).ex fun s => potential s.2) ≤ potential u / √(value ε δ P) := by
  have root_pos (P : Protocol n M) : 0 < √(value ε δ P) := sqrt_pos.2 (value_pos hε P)
  induction P generalizing u with
  | output b => exact le_div_self (potential_pos u).le (root_pos _) (sqrt_le_one.2 (value_le_one hε hε1 _))
  | message i μ next ih =>
    refine le_trans ?_ (div_le_div_of_nonneg_right ((τ i μ next).ex_potential_le u i) (root_pos _).le)
    rw [Steering.run, Law.ex_bind, Tilt.ex_law, ← Law.ex_div_const]
    refine μ.ex_mono_support fun a ha => ?_
    have ρ_pos := (τ i μ next).ρ_pos a
    have ρ_le := (sqrt_le_sqrt (hτ i μ next a ha)).trans_eq (sqrt_div (value_pos hε _).le _)
    generalize (τ i μ next).ρ a = ρ at ρ_pos ρ_le ⊢
    generalize update u i (nextLevel (u i) ρ) = u'
    have := potential_pos u'
    have := root_pos (next a)
    calc _ ≤ √ρ * √ρ * (potential u' / √(value ε δ (next a))) := by rw [mul_self_sqrt ρ_pos.le]; gcongr; exact ih a u'
      _ ≤ √(value ε δ (next a)) / √(value ε δ (message i μ next)) * √ρ * (potential u' / √(value ε δ (next a))) := by
        gcongr
      _ = _ := by field_simp

/-- The potential bounds an exponential moment of the number of corrupted players. -/
theorem ex_belief_pow_card_le (hδ : 0 < δ) (u : Fin n → ℝ≥0) :
    ((belief δ u).ex fun C => (1 + δ) ^ C.card) ≤ exp (n * (3 * δ ^ 2)) * potential u := by
  have one_player (x : ℝ≥0) : ((coin (honesty δ x)).ex fun honest => if !honest then 1 + δ else 1) ≤
      exp (3 * δ ^ 2) * cosh (x / 2) :=
    calc _ = 1 + δ * (1 - honesty δ x) := by simp [ex_coin (honesty_pos x).le (honesty_lt_one hδ x).le]; ring
      _ ≤ 1 + δ * (δ + x) := by gcongr; rw [honesty]; linarith [add_one_le_exp (-δ - x)]
      _ ≤ (3 * δ ^ 2 + 1) * (1 + (x / 2 : ℝ) ^ 2 / 2) := by linarith [sq_nonneg (4 * δ - x), sq_nonneg (δ * x)]
      _ ≤ _ := mul_le_mul (add_one_le_exp _) (one_add_sq_div_two_le_cosh _) (by positivity) (exp_pos _).le
  calc _ = ∏ i, (coin (honesty δ (u i))).ex fun honest => if !honest then 1 + δ else 1 := by
        rw [← Law.ex_pi_prod, belief, Law.ex_map]
        exact Law.ex_congr _ fun _ => by rw [← Finset.prod_const, Finset.prod_filter]
    _ ≤ ∏ i, exp (3 * δ ^ 2) * cosh (u i / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => by split_ifs <;> positivity) fun i _ => one_player _
    _ = _ := by simp [Finset.prod_mul_distrib, potential, exp_nat_mul]

/-! ## The attack -/

/-- Corrupt each player with probability `1 - e^(-δ)`, and then steer. -/
def headsAttack (hδ : 0 < δ) (τ : Steering n M δ) (P : Protocol n M) : Attack P :=
  .corrupt (belief δ 0) (τ.attack hδ P 0)

theorem run_headsAttack (hδ : 0 < δ) (P : Protocol n M) :
    (headsAttack hδ τ P).run ∅ = (τ.run P 0).bind fun s => (belief δ s.2).map fun C => ⟨s.1, C⟩ := by
  rw [← τ.invariant hδ P 0, headsAttack, Attack.run]
  exact Law.bind_congr _ fun C => by rw [Finset.union_empty]

variable {P : Protocol n M}

theorem pr_tails_headsAttack (hτ : τ.Follows (value ε δ)) (hε : 0 < ε) (hδ : 0 < δ) (large : ε ≤ value ε δ P) :
    ((headsAttack hδ τ P).run ∅).pr (·.outcome ≠ true) ≤ ε :=
  calc _ = (τ.run P 0).pr (·.1 ≠ true) := by
        rw [run_headsAttack, Law.pr_bind, Law.pr_eq]
        exact Law.ex_congr _ fun ⟨b, u⟩ => by cases b <;> simp
    _ ≤ ε ^ 2 / value ε δ P := hτ.pr_tails_le hε P 0
    _ ≤ ε ^ 2 / ε := by gcongr
    _ = ε := by field_simp

/-- The final number `k` of corrupted players has `E (1 + δ)^k ≤ e^(3δ²n) / √ε`. -/
theorem ex_pow_card_headsAttack (hτ : τ.Follows (value ε δ)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (large : ε ≤ value ε δ P) :
    (((headsAttack hδ τ P).run ∅).ex fun r => (1 + δ) ^ r.corrupted.card) ≤ exp (n * (3 * δ ^ 2)) / √ε :=
  calc _ ≤ exp (n * (3 * δ ^ 2)) * (τ.run P 0).ex fun s => potential s.2 := by
        rw [run_headsAttack, Law.ex_bind, ← Law.ex_const_mul]
        exact Law.ex_mono _ fun s => by simpa only [Law.ex_map] using ex_belief_pow_card_le hδ s.2
    _ ≤ exp (n * (3 * δ ^ 2)) * (potential (0 : Fin n → ℝ≥0) / √(value ε δ P)) :=
        mul_le_mul_of_nonneg_left (hτ.ex_potential_le hε hε1 P 0) (exp_pos _).le
    _ = exp (n * (3 * δ ^ 2)) / √(value ε δ P) := by rw [potential_zero, mul_one_div]
    _ ≤ exp (n * (3 * δ ^ 2)) / √ε := by gcongr

/-- **Case 2.** If `V₀ ≥ ε`, then `(3δ²n + 1.5 ln(1/ε)) / ln(1 + δ)` corruptions force heads with probability
`1 - 2ε`. -/
theorem canForce_heads [Nonempty M] (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (large : ε ≤ value ε δ P) :
    P.CanForce ((3 * δ ^ 2 * n + 3 / 2 * log (1 / ε)) / log (1 + δ)) true (1 - 2 * ε) := by
  obtain ⟨τ, hτ⟩ := exists_steering (n := n) (M := M) hε hδ
  have hℓ : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div hε hε1)
  have rate : 0 < log (1 + δ) := log_pos (by linarith)
  refine (headsAttack hδ τ P).canForce (by positivity) (pr_tails_headsAttack hτ hε hδ large) ?_
  have moment : (((headsAttack hδ τ P).run ∅).ex fun r => exp (log (1 + δ) * r.corrupted.card)) ≤
      exp (n * (3 * δ ^ 2) - log ε / 2) := by
    rw [exp_sub, ← log_sqrt hε.le, exp_log (sqrt_pos.2 hε)]
    simpa only [mul_comm (log _), exp_nat_mul, exp_log (add_pos one_pos hδ)]
      using ex_pow_card_headsAttack hτ hε hε1 hδ large
  exact pr_gt_le_of_ex_exp_le rate hε moment (by rw [one_div, log_inv]; linarith)

end AdaptiveCoinFlipping
