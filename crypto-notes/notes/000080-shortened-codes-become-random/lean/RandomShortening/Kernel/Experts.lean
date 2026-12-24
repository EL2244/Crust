import Shared.Probability.Concentration.SubGaussian
import RandomShortening.Basic.Naming
import RandomShortening.Predictors

/-!
# Predicting with expert advice

Suppose that for a noticeable fraction of runs, one of `2 ^ (H b)` experts guesses all `b` rows of the run, at `L` bits per
row. Which expert that is may depend on the whole run. An observer who reads the rows one at a time and reweights the
experts by Bayes' rule does nearly as well, so at some point along the way it predicts the next row to within `H + L`
bits. It is told that point by being shown some rows, which is cheap because they come from a short list.
-/

noncomputable section

namespace RandomShortening.Kernel

open Classical Finset

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (Ω : Finset V) (Θ : Submodule F V)

/-- The probability that the expert `Q` guesses `x` modulo `Θ`. Rows that are not on the list are skipped. -/
def likelihood (Q : Law V) (x : V) : ℝ := if x ∈ Ω then Q.pr (· - x ∈ Θ) else 1

theorem likelihood_nonneg (Q : Law V) (x : V) : 0 ≤ likelihood Ω Θ Q x := by
  unfold likelihood
  split_ifs
  exacts [Q.pr_nonneg _, zero_le_one]

theorem likelihood_mixture (Γ : Law (Law V)) (x : V) : likelihood Ω Θ (Γ.bind id) x = Γ.ex (likelihood Ω Θ · x) := by
  unfold likelihood
  split_ifs <;> simp

/-- Bayes' rule. -/
theorem exists_posterior {α : Type} (Γ : Law α) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    ∃ Γ' : Law α, ∀ φ : α → ℝ, (Γ.ex fun a => w a * φ a) = Γ.ex w * Γ'.ex φ := by
  rcases (Γ.ex_nonneg w hw).eq_or_lt with zero | pos
  · refine ⟨Γ, fun φ => ?_⟩
    rw [← zero, zero_mul, Γ.ex_congr_support (ψ := fun _ => 0), Law.ex_const]
    exact fun a ha => by rw [(Γ.ex_eq_zero_iff hw).1 zero.symm a ha, zero_mul]
  · refine ⟨Γ.tilt (w · / Γ.ex w) (fun a => div_nonneg (hw a) pos.le) (by rw [Law.ex_div_const, div_self pos.ne']),
      fun φ => ?_⟩
    rw [Law.ex_tilt, ← Law.ex_const_mul]
    exact Γ.ex_congr fun a => by field_simp

/-- From a prior `Γ` on the experts, the observer can arrive at only few guesses within `b` rows. If none of them is any
good for one row, then the experts together are no good for `b` rows. -/
theorem exists_guesses (s : ℝ) (b : ℕ) (Γ : Law (Law V)) :
    ∃ guesses : Finset (Law V), #guesses ≤ (#Ω + 2) ^ b ∧ ∀ (ν : Law V) (θ : ℝ), 0 ≤ θ →
      (∀ Q ∈ guesses, ν.ex (likelihood Ω Θ Q · ^ s) ≤ θ) →
      (ν.iid (Fin b)).ex (fun u => (Γ.ex fun Q => ∏ i, likelihood Ω Θ Q (u i)) ^ s) ≤ θ ^ b := by
  induction b generalizing Γ with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ b ih =>
    choose later few bound using ih
    choose post bayes using fun x => exists_posterior Γ (likelihood_nonneg Ω Θ · x)
    let next := insert Γ (Ω.image post)
    refine ⟨insert (Γ.bind id) (next.biUnion later), ?_, fun ν θ hθ poor => ?_⟩
    · have : #next ≤ #Ω + 1 := (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
      calc _ ≤ (#Ω + 1) * (#Ω + 2) ^ b + (#Ω + 2) ^ b := (card_insert_le ..).trans <| Nat.add_le_add
              ((card_biUnion_le_card_mul _ _ _ fun Γ' _ => few Γ').trans (Nat.mul_le_mul_right _ this))
              (Nat.one_le_pow _ _ (by omega))
        _ = _ := by ring
    have update (x : V) : ∃ Γ' ∈ next, ∀ φ : Law V → ℝ,
        (Γ.ex fun Q => likelihood Ω Θ Q x * φ Q) = likelihood Ω Θ (Γ.bind id) x * Γ'.ex φ := by
      by_cases hx : x ∈ Ω
      · exact ⟨post x, mem_insert_of_mem (mem_image_of_mem _ hx), likelihood_mixture Ω Θ Γ x ▸ bayes x⟩
      · exact ⟨Γ, mem_insert_self .., by simp [likelihood, hx]⟩
    calc _ = ν.ex fun x => (ν.iid (Fin b)).ex fun u =>
            (Γ.ex fun Q => likelihood Ω Θ Q x * ∏ i, likelihood Ω Θ Q (u i)) ^ s := by
          rw [Law.iid, Law.pi_finCons]
          simp [Fin.prod_univ_succ]
      _ ≤ ν.ex fun x => likelihood Ω Θ (Γ.bind id) x ^ s * θ ^ b := ν.ex_mono fun x => by
          obtain ⟨Γ', mem, rule⟩ := update x
          have nonneg (u : Fin b → V) : 0 ≤ Γ'.ex fun Q => ∏ i, likelihood Ω Θ Q (u i) :=
            Γ'.ex_nonneg _ fun Q => prod_nonneg fun i _ => likelihood_nonneg ..
          simp only [rule, Real.mul_rpow (likelihood_nonneg ..) (nonneg _), Law.ex_const_mul]
          exact mul_le_mul_of_nonneg_left
            (bound Γ' ν θ hθ fun Q hQ => poor Q (mem_insert_of_mem (mem_biUnion.2 ⟨Γ', mem, hQ⟩)))
            (Real.rpow_nonneg (likelihood_nonneg ..) s)
      _ ≤ θ ^ (b + 1) := by
          rw [Law.ex_mul_const, pow_succ']
          exact mul_le_mul_of_nonneg_right (poor _ (mem_insert_self ..)) (pow_nonneg hθ b)

variable {Ω Θ}

/-- A small power of the likelihood measures the mean surprise, since the surprise is capped. -/
theorem ex_likelihood_rpow_le {ν Q : Law V} {D : ℕ} {s c : ℝ} (hs : 0 < s) (small : s * D ^ 2 ≤ 1)
    (misses : ν.pr (· ∉ Ω) * D ≤ 1) (surprised : c + 2 ≤ ν.ex (Predictor.surprise ⟨Θ, Q⟩ D)) :
    ν.ex (likelihood Ω Θ Q · ^ s) ≤ 2 ^ (-(s * c)) := by
  let X (x : V) : ℝ := if x ∈ Ω then Predictor.surprise ⟨Θ, Q⟩ D x else 0
  have range (x : V) : 0 ≤ X x ∧ X x ≤ D := by
    simp only [X]
    split_ifs
    exacts [⟨Predictor.surprise_nonneg .., Predictor.surprise_le ..⟩, ⟨le_rfl, D.cast_nonneg⟩]
  have mean : c + 1 ≤ ν.ex X := by
    have : ν.ex (Predictor.surprise ⟨Θ, Q⟩ D) ≤ ν.ex fun x => X x + if x ∉ Ω then (D : ℝ) else 0 :=
      ν.ex_mono fun x => by by_cases hx : x ∈ Ω <;> simp [X, hx, Predictor.surprise_le]
    rw [Law.ex_add, Law.ex_ite ν (· ∉ Ω)] at this
    linarith
  have below (x : V) : likelihood Ω Θ Q x ≤ 2 ^ (-X x) := by
    simp only [likelihood, X]
    split_ifs
    · rw [Predictor.surprise, neg_neg, Real.two_rpow_logb (lt_max_of_lt_right (by positivity))]
      exact le_max_left ..
    · simp
  set t := Real.log 2 * s with ht
  have t_pos : 0 < t := mul_pos (Real.log_pos one_lt_two) hs
  have t_small : t * D ^ 2 ≤ 1 := by
    rw [ht, mul_assoc]
    exact mul_le_one₀ Real.log_two_lt_one.le (by positivity) small
  calc _ ≤ ν.ex fun x => Real.exp (-t * ν.ex X) * Real.exp (-t * (X x - ν.ex X)) := ν.ex_mono fun x => by
          refine (Real.rpow_le_rpow (likelihood_nonneg ..) (below x) hs.le).trans_eq ?_
          rw [← Real.rpow_mul two_pos.le, Real.rpow_def_of_pos two_pos, ← Real.exp_add, ht]
          congr 1
          ring
    _ ≤ Real.exp (-t * ν.ex X) * Real.exp (((D : ℝ) - 0) ^ 2 / 4 * (-t) ^ 2 / 2) := by
          rw [Law.ex_const_mul]
          exact mul_le_mul_of_nonneg_left (Law.subGaussian_of_bounded (fun x _ => range x) (-t)) (Real.exp_pos _).le
    _ ≤ _ := by
          rw [← Real.exp_add, Real.rpow_def_of_pos two_pos, Real.exp_le_exp, mul_neg, ← mul_assoc, ← ht]
          linarith [mul_le_mul_of_nonneg_left mean t_pos.le, mul_le_mul_of_nonneg_left t_small t_pos.le]

variable (Ω Θ) in
/-- The expert `Q` guesses all the rows `u`, at `L` bits per row. -/
def Explains {b : ℕ} (L : ℝ) (Q : Law V) (u : Fin b → V) : Prop := 2 ^ (-(L * b)) ≤ ∏ i, likelihood Ω Θ Q (u i)

/-- **Prediction with expert advice.** If one of `2 ^ (H b)` experts explains the run at `L` bits per row, with a
probability that is not exponentially small, then a predictor of value about `H + L` can be named. -/
theorem predict_of_experts {D b τ : ℕ} {H L : ℝ} (hD : 0 < D) (hb : 0 < b) (hτ : τ * D ^ 2 ≤ b) (short : #Ω ≤ 2 ^ D)
    (experts : Finset (Law V)) (few : #experts ≤ (2 : ℝ) ^ (H * b)) :
    CanName ((D + 2) * b : ℕ)
      {ν : Law V | ν.pr (· ∉ Ω) * D ≤ 1 ∧ 2⁻¹ ^ τ ≤ (ν.iid (Fin b)).pr fun u => ∃ Q ∈ experts, Explains Ω Θ L Q u}
      fun ν Q => ν.ex (Predictor.surprise ⟨Θ, Q⟩ D) ≤ H + L + 4 := by
  refine .of_nonempty fun ν₀ h₀ => ?_
  obtain ⟨-, Q₀, hQ₀, -⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le (by positivity) h₀.2)
  have nonempty : experts.Nonempty := ⟨Q₀, hQ₀⟩
  obtain ⟨s, hs, unit⟩ : ∃ s : ℝ, 0 < s ∧ s * D ^ 2 = 1 :=
    have : (0 : ℝ) < D ^ 2 := pow_pos (Nat.cast_pos.2 hD) 2
    ⟨_, inv_pos.2 this, inv_mul_cancel₀ this.ne'⟩
  obtain ⟨guesses, card, bound⟩ := exists_guesses Ω Θ s b (unifOn experts nonempty)
  refine ⟨guesses, ?_, fun ν ⟨misses, often⟩ => ?_⟩
  · have : #Ω + 2 ≤ 2 ^ (D + 2) := by have := Nat.one_le_two_pow (n := D); rw [pow_add]; omega
    rw [Real.rpow_natCast, pow_mul]
    exact_mod_cast card.trans (Nat.pow_le_pow_left this b)
  by_contra poor
  let total (u : Fin b → V) : ℝ := (unifOn experts nonempty).ex fun Q => ∏ i, likelihood Ω Θ Q (u i)
  have nonneg (u : Fin b → V) (Q : Law V) : 0 ≤ ∏ i, likelihood Ω Θ Q (u i) := prod_nonneg fun i _ => likelihood_nonneg ..
  have upper : (ν.iid (Fin b)).ex (total · ^ s) ≤ ((2 : ℝ) ^ (-(s * (H + L + 2)))) ^ b :=
    bound ν _ (by positivity) fun Q hQ => ex_likelihood_rpow_le hs unit.le misses <| by
      linarith [not_le.1 fun h => poor ⟨Q, hQ, h⟩]
  have lower (u : Fin b → V) : (∃ Q ∈ experts, Explains Ω Θ L Q u) → (2 : ℝ) ^ ((-(L * b) - H * b) * s) ≤ total u ^ s := by
    rintro ⟨Q, hQ, explains⟩
    rw [Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hs.le
    have : (2 : ℝ) ^ (-(L * b)) ≤ _ := le_trans explains (single_le_sum (fun Q _ => nonneg u Q) hQ)
    simp only [total, ex_unifOn, Real.rpow_sub two_pos]
    exact div_le_div₀ (sum_nonneg fun Q _ => nonneg u Q) this (Nat.cast_pos.2 nonempty.card_pos) few
  -- By Markov's inequality the two bounds are at odds.
  have markov := (often.trans (Law.pr_mono _ lower)).trans <|
    (Law.pr_ge_le _ (fun u => Real.rpow_nonneg (Law.ex_nonneg _ _ (nonneg u)) s) (by positivity)).trans
      (div_le_div_of_nonneg_right upper (by positivity))
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_sub two_pos, Real.rpow_le_rpow_left_iff one_lt_two] at markov
  have : (τ : ℝ) ≤ s * b := by
    have := mul_le_mul_of_nonneg_left (by exact_mod_cast hτ : (τ : ℝ) * D ^ 2 ≤ b) hs.le
    rwa [mul_left_comm, unit, mul_one] at this
  linarith [mul_pos hs (Nat.cast_pos.2 hb : (0 : ℝ) < b)]

end RandomShortening.Kernel
