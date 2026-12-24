import CoinFlipping.Statements
import CoinFlipping.Teams.Prediction
import CoinFlipping.Teams.Step
import Shared.LinearAlgebra.Numerical

/-!
# Finding a team (Theorems 8.1 and 2.1)

A short list predicts nearly all of the spectral sample of `A` (`exists_predictable_list`). With such lists, a walk can
be extended for as long as its chance of ending in `B` is correlated with starting in `A` (`exists_step`), and this
cannot go on for long (`exists_uncorrelated_walk`). The final walk gives the team (`Coupling.exists_team`).
-/

namespace CoinFlipping

open Real

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- Suppose that a step of size `s` lowers `‖g‖²` by `Δ` whenever `g` is correlated with `f`. Then within `1 / Δ` steps
the correlation is gone. -/
theorem exists_uncorrelated_walk {f g : Ω → ℝ} {θ s Δ : ℝ} (hΔ : 0 < Δ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (step : ∀ g : Ω → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → θ ≤ |(unif Ω).covariance f g| →
      ∃ c : Coupling n s, (𝔼 fun x => c.markov g x ^ 2) ≤ (𝔼 fun x => g x ^ 2) - Δ) :
    ∃ j : ℕ, j * Δ ≤ 1 ∧ ∃ c : Coupling n (j * s), |(unif Ω).covariance f (c.markov g)| < θ := by
  by_contra! correlated
  have bounded {t : ℝ} (c : Coupling n t) (x : Ω) : 0 ≤ c.markov g x ∧ c.markov g x ≤ 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => (hg _).1, Law.ex_le_const _ fun _ => (hg _).2⟩
  have nonneg (h : Ω → ℝ) : 0 ≤ 𝔼 fun x => h x ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have walk (j : ℕ) : ∃ c : Coupling n (j * s), (𝔼 fun x => c.markov g x ^ 2) ≤ 1 - j * Δ := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_mul, sub_zero]
      exact ⟨.stay n, Law.ex_le_const _ fun x => pow_le_one₀ (bounded _ x).1 (bounded _ x).2⟩
    | succ j ih =>
      obtain ⟨rest, norm⟩ := ih
      obtain ⟨first, lowers⟩ := step _ (bounded rest) (correlated j (by linarith [nonneg (rest.markov g)]) rest)
      obtain ⟨c, hc⟩ := first.exists_comp rest
      rw [Nat.cast_succ, show (j + 1) * s = s + j * s by ring]
      exact ⟨c, by rw [hc]; linarith⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / Δ)
  obtain ⟨c, norm⟩ := walk j
  linarith [(div_lt_iff₀ hΔ).1 hj, nonneg (c.markov g)]

/-- The size of the team, with `r = √d`: twice the number of steps, times the length of a list. -/
theorem team_size_le {r : ℝ} (hr : 4 ≤ r) : 9 ^ (2 * r) * r ^ 6 * (r ^ 2 * exp (20 * r) + 1) ≤ exp (28 * r) := by
  have r0 : 0 < r := by linarith
  have nine : 9 ^ (2 * r) ≤ exp (5 * r) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (by numerical : log 9 ≤ 5 / 2) r0.le]
  have power : 2 * r ^ 8 ≤ exp (3 * r) := calc
    _ ≤ 2 * (4 * exp (r / 4 - 1)) ^ 8 := by gcongr; linarith [add_one_le_exp (r / 4 - 1)]
    _ = 2 * 4 ^ 8 * exp (8 * (r / 4 - 1)) := by rw [mul_pow, ← exp_nat_mul, mul_assoc]; norm_num
    _ ≤ exp 12 * exp (8 * (r / 4 - 1)) := by gcongr; numerical
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  have one : 1 ≤ r ^ 2 * exp (20 * r) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_exp (by linarith))
  calc _ ≤ 9 ^ (2 * r) * r ^ 6 * (r ^ 2 * exp (20 * r) + r ^ 2 * exp (20 * r)) := by gcongr
    _ = 9 ^ (2 * r) * (2 * r ^ 8) * exp (20 * r) := by ring
    _ ≤ exp (5 * r) * exp (3 * r) * exp (20 * r) := by gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- **Theorem 8.1.** -/
theorem exists_team {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) (hθ' : θ ≤ 1) {A B : Set (Fin n → Bool)} (hAB : Disjoint A B)
    (hA : totalInfluence (unif _) (· ∈ A) ≤ K) :
    ∃ Q : Finset (Fin n), Q.card ≤ Real.exp (112 * √K / θ) ∧
      (unif _).pr (· ∈ A) * (unif _).pr (· ∈ B) - θ ≤ (unif _).pr (CanLeave Q A) + (unif _).pr (CanLeave Q B) := by
  classical
  have hf : totalInfluence (unif _) (fun x => decide (x ∈ A)) ≤ K := by simpa [totalInfluence, influence] using hA
  -- Put `δ = θ² / 16` and `K / δ = r²`.
  obtain ⟨r, hr⟩ : ∃ r, r = 4 * √K / θ := ⟨_, rfl⟩
  have four : 4 ≤ r := hr ▸ (le_div_iff₀ hθ).2 (by linarith [one_le_sqrt.2 hK])
  have r0 : 0 < r := by linarith
  have hK' : K = θ ^ 2 * r ^ 2 / 16 := by rw [hr, div_pow, mul_pow, sq_sqrt (by linarith)]; field_simp; norm_num
  obtain ⟨C, hC, predicts⟩ := exists_predictable_list (δ := θ ^ 2 / 16) hK (by positivity)
    (by linarith [pow_le_one₀ (n := 2) hθ.le hθ']) hf
  rw [show K / (θ ^ 2 / 16) = r ^ 2 by rw [hK']; field_simp, sqrt_sq r0.le] at predicts
  obtain ⟨j, few, c, uncorrelated⟩ := exists_uncorrelated_walk (g := fun x => if x ∈ B then 1 else 0) (by positivity)
    (fun x => by split_ifs <;> norm_num) fun g => exists_step (k := 2 * r) (m := r ^ 2 * exp (20 * r)) hK hθ hθ'
      (by positivity) (by positivity) hf hC (le_trans (by linarith) predicts)
  obtain ⟨Q, small, leaves⟩ := c.exists_team hAB
  refine ⟨Q, small.trans ?_, le_trans ?_ leaves⟩
  · have nine : (0 : ℝ) < 9 ^ (2 * r) := by positivity
    rw [show θ ^ 6 / (2048 * 9 ^ (2 * r) * K ^ 2) = 2 * (θ ^ 2 * r ^ 2 / 16) / (9 ^ (2 * r) * r ^ 6) by
      rw [hK']; field_simp; norm_num, ← hK', ← mul_div_assoc, div_le_one (by positivity)] at few
    rw [show 112 * √K / θ = 28 * r by rw [hr]; ring, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (team_size_le four)
    linarith [mul_le_mul_of_nonneg_left hK j.cast_nonneg]
  · -- The walk leads from `A` to `B` with probability about `μ(A) μ(B)`.
    have sign (x : Ω) : bitSign (decide (x ∈ A)) = 1 - 2 * if x ∈ A then 1 else 0 := by
      by_cases h : x ∈ A <;> norm_num [h]
    have both : (c.walk.ex fun w => (if w.x ∈ A then 1 else 0) * if w.x' ∈ B then 1 else 0) =
        c.walk.pr fun w => w.x ∈ A ∧ w.x' ∈ B := Law.ex_congr _ fun w => by by_cases h : w.x ∈ A <;> simp [h]
    simp only [Law.covariance_eq, sign, sub_mul, one_mul, mul_assoc, Law.ex_sub, Law.ex_const_mul, Law.ex_const,
      c.ex_markov] at uncorrelated
    rw [c.ex_mul_markov, both, ← Law.pr_eq, ← Law.pr_eq] at uncorrelated
    linarith [(abs_lt.1 uncorrelated).2]

theorem twoSets : TwoSets := fun _ _ _ hK hθ hθ' _ _ hAB hA => exists_team hK hθ hθ' hAB hA

/-- **Theorem 2.1** is the case in which `B` is the complement of `A`. -/
theorem influentialTeam : InfluentialTeam := by
  intro n K θ hK hθ hθ' f μ hf
  obtain ⟨Q, small, leaves⟩ := exists_team (A := {x | f x = true}) (B := {x | f x = false}) hK hθ hθ'
    (Set.disjoint_left.2 fun x h h' => Bool.noConfusion (h.symm.trans h'))
    (by simpa [totalInfluence, influence] using hf)
  refine ⟨Q, small, ?_⟩
  rw [influence_eq_add, Law.variance_indicator, ← Law.pr_not]
  simpa using leaves

end CoinFlipping
