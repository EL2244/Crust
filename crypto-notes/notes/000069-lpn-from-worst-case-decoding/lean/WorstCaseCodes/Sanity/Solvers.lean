import Shared.Cryptography.Noise.Basic
import WorstCaseCodes.Sanity.Assumption

/-!
# The hypotheses of Theorem 3.1 can be met

Exhaustive search is a solver, if a slow one. So whatever the constant in the theorem is, there are parameters, a solver and
a self-dual code to which it applies.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter LinearCode Matrix

/-- A random code of length `m = 8k + 24` usually has distance above `m / 4`. -/
private theorem pr_light_codeword_le (k : ℕ) :
    ((unif (Matrix (Fin (8 * k + 24)) (Fin k) F2)).pr fun A => ∃ s, s ≠ 0 ∧ hammingNorm (A *ᵥ s) ≤ 2 * (k + 3)) ≤ 1 / 4 := by
  have each (s : Str k) : ((unif (Matrix (Fin (8 * k + 24)) (Fin k) F2)).pr fun A =>
      s ≠ 0 ∧ hammingNorm (A *ᵥ s) ≤ 2 * (k + 3)) ≤ Real.exp (-1) ^ (k + 3) := by
    by_cases zero : s = 0
    · exact (Law.pr_eq_zero _ fun _ both => both.1 zero).trans_le (by positivity)
    have weights := (law_comp (Noise.law_mulVec (ι := Fin (8 * k + 24)) zero) hammingNorm).trans law_hammingNorm
    have tail := hoeffding_binomial_lower (p := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num) (8 * k + 24) (by norm_num)
    rw [Fintype.card_fin] at weights
    rw [← weights, pr_law] at tail
    refine le_trans (Law.pr_mono _ fun A both => (Nat.cast_le.2 both.2).trans_eq (by push_cast; ring)) (tail.trans_eq ?_)
    rw [← Real.exp_nat_mul]
    exact congrArg _ (by push_cast; ring)
  calc _ ≤ Fintype.card (Str k) * (1 / 2 : ℝ) ^ (k + 3) := Law.pr_exists_le_card_mul_const _ fun s =>
        (each s).trans (pow_le_pow_left₀ (Real.exp_pos _).le (by numerical) _)
    _ = (2 * (1 / 2)) ^ k / 8 := by rw [mul_pow, show Fintype.card (Str k) = 2 ^ k by simp]; push_cast; ring
    _ ≤ 1 / 4 := by norm_num

/-- Search for a secret that violates at most `t` of the equations. -/
private def search {k m : ℕ} (t : ℕ) (q : Equations k m) : Str k :=
  Classical.epsilon fun s => hammingNorm (q.1 *ᵥ s + q.2) ≤ t

/-- The search fails only if there are more than `t` errors, or the code has distance at most `2t`. -/
private theorem search_fails_le (k m t : ℕ) (τ : ℝ) :
    1 - solveProb τ (fun q : Equations k m => .pure (search t q)) ≤ (bernoulliBits (Fin m) τ).pr (t < hammingNorm ·) +
      (unif (Matrix (Fin m) (Fin k) F2)).pr fun A => ∃ s, s ≠ 0 ∧ hammingNorm (A *ᵥ s) ≤ 2 * t := by
  have failure : 1 - solveProb τ (fun q : Equations k m => .pure (search t q)) =
      (unif (Matrix (Fin m) (Fin k) F2)).ex fun A => (unif (Str k)).ex fun s =>
        (bernoulliBits (Fin m) τ).pr fun e => ¬search t (A, A *ᵥ s + e) = s :=
    ((lpn k m τ).planted.pr_not fun p => search t p.1 = p.2).symm
  rw [failure]
  refine Law.ex_le_add_pr _ (Law.pr_nonneg _ _) (fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) fun A far => ?_
  refine Law.ex_le_const _ fun s => Law.pr_mono _ fun e wrong => not_le.1 fun light => ?_
  have found : hammingNorm (A *ᵥ search t (A, A *ᵥ s + e) + (A *ᵥ s + e)) ≤ t :=
    Classical.epsilon_spec (p := fun s' => hammingNorm (A *ᵥ s' + (A *ᵥ s + e)) ≤ t)
      ⟨s, by rwa [LinearBits.add_add_cancel_left]⟩
  have near := (hammingNorm_add_le _ e).trans (Nat.add_le_add found light)
  rw [← add_assoc, LinearBits.add_add_cancel_right, ← mulVec_add, ← two_mul] at near
  exact far ⟨_, mt LinearBits.add_eq_zero.1 wrong, near⟩

/-- With enough equations, LPN at the rate 1/32 can be solved. -/
theorem solver_exists (k : ℕ) : ∃ solver : Solver k (8 * k + 24), 1 / 2 ≤ solveProb (1 / 32) solver := by
  have heavy : (bernoulliBits (Fin (8 * k + 24)) (1 / 32)).pr (k + 3 < hammingNorm ·) ≤ 1 / 4 := by
    rw [pr_bernoulli_hammingNorm (by norm_num) (by norm_num) (k + 3 < ·)]
    simp only [← Nat.cast_lt (α := ℝ)]
    refine (Law.pr_gt_le _ Nat.cast_nonneg (Nat.cast_pos.2 (by omega))).trans_eq ?_
    rw [ex_binomial_cast (by norm_num) (by norm_num), Fintype.card_fin, div_eq_iff (Nat.cast_ne_zero.2 (by omega))]
    push_cast
    ring
  refine ⟨fun q => .pure (search (k + 3) q), ?_⟩
  have fails := (search_fails_le k (8 * k + 24) (k + 3) (1 / 32)).trans (add_le_add heavy (pr_light_codeword_le k))
  linarith only [fails]

/-- For every constant `c`, all the hypotheses of `DecoderFromSolver` hold together, and for a code of dimension `n / 2`. -/
theorem hypotheses_can_be_met {γ : ℝ} (pos : 0 < γ) (le : γ ≤ 1) (c : ℝ) :
    ∃ (n m : ℕ) (w τ ε : ℝ) (solver : Solver (n / 2) m) (G : Matrix (Fin n) (Fin n) F2),
      0 < n ∧ 0 < m ∧ c ≤ w ∧ τ ≤ 1 / 2 ∧ 0 < ε ∧ c * w ^ (2 + γ) * Real.log (4 * m * n / ε) ≤ τ * n ∧
      ε ≤ solveProb τ solver ∧ SelfOrthogonal (ofGenerator G) ∧ (ofGenerator G).DistanceAtLeast (n * w ^ (-γ / 3)) ∧
      2 * (ofGenerator G).dim = n := by
  have conditions : ∀ᶠ n : ℕ in atTop, 0 < n ∧ c ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      c * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 + γ) * Real.log (4 * (8 * (n / 2) + 24 : ℕ) * n / (1 / 2)) ≤ 1 / 32 * n ∧
      n * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (-γ / 3) ≤ 1 / 10 * n := by growth
  obtain ⟨t, large⟩ := eventually_atTop.1 (conditions.and good_codes_exist)
  obtain ⟨⟨n_pos, many, condition, distance⟩, codes⟩ := large (2 * t) (by omega)
  obtain ⟨C, orthogonal, dimension, far⟩ := codes (even_two_mul t)
  obtain ⟨solver, solves⟩ := solver_exists (2 * t / 2)
  refine ⟨2 * t, _, _, _, _, solver, echelon C, n_pos, by omega, many, by norm_num, by norm_num, condition, solves, ?_⟩
  rw [show ofGenerator (echelon C) = C from span_echelon C]
  exact ⟨orthogonal, far.mono le_rfl distance, dimension⟩

end WorstCaseCodes
