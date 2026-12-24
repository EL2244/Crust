import Mathlib
import Shared.Cryptography.Noise.Basic
import Shared.Cryptography.Noise.Elimination
import Shared.Probability.Concentration.Binomial

/-!
# Tests of the definition of LPN

The problem is hard where it should be hard for trivial reasons, and easy where it should be easy. With many equations
an instance is far from uniform, so the assumption is about computation.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Noise NoisyEquations Real

variable {k m S : ℕ} {η ε : ℝ}

/-- A fixed guess is right with probability `2⁻ᵏ`. -/
theorem lpn_guess (s : Str k) : ((lpn k m η).planted.pr fun p => p.2 = s) = 1 / 2 ^ k := by
  rw [← Law.pr_map _ Prod.snd (· = s), show (lpn k m η).planted.map Prod.snd = unif _ by simp [planted, lpn], pr_unif_eq]
  simp

/-- At the rate 1/2 no circuit has any advantage. -/
theorem lpn_half : (lpn k m (1 / 2)).DecisionHard S 0 := by
  rw [DecisionHard, sample_eq, Law.prod]
  refine .of_eq (Law.bind_congr _ fun A => (Law.bind_congr _ fun s => ?_).trans (Law.bind_const _ _))
  rw [lpn, bernoulli_half]
  exact law_comp (law_add_left (A *ᵥ s)) (Prod.mk A)

/-- With far fewer equations than unknowns, no circuit has much advantage. -/
theorem lpn_few_equations : (lpn k m η).DecisionHard S (2 ^ m / 2 ^ k) := by
  simp only [DecisionHard, sample_eq, Law.prod, lpn]
  refine Close.indist ((Close.of_bad (unif (Matrix (Fin m) (Fin k) F2)) fun A good => ?_).mono
    (pr_dependent_rows.trans_eq (by simp)))
  obtain ⟨G, right⟩ := exists_rightInverse (not_not.1 good)
  have uniform := law_additive (mulVec_add A) fun b => ⟨G *ᵥ b, by simp [right]⟩
  exact (Law.bind_comm _ _ _).trans ((Law.bind_congr _ fun e =>
    law_comp ((law_comp uniform _).trans (law_add_right e)) (Prod.mk A)).trans (Law.bind_const _ _))

/-- Without noise, Gaussian elimination finds the secret. -/
theorem lpn_without_noise (h : (lpn k m 0).SearchHard (21 * m ^ 5 + 2 * k * m) ε) (le : k ≤ m) : 1 - 2 ^ k / 2 ^ m ≤ ε := by
  have p := IsProj.id (α := Matrix (Fin m) (Fin k) F2 × Str m)
  have key := h (fun p => generalizedInverse p.1 *ᵥ p.2) ((ringCirc_F2.mulVec ((hasCirc_generalizedInverse (n := m) ringCirc_F2
    (IsProj.op (fun x _ => x⁻¹) .id .id) (by simp) (by simpa)).comp_proj p.fst) (p.snd.hasCirc (s := 0))).mono (by simp))
  have none : bernoulliBits (Fin m) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]
    exact Law.pi_pure _
  have rare := pr_dependent_columns (F := F2) (ι := Fin m) (κ := Fin k)
  simp only [Law.pr_not, Fintype.card_fin, ZMod.card, Nat.cast_ofNat] at rare
  refine le_trans (sub_le_comm.1 rare) (le_trans ?_ key)
  simp only [planted, lpn, none, Law.map_pure, add_zero]
  exact Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun A good => (Law.pr_eq_one _ (generalizedInverse_mulVec good)).ge

/-- With many equations, an instance is close to a codeword and a uniform vector is not. -/
theorem lpn_far (h0 : 0 ≤ η) {δ : ℝ} (hδ : 0 ≤ δ) (gap : η + 2 * δ ≤ 1 / 2) :
    1 - (2 ^ k + 1) * exp (-(2 * m * δ ^ 2)) ≤ statDist (lpn k m η).sample (unif _) := by
  have h1 : η ≤ 1 := by linarith
  let near (p : Matrix (Fin m) (Fin k) F2 × Str m) := ∃ s, (hammingNorm (p.1 *ᵥ s + p.2) : ℝ) < m * (η + δ)
  have real : (lpn k m η).sample.pr (¬near ·) ≤ exp (-(2 * m * δ ^ 2)) := by
    simp only [sample_eq, Law.pr_bind]
    refine Law.ex_le_const _ fun A => Law.ex_le_const _ fun s => le_trans ?_ (hoeffding_binomial_upper h0 h1 m hδ)
    refine le_trans ((bernoulliBits (Fin m) η).pr_mono fun e (far : ¬near (A, A *ᵥ s + e)) => not_lt.1 fun lt => far ⟨s, ?_⟩)
      ((pr_bernoulli_hammingNorm h0 h1 fun w => m * (η + δ) ≤ w).trans (by rw [Fintype.card_fin])).le
    rwa [LinearBits.add_add_cancel_left]
  have ideal : (unif _).pr near ≤ 2 ^ k * exp (-(2 * m * δ ^ 2)) := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun A => (Law.pr_exists_le_card_mul_const _ (p := exp (-(2 * m * δ ^ 2))) fun s => ?_).trans (by simp)
    refine (pr_unif_comp (law_add_left (A *ᵥ s)) fun b => (hammingNorm b : ℝ) < m * (η + δ)).trans_le ?_
    rw [← pr_law hammingNorm fun w => (w : ℝ) < m * (η + δ), law_hammingNorm, Fintype.card_fin]
    exact (Law.pr_mono _ fun w lt => lt.le.trans (mul_le_mul_of_nonneg_left (by linarith) m.cast_nonneg)).trans
      (hoeffding_binomial_lower (by norm_num) (by norm_num) m hδ)
  rw [Law.pr_not] at real
  linarith [(close_statDist (lpn k m η).sample (unif _)).pr_le near]

end Cryptography
