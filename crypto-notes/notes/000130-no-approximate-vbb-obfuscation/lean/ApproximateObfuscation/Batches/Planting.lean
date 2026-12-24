import ApproximateObfuscation.Background.Majority
import Shared.Probability.Concentration.Chebyshev

/-!
# Planting a query in random batches

Suppose that a function answers just over half of all batches correctly. To answer a single query, we plant it at a random
position of a random batch, many times over, and take the majority. This fails only on the queries that spoil a batch
noticeably more often than a random query does. There are few of these, for otherwise their number in a batch would fluctuate
so much that one more could not be noticed.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Function

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Finite X] [Nonempty X]

/-- The fraction of the entries of a uniform batch that lie in a set of density `ν` has variance at most `ν / T`. -/
theorem variance_fraction_le (B : X → Prop) :
    ((unif (ι → X)).variance fun xs => (unif ι).pr fun i => B (xs i)) ≤ (unif X).pr B / Fintype.card ι := by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have one : ((unif X).variance fun x => if B x then 1 else 0) ≤ (unif X).pr B := by
    rw [Law.variance_indicator]
    exact mul_le_of_le_one_right (Law.pr_nonneg _ _) (sub_le_self _ (Law.pr_nonneg _ _))
  simp only [(unif ι).pr_eq, ex_unif ι]
  rw [Law.variance_div_const, unif_fun, Law.variance_pi_sum _ _ fun _ x => if B x then (1 : ℝ) else 0, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sq, mul_div_mul_left _ _ pos.ne']
  exact div_le_div_of_nonneg_right one pos.le

/-- **Few queries matter.** Planting `x` in a uniform batch rarely makes an event `S` much less likely. -/
theorem pr_planting_hurts_le (S : (ι → X) → Prop) {γ : ℝ} (hγ : 0 < γ) :
    ((unif X).pr fun x => ((unif (ι × (ι → X))).pr fun ω => S (update ω.2 ω.1 x)) < (unif (ι → X)).pr S - γ / 2) ≤
      1 / (Fintype.card ι * γ ^ 2) := by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let planted (x : X) := (unif (ι × (ι → X))).pr fun ω => S (update ω.2 ω.1 x)
  let hurts (x : X) := planted x < (unif (ι → X)).pr S - γ / 2
  let success (xs : ι → X) : ℝ := if S xs then 1 else 0
  let fraction (xs : ι → X) := (unif ι).pr fun i => hurts (xs i)
  let ν := (unif X).pr hurts
  have mean : (unif (ι → X)).ex fraction = ν :=
    (Law.ex_comm _ (unif ι) _).trans (((unif ι).ex_congr fun i => by
      rw [unif_fun]; exact Law.pr_pi_apply (fun _ => unif X) i hurts).trans (Law.ex_const _ _))
  -- An entry of a uniform batch may as well have been planted there.
  have resample := Law.ex_pi_update fun _ : ι => unif X
  rw [← unif_pi fun _ : ι => X] at resample
  have joint : ((unif (ι → X)).ex fun xs => success xs * fraction xs) =
      (unif X).ex fun x => planted x * if hurts x then 1 else 0 := by
    simp only [fraction, planted, pr_unif_prod, (unif ι).pr_eq, (unif (ι → X)).pr_eq, ← Law.ex_const_mul, ← Law.ex_mul_const]
    rw [Law.ex_comm _ (unif ι), Law.ex_comm (unif X) (unif ι)]
    refine Law.ex_congr _ fun i => ?_
    rw [Law.ex_comm (unif X), resample i]
    simp only [update_self, success]
  have correlated : (unif (ι → X)).covariance success fraction ≤ -(ν * γ / 2) := by
    have below : ((unif X).ex fun x => planted x * if hurts x then 1 else 0) ≤ ((unif (ι → X)).pr S - γ / 2) * ν := by
      simp only [ν, (unif X).pr_eq, ← Law.ex_const_mul]
      exact Law.ex_mono _ fun x => by split_ifs with h; exacts [by simpa using le_of_lt h, by simp]
    rw [Law.covariance_eq, joint, mean, ← Law.pr_eq]
    linarith
  have bounded : (unif (ι → X)).variance success ≤ (1 - 0) ^ 2 / 4 :=
    Law.variance_le_of_bounded _ _ fun _ _ => by simp only [success]; split_ifs <;> norm_num
  have nonneg : 0 ≤ ν := Law.pr_nonneg _ _
  have cauchySchwarz : (ν * γ / 2) ^ 2 ≤ (1 - 0) ^ 2 / 4 * (ν / Fintype.card ι) :=
    calc _ ≤ (-(unif (ι → X)).covariance success fraction) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := ((neg_sq _).trans_le (Law.covariance_sq_le ..)).trans
          (mul_le_mul bounded (variance_fraction_le hurts) (Law.variance_nonneg _ _) (by norm_num))
  change ν ≤ _
  rcases nonneg.eq_or_lt with zero | positive
  · rw [← zero]
    exact div_nonneg zero_le_one (mul_nonneg pos.le (sq_nonneg γ))
  rw [← mul_div_assoc, le_div_iff₀ pos] at cauchySchwarz
  rw [le_div_iff₀ (mul_pos pos (pow_pos hγ 2))]
  exact le_of_mul_le_mul_left (by linarith) positive

variable {L m k : ℕ}

/-- The answer to `x` that `m` trials give. A trial plants `x` at a position of a batch, and reads that position of the reply. -/
def planting (C : (ι → X) → ι → Str L) (trials : Fin m → ι × (ι → X)) (x : X) : Str L :=
  vote fun t => C (update (trials t).2 (trials t).1 x) (trials t).1

/-- If `C` gets a fraction `1 / 2 + γ` of the batches right, then planting errs on few queries. -/
theorem ex_distance_planting_le {C : (ι → X) → ι → Str L} {f : X → Str L} {γ : ℝ} (hγ : 0 < γ)
    (h : distance C (fun xs i => f (xs i)) ≤ 1 / 2 - γ) (enough : 2 * k ≤ m * γ ^ 2) :
    (((unif (ι × (ι → X))).iid (Fin m)).ex fun trials => distance (planting C trials) f) ≤
      L / 2 ^ k + 1 / (Fintype.card ι * γ ^ 2) := by
  let right (xs : ι → X) := C xs = fun i => f (xs i)
  have often : 1 / 2 + γ ≤ (unif (ι → X)).pr right := by linarith [((unif (ι → X)).pr_not right).symm.trans_le h]
  refine le_trans (ex_distance_vote_le (γ := γ / 2) _ (fun (ω : ι × (ι → X)) x => C (update ω.2 ω.1 x) ω.1) f _
    (by positivity) (by linarith) fun x harmless j => ?_) (add_le_add le_rfl (pr_planting_hurts_le right hγ))
  refine le_trans (by linarith) ((not_lt.1 harmless).trans (Law.pr_mono _ fun ω correct => ?_))
  simp only [show C _ = _ from correct, update_self]

end ApproximateObfuscation
