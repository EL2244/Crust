import RingLPN.Noise.Basic
import Shared.LinearAlgebra.Numerical

/-! # One monomial at a time

Two inequalities that use the Poisson number of monomials: the Poincaré inequality (Lemma 5.2), and a bound on the effect of
one more monomial. -/

noncomputable section
namespace RingLPN
open Complexity Finset Real

variable {n : ℕ} [NeZero n] {μ : ℝ}

/-- The variance of `g (x + X ^ j)` over a uniform position `j`. -/
def spread (g : R n → ℝ) (x : R n) : ℝ := (unif (ZMod n)).variance fun j => g (x + mono j)

/-- Averaging over another monomial does not increase the spread. -/
theorem spread_average_le (g : R n → ℝ) (x : R n) :
    spread (fun y => (unif (ZMod n)).ex fun i => g (y + mono i)) x ≤ (unif (ZMod n)).ex fun i => spread g (x + mono i) := by
  simp only [spread, Law.variance]
  refine (Law.ex_mono _ fun j => ?_).trans_eq (Law.ex_comm ..)
  rw [Law.ex_comm, ← Law.ex_sub]
  refine (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun i => ?_)
  simp only [add_right_comm x (mono i)]

/-- The Efron–Stein inequality for a sum of `t` independent monomials. -/
theorem variance_monomials_le (t : ℕ) (g : R n → ℝ) :
    (monomials n t).variance g ≤ t * (monomials n (t - 1)).ex (spread g) := by
  induction t generalizing g with
  | zero => simp [Law.variance]
  | succ t ih =>
    set g' := fun y => (unif (ZMod n)).ex fun i => g (y + mono i)
    have total : (monomials n (t + 1)).variance g = (monomials n t).ex (spread g) + (monomials n t).variance g' := by
      unfold spread
      simp only [Law.variance_eq, ex_monomials_succ, Law.ex_sub, g']
      ring
    have earlier : t * (monomials n (t - 1)).ex (spread g') ≤ t * (monomials n t).ex (spread g) := by
      obtain _ | t := t
      · simp
      · rw [ex_monomials_succ]
        exact mul_le_mul_of_nonneg_left (Law.ex_mono _ (spread_average_le g)) (Nat.cast_nonneg _)
    rw [total, Nat.add_sub_cancel, Nat.cast_succ]
    linarith [ih g']

/-- **Lemma 5.2**, the Poincaré inequality. -/
theorem poincare (hμ : 0 ≤ μ) {g : R n → ℝ} (centered : ∀ t, (monomials n t).ex g = 0) :
    ((poisson n μ).ex fun e => g e ^ 2) ≤ μ * (poisson n μ).ex (spread g) := by
  refine hasSum_le (fun t => mul_le_mul_of_nonneg_left ?_ (poissonMass_nonneg hμ t)) (hasSum_poisson hμ _)
    (hasSum_poissonMass_mul_mul (g := fun t => (monomials n (t - 1)).ex (spread g)) (hasSum_poisson hμ _))
  simpa [Law.variance_eq, centered] using variance_monomials_le t g

/-- One more monomial at most triples a probability, unless there are already more than `3 μ` monomials. -/
theorem ex_add_monomial_le (hμ : 1 ≤ μ) {g : R n → ℝ} (g0 : ∀ x, 0 ≤ g x) (g1 : ∀ x, g x ≤ 1) :
    ((poisson n μ).ex fun e => (unif (ZMod n)).ex fun j => g (e + mono j)) ≤ 3 * (poisson n μ).ex g + exp (-(μ / 3)) := by
  have pos : 0 < μ := by linarith
  set c := exp (-(4 * μ / 3))
  have more := hasSum_poissonMass_mul_mul (g := fun t => (monomials n t).ex g)
    ((hasSum_poisson pos.le _).congr_fun fun t => by rw [ex_monomials_succ])
  have tail := hasSum_poissonMass_mul_mul (r := μ) (g := fun t => 2 ^ (t - 1) * c)
    (((hasSum_poissonMass_mul_pow μ 2).mul_right c).congr_fun fun t => (mul_assoc ..).symm)
  have term (t : ℕ) : t * (monomials n t).ex g ≤ 3 * μ * (monomials n t).ex g + t * (2 ^ (t - 1) * c) := by
    have nonneg := (monomials n t).ex_nonneg g g0
    obtain few | many := le_or_gt (t : ℝ) (3 * μ)
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ((Law.ex_le_const _ g1).trans ?_) t.cast_nonneg)
    have : 1 ≤ t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ t)
    rw [← exp_log two_pos, ← exp_nat_mul, ← exp_add, Nat.cast_sub this, Nat.cast_one]
    exact one_le_exp (by nlinarith [log_two_gt_d9])
  have sum := hasSum_le (fun t => (mul_le_mul_of_nonneg_left (term t) (poissonMass_nonneg pos.le t)).trans_eq (by ring))
    more (((hasSum_poisson pos.le g).mul_left (3 * μ)).add tail)
  rw [← exp_add, show μ * (2 - 1) + -(4 * μ / 3) = -(μ / 3) by ring] at sum
  exact le_of_mul_le_mul_left (sum.trans_eq (by ring)) pos

end RingLPN
