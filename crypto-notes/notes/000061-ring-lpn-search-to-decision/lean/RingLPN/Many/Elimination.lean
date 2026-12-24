import RingLPN.Noise.Basic
import RingLPN.Programs.Arithmetic
import Shared.Probability.RandomLinear

/-! # Gaussian elimination on the kept equations (Step 2 of Proposition 6.1) -/

noncomputable section
namespace RingLPN.Many
open Complexity Finset Real

/-- A draw from `ψ` with probability `κ`, and otherwise nothing. -/
def sometimes {α : Type} (κ : ℝ) (ψ : Law α) : Law (Option α) := (coin κ).bind fun b => if b then ψ.map some else .pure none

variable {n M : ℕ} [NeZero n] {κ q : ℝ}

/-- An equation of plain LPN. It claims a value for `(a s)[0] = ∑ a[-j] s[j]`, where `a` is uniform, and is wrong with
probability `q`. -/
def noisyEquation (q : ℝ) (s : R n) : Law (Equation n) :=
  (bernoulliBit q).bind fun e => (unif (R n)).map fun a => (a, 0, (a * s).coeff 0 + e)

/-- Solve the equations that were kept. A discarded one counts as `0 = 0`. -/
def solveKept (E : Fin M → Option (Equation n)) : R n := solve fun r => (E r).getD (0, 0, 0)

theorem ex_sometimes_noisyEquation (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (s : R n)
    (g : Option (Equation n) → ℝ) : (sometimes κ (noisyEquation q s)).ex g =
      κ * (q * ((unif (R n)).ex fun a => g (some (a, 0, (a * s).coeff 0 + 1))) +
        (1 - q) * (unif (R n)).ex fun a => g (some (a, 0, (a * s).coeff 0 + 0))) + (1 - κ) * g none := by
  simp [sometimes, noisyEquation, ex_coin κ0 κ1, ex_bernoulliBit q0 q1]

/-- Two distinct secrets agree on half of the equations. -/
theorem pr_agree {x s : R n} (ne : x ≠ s) (b : F2) :
    ((unif (R n)).pr fun a => (a * x).coeff 0 = (a * s).coeff 0 + b) = 1 / 2 := by
  simpa [mul_sub, sub_eq_iff_eq_add'] using R.pr_coeff_mul (sub_ne_zero.2 ne) b

/-- Let `M` trials keep about `2 n` equations. If none of them is wrong, and no other element satisfies them all, then Gaussian
elimination finds the secret. -/
theorem le_pr_solveKept (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1 / 2) (enough : 2 * n ≤ M * κ) (few : M * κ ≤ 3 * n)
    (s : R n) :
    exp (-(6 * n * q)) - 2 ^ n * exp (-n) ≤ ((sometimes κ (noisyEquation q s)).iid (Fin M)).pr (solveKept · = s) := by
  classical
  set ψ := sometimes κ (noisyEquation q s)
  let Fits (x : R n) (E : Option (Equation n)) : Prop := Equation.Holds (E.getD (0, 0, 0)) x
  have one (x : R n) : ψ.pr (Fits x) = κ * (q * ((unif (R n)).pr fun a => (a * x).coeff 0 = (a * s).coeff 0 + 1) +
      (1 - q) * (unif (R n)).pr fun a => (a * x).coeff 0 = (a * s).coeff 0 + 0) + (1 - κ) := by
    rw [Law.pr, ex_sometimes_noisyEquation κ0 κ1 q0 (by linarith), ite_eq_left (by simp [Fits, Equation.Holds]), mul_one]
    rfl
  have right : exp (-(6 * n * q)) ≤ (ψ.iid (Fin M)).pr fun E => ∀ r, Fits s (E r) := by
    rw [Law.pr_iid_forall, Fintype.card_fin, show ψ.pr (Fits s) = 1 - κ * q by simp [one]; ring]
    exact le_trans (exp_le_exp.2 (by nlinarith)) (exp_neg_two_mul_le_one_sub_pow (by positivity) (by nlinarith) M)
  have others : ((ψ.iid (Fin M)).pr fun E => ∃ x, x ≠ s ∧ ∀ r, Fits x (E r)) ≤ 2 ^ n * exp (-n) := by
    refine (Law.pr_exists_le_card_mul_const _ (p := exp (-n)) fun x => ?_).trans_eq (by rw [R.card_eq]; push_cast; rfl)
    obtain eq | ne := eq_or_ne x s
    · simp [eq, (exp_pos _).le]
    refine (Law.pr_mono _ fun _ => And.right).trans ?_
    rw [Law.pr_iid_forall, Fintype.card_fin, show ψ.pr (Fits x) = 1 - κ / 2 by simp only [one, pr_agree ne]; ring]
    exact (one_sub_pow_le_exp_neg_mul (by linarith) M).trans (exp_le_exp.2 (by linarith))
  have found := (ψ.iid (Fin M)).pr_le_add (E := fun E => ∀ r, Fits s (E r)) (F := (solveKept · = s))
    (G := fun E => ∃ x, x ≠ s ∧ ∀ r, Fits x (E r)) fun E h => (eq_or_ne _ s).imp_right fun ne => ⟨_, ne, holds_solve h⟩
  linarith

/-- Independent repetitions. -/
theorem le_pr_mem_ofFn {α : Type} {J : ℕ} (ψ : Law α) (s : α) {p : ℝ} (h : p ≤ ψ.pr (· = s)) :
    1 - exp (-(J * p)) ≤ ((ψ.iid (Fin J)).map List.ofFn).pr (s ∈ ·) := by
  rw [Law.pr_map, Law.pr_congr _ (F := fun x => ¬ ∀ r, ¬ x r = s) (by simp [List.mem_ofFn]), Law.pr_not,
    Law.pr_iid_forall ψ (¬ · = s), Law.pr_not, Fintype.card_fin]
  exact sub_le_sub_left ((one_sub_pow_le_exp_neg_mul (ψ.pr_le_one _) J).trans (by gcongr)) 1

end RingLPN.Many
