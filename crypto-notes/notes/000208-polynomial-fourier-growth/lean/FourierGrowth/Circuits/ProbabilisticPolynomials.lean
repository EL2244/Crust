import FourierGrowth.Circuits.Phases
import FourierGrowth.Circuits.SignSeries
import Shared.Complexity.Boolean.Smolensky
/-!
# Proposition 6.3

Let G be the mean of (-1)^P, where the probabilistic polynomial P computes f with error 1/(4n). Then (-1)^f is the sign
of G, and we expand it in the series for the sign. At level k, the terms j ≤ k form a light combination of phases of
the original degree, and the remainder is too small to matter.
-/
namespace FourierGrowth
open Finset Cube Complexity

variable {ι : Type} {p d : ℕ} [Fact p.Prime]

/-- If G has weight 2/√3, then 1 - G² has weight 7/3, and the terms j ≤ k have weight 2.1 (7/3)^k together. -/
theorem PhaseSum.signSeries {G : (ι → Bool) → ℝ} (hG : PhaseSum p d (fun x => G x) (2 / √3)) (k : ℕ) :
    PhaseSum p d (fun x => signSeries k (G x)) (21 / 10 * (7 / 3) ^ k) := by
  have square : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have light : PhaseSum p d (fun x => G x) (6 / 5) := hG.mono (by generalize 2 / √3 = w at square; nlinarith)
  have defect : PhaseSum p d (fun x => 1 - (G x : ℂ) ^ 2) (7 / 3) :=
    ((const 1).add ((const (-1)).mul (hG.pow 2))).congr (fun x => by ring) (by norm_num [square])
  have term (j : ℕ) : PhaseSum p d (fun x => (G x * (1 - G x ^ 2) ^ j : ℝ)) (6 / 5 * (7 / 3) ^ j) :=
    (light.mul (defect.pow j)).congr (by simp) le_rfl
  refine (sum (range (k + 1)) signCoeff_nonneg fun j _ => term j).mono ?_
  refine (sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (signCoeff_le_one j)).trans ?_
  have geometric := geom_sum_mul (7 / 3 : ℝ) (k + 1)
  rw [← mul_sum]
  rw [pow_succ] at geometric
  linarith

/-- If a random bit equals `b` except with probability δ/4, then the series nearly recovers (-1)^b from its mean. -/
theorem abs_bitSign_sub_signSeries_le {J : Type} (μ : Law J) (P : J → Bool) (b : Bool) (k : ℕ) {δ : ℝ} (small : δ ≤ 1)
    (error : (μ.pr fun j => P j ≠ b) ≤ δ / 4) :
    |bitSign b - signSeries k (μ.ex fun j => bitSign (P j))| ≤ (2 * k + 1) * δ ^ k := by
  have close := abs_one_sub_signSeries_le k (g := 1 - 2 * μ.pr fun j => P j ≠ b) small (by linarith)
    (by linarith [μ.pr_nonneg fun j => P j ≠ b])
  have agreement : (1 - 2 * μ.pr fun j => P j ≠ b) = (μ.ex fun j => bitSign (P j)) * bitSign b := by
    rw [← Law.ex_mul_const, μ.ex_bitSign_mul P fun _ => b, μ.pr_not]
    ring
  rw [agreement] at close
  cases b
  · simpa using close
  · rwa [bitSign_true, mul_neg_one, signSeries_neg, ← abs_neg, neg_sub', neg_neg] at close

variable [Fintype ι]

/-- There are at most n^k sets at level k, so a function that is small everywhere has a small sum there. -/
theorem levelL1_le_of_abs_le {F : (ι → Bool) → ℝ} {n : ℕ} {η : ℝ} (hn : Fintype.card ι ≤ n) (small : ∀ x, |F x| ≤ η)
    (k : ℕ) : levelL1 F k ≤ n ^ k * η := by
  refine (sum_le_sum fun S _ => (abs_coeff_le F S).trans (Law.ex_le_const _ small)).trans ?_
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (small fun _ => true))
  exact_mod_cast (Nat.choose_le_pow _ k).trans (Nat.pow_le_pow_left hn k)

/-- **Proposition 6.3.** The Fourier growth of a function of at most `n` bits that has a probabilistic polynomial of
degree `d` with error 1/(4n). -/
theorem levelL1_le_of_probPolynomial {f : (ι → Bool) → Bool} {n k : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (bits : Fintype.card ι ≤ n) (hf : HasBooleanProbPolynomial p f d (1 / (4 * n))) (hk : 1 ≤ k) :
    levelL1 (plusMinus f) k ≤ 3 * (26 * ((p : ℝ) * d) ^ 2) ^ k := by
  obtain ⟨μ, degree, error⟩ := hf
  let head (x : ι → Bool) := signSeries k (μ.ex fun P => plusMinus P x)
  have hρ := rho_pos (two_le_pred_mul (p := p) hd)
  have hD : (2 : ℝ) ≤ ((p - 1) * d : ℕ) ∧ ((p - 1) * d : ℕ) ≤ (p : ℝ) * d := by
    exact_mod_cast And.intro (two_le_pred_mul (p := p) hd) (Nat.mul_le_mul_right d (p.sub_le 1))
  have head_le : levelL1 head k ≤ 21 / 10 * (26 * ((p : ℝ) * d) ^ 2) ^ k := by
    have norm := ((PhaseSum.mean μ fun P hP => HasDegree.phaseSum (degree P hP)).signSeries k).complexNorm_le hd
    rw [complexNorm_ofReal] at norm
    calc levelL1 head k ≤ 21 / 10 * (7 / 3) ^ k * (rho ((p - 1) * d))⁻¹ ^ k :=
          (levelL1_le_noisyNorm head hρ k).trans (mul_le_mul_of_nonneg_right norm (by positivity))
      _ ≤ 21 / 10 * (26 * ((p : ℝ) * d) ^ 2) ^ k := by
          rw [mul_assoc, ← mul_pow, inv_rho]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith only [hD.1, hD.2]) k)
            (by norm_num)
  have remainder_le : levelL1 (fun x => plusMinus f x - head x) k ≤ 2 * k + 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have small (x) : |plusMinus f x - head x| ≤ (2 * k + 1) * (n : ℝ)⁻¹ ^ k :=
      abs_bitSign_sub_signSeries_le μ (· x) (f x) k (inv_le_one_of_one_le₀ hn') ((error x).trans_eq (by ring))
    refine (levelL1_le_of_abs_le bits small k).trans_eq ?_
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one]
  have bernoulli : 1 + k * 25 ≤ (26 * ((p : ℝ) * d) ^ 2) ^ k :=
    (one_add_mul_le_pow (by norm_num) k).trans (pow_le_pow_left₀ (by norm_num) (by nlinarith only [hD.1, hD.2]) k)
  have split := levelL1_add_le head (fun x => plusMinus f x - head x) k
  simp only [add_sub_cancel] at split
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end FourierGrowth
