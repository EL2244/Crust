import Majority.Approximation
import Majority.Background.FormulaSize
import Shared.Algebra.MvPolynomial.Basic
import Shared.Probability.Fourier.Cube

/-!
# Formulas with parity leaves have approximations of small spectral norm

Corollary 8.1(a). A parity leaf has spectral norm at most 1, and so has a product of such leaves. So the spectral norm
of a polynomial in the leaves is at most its weight.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- The sum of the absolute values of the Fourier coefficients. -/
noncomputable def spectralNorm (φ : (ι → Bool) → ℝ) : ℝ := ∑ S, |Cube.coeff φ S|

omit [DecidableEq ι] in
theorem spectralNorm_nonneg (φ : (ι → Bool) → ℝ) : 0 ≤ spectralNorm φ := sum_nonneg fun _ _ => abs_nonneg _

namespace ParityLeaves

omit [DecidableEq ι] in
theorem spectralNorm_sum_le {s : Finset κ} (c : κ → ℝ) {φ : κ → (ι → Bool) → ℝ} {M : ℝ} (h : ∀ k, spectralNorm (φ k) ≤ M) :
    spectralNorm (fun x => ∑ k ∈ s, c k * φ k x) ≤ (∑ k ∈ s, |c k|) * M := by
  simp only [spectralNorm, Cube.coeff_sum, Cube.coeff_const_mul]
  refine (sum_le_sum fun S _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, sum_mul]
  simp only [abs_mul, ← mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem spectralNorm_chi (S : Finset ι) : spectralNorm (fun x => Cube.chi S x) = 1 := by
  simp [spectralNorm, Cube.coeff_chi, apply_ite abs]

theorem spectralNorm_mul_le (φ ψ : (ι → Bool) → ℝ) : spectralNorm (fun x => φ x * ψ x) ≤ spectralNorm φ * spectralNorm ψ := by
  have expand (φ ψ : (ι → Bool) → ℝ) {M : ℝ} (h : ∀ S, spectralNorm (fun x => ψ x * Cube.chi S x) ≤ M) :
      spectralNorm (fun x => φ x * ψ x) ≤ spectralNorm φ * M := by
    refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (spectralNorm_sum_le (Cube.coeff φ) h)
    simp only [mul_comm (ψ x), ← mul_assoc, ← sum_mul, Cube.sum_coeff_mul_chi]
  refine expand φ ψ fun S => (expand ψ (Cube.chi S) (M := 1) fun T => ?_).trans_eq (mul_one _)
  simp only [Cube.chi_mul_chi]
  exact (spectralNorm_chi _).le

theorem spectralNorm_prod_le_one (s : Finset κ) {φ : κ → (ι → Bool) → ℝ} (h : ∀ k, spectralNorm (φ k) ≤ 1) :
    spectralNorm (fun x => ∏ k ∈ s, φ k x) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (spectralNorm_chi ∅).le
  | insert k s hk ih =>
    simp only [prod_insert hk]
    exact (spectralNorm_mul_le _ _).trans (mul_le_one₀ (h k) (spectralNorm_nonneg _) ih)

omit [Fintype ι] in
theorem chi_eq_parity (S : Finset ι) (x : ι → Bool) : Cube.chi S x = bitSign (parity S x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Cube.chi_insert hi, parity_insert hi, bitSign_xor, ih]

/-- A parity leaf is (1 ± χ) / 2. -/
theorem spectralNorm_leaf_le_one (S : Finset ι) (b : Bool) : spectralNorm (fun x => if parity S x == b then 1 else 0) ≤ 1 := by
  have h := spectralNorm_sum_le (s := univ) (fun t : Bool => if t then bitSign b / 2 else 1 / 2)
    fun t => (spectralNorm_chi (if t then S else ∅)).le
  refine le_trans (le_of_eq (congrArg _ (funext fun x => ?_))) (h.trans (by norm_num [abs_div]))
  cases hx : parity S x <;> cases b <;> norm_num [chi_eq_parity, hx]

end ParityLeaves

open ParityLeaves in
/-- **Corollary 8.1(a).** -/
theorem exists_small_spectralNorm (f : BoolFn ι) :
    ∃ φ : (ι → Bool) → ℝ, Approximation.Approximates φ f ∧ spectralNorm φ ≤ 2 ^ (55 * √(Lxor f)) := by
  obtain ⟨F, rfl, smallest⟩ := exists_smallest_parityFormula f
  obtain ⟨G, monotone, size, value⟩ := exists_monotone_in_literals F
  obtain ⟨a, -, light, close⟩ := low_weight_approximation _ G monotone
  rw [size, smallest] at light
  refine ⟨fun x => MvPolynomial.eval (cubePoint fun l => parity l.1 x == l.2) a, fun x => ?_, le_trans ?_ light⟩
  · rw [evalParities, ← value]; exact close _
  · simp only [MvPolynomial.eval_eq]
    refine (spectralNorm_sum_le _ fun s => spectralNorm_prod_le_one _ fun l => ?_).trans_eq (mul_one _)
    simpa only [prod_const, card_range, cubePoint] using
      spectralNorm_prod_le_one (range (s l)) fun _ => spectralNorm_leaf_le_one l.1 l.2

end Majority
