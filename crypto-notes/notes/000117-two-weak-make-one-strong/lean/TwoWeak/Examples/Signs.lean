import TwoWeak.Examples.Attacks
import Shared.Probability.Concentration.WithoutReplacement
import Shared.Probability.Fourier.Cube
import Shared.Quantum.Circuits.Parallel

/-! # Characters and the Hadamard basis

In the Hadamard basis of the answer register, a standard query only multiplies by a sign. -/

noncomputable section
namespace TwoWeak.Examples
open Equiv Finset Matrix Shared.Quantum
open scoped Kronecker
variable {n : ℕ}

/-! ## Characters -/

/-- The character `χ_c(x) = (-1)^(c·x)`. -/
def χ (c x : Block n) : ℝ := bitSign (c ⬝ᵥ x)

theorem χ_comm (c x : Block n) : χ c x = χ x c := congrArg bitSign (dotProduct_comm c x)

@[simp] theorem χ_zero_left (x : Block n) : χ 0 x = 1 := by rw [χ, zero_dotProduct]; exact bitSign_false

theorem χ_add_left (c d x : Block n) : χ (c + d) x = χ c x * χ d x := by rw [χ, add_dotProduct]; exact bitSign_xor _ _

theorem χ_add_right (c x y : Block n) : χ c (x + y) = χ c x * χ c y := by simp only [χ_comm c, χ_add_left]

theorem χ_sum_left {ι : Type} (s : Finset ι) (c : ι → Block n) (x : Block n) : χ (∑ i ∈ s, c i) x = ∏ i ∈ s, χ (c i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s new ih => rw [sum_insert new, prod_insert new, χ_add_left, ih]

theorem χ_mul_self (c x : Block n) : χ c x * χ c x = 1 := bitSign_mul_self _

theorem abs_χ (c x : Block n) : |χ c x| = 1 := abs_bitSign _

/-- A nonzero linear form is balanced. -/
theorem law_parity {c : Block n} (nonzero : c ≠ 0) : (law fun x : Block n => c ⬝ᵥ x) = unif Bool := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
  have one : c i = 1 := Bool.eq_true_of_not_eq_false hi
  exact law_of_surjective (AddMonoidHom.mk' (c ⬝ᵥ ·) (dotProduct_add c)) fun b => ⟨Pi.single i b, by simp [one]⟩

theorem ex_χ (c : Block n) : (unif (Block n)).ex (χ c) = if c = 0 then 1 else 0 := by
  split_ifs with zero
  · simp [zero, funext (χ_zero_left (n := n))]
  · exact (ex_unif_comp (law_parity zero) bitSign).trans ex_unif_bitSign

theorem sum_χ {c : Block n} (nonzero : c ≠ 0) : ∑ x, χ c x = 0 := by
  rw [sum_eq_card_mul_ex_unif (χ c), ex_χ, ite_eq_right nonzero, mul_zero]

theorem ex_χ_mul_χ (c d : Block n) : ((unif (Block n)).ex fun x => χ c x * χ d x) = if c = d then 1 else 0 := by
  simp only [← χ_add_left]
  exact (ex_χ (c + d)).trans (if_congr (sub_eq_zero (a := c)) rfl rfl)

/-! ## The Hadamard transform -/

abbrev hadamard (n : ℕ) : Op (Block n) := hadamardTransform (Fin n)

/-- Its columns are the characters. -/
theorem hadamard_apply (x c : Block n) : hadamard n x c = (χ c x / √(2 ^ n) : ℝ) := by
  have signs (s : Finset (Fin n)) : (bitSign (∑ i ∈ s, x i * c i) : ℂ) = ∏ i ∈ s, if x i && c i then -1 else 1 := by
    induction s using Finset.induction_on with
    | empty => exact congrArg Complex.ofReal bitSign_false
    | insert i s new ih =>
      rw [sum_insert new, prod_insert new, ← ih, Bool.add_eq_xor, bitSign_xor, Bool.mul_eq_and]
      cases x i && c i <;> simp
  rw [hadamard, hadamardTransform_apply, ← signs, χ_comm, Fintype.card_fin, div_eq_inv_mul, Complex.ofReal_mul]
  rfl

/-- The entries, in the Hadamard basis, of the operator that takes |x⟩ to `f x` times |π x⟩. -/
theorem sum_hadamard_mul_hadamard (π : Block n → Block n) (f : Block n → ℝ) (c d : Block n) :
    ∑ x, hadamard n c (π x) * f x * hadamard n x d = ((unif (Block n)).ex fun x => χ c (π x) * f x * χ d x : ℝ) := by
  simp only [hadamard_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ex_unif, card_block, sum_div, χ_comm _ c]
  congr 2 with x
  rw [div_mul_eq_mul_div, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]

/-- Phase kickback: if the answer register holds the character `c`, a query at `x` multiplies by `χ_c(F x)`. -/
theorem standardOracle_mul_hadamard {X : Type} [Fintype X] [DecidableEq X] (F : X → Block n) :
    standardOracle F * (1 : Op X) ⊗ₖ hadamard n = (1 : Op X) ⊗ₖ hadamard n * diagonal fun q => (χ q.2 (F q.1) : ℂ) := by
  ext ⟨x, y⟩ ⟨x', c⟩
  refine (standardOracle_mulVec F (fun p => ((1 : Op X) ⊗ₖ hadamard n) p (x', c)) (x, y)).trans ?_
  obtain rfl | ne := eq_or_ne x x'
  · simp [hadamard_apply, show y - F x = y + F x from rfl, χ_add_right, div_mul_eq_mul_div]
  · simp [ne]

/-! ## Sums of signs over a random set -/

/-- Hoeffding's inequality for sampling without replacement. -/
theorem pr_le_abs_sum_χ {c : Block n} (nonzero : c ≠ 0) (T : Finset (Block n)) {m θ : ℝ} (size : T.card ≤ m) (nonneg : 0 ≤ θ) :
    ((unif (Perm (Block n))).pr fun π => θ ≤ |∑ x ∈ T, χ c (π x)|) ≤ 2 * Real.exp (-(θ ^ 2 / (2 * m))) := by
  have tails := ((subGaussian_perm_sum T fun x => abs_le.1 (abs_χ c x).le).mono (w := m) (by linarith)).abs nonneg
  simpa only [ex_perm_sum, ex_χ, ite_eq_right nonzero, mul_zero, sub_zero] using tails

/-- The tail is small enough for a union bound over `L⁵` events. -/
theorem exp_neg_le {L x : ℝ} (pos : 0 < L) (large : 8 * L ≤ x) : Real.exp (-x) ≤ 1 / L ^ 8 := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc L ^ 8 ≤ Real.exp L ^ 8 := pow_le_pow_left₀ pos.le (by linarith [Real.add_one_le_exp L]) 8
    _ ≤ Real.exp x := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by simpa using large)

end TwoWeak.Examples
