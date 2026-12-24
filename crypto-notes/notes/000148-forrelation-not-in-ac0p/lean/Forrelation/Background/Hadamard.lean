import Forrelation.Definitions
import Shared.Probability.Fourier.Cube

/-!
# The Walsh–Hadamard matrix and the function `forr`

The matrix is symmetric and orthogonal, and its entries are `±1/√N`. So `forr` lies between -1 and 1. It is a polynomial of
degree two with `N²` small coefficients, and it is close to 0 on a uniform input.
-/

noncomputable section
namespace Forrelation
open Finset Matrix

variable {k : ℕ}

theorem walshHadamard_comm (i j : Position k) : walshHadamard k i j = walshHadamard k j i := by
  simp only [walshHadamard, of_apply, Bool.and_comm]

theorem abs_walshHadamard (i j : Position k) : |walshHadamard k i j| = 1 / √(2 ^ k) := by
  simp only [walshHadamard, of_apply, abs_div, abs_prod, abs_bitSign, prod_const_one, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem walshHadamard_sq (i j : Position k) : walshHadamard k i j ^ 2 = 1 / 2 ^ k := by
  rw [← sq_abs, abs_walshHadamard, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem sum_walshHadamard_sq (k : ℕ) : ∑ i, ∑ j, walshHadamard k i j ^ 2 = 2 ^ k := by
  simp [walshHadamard_sq]

/-- The rows of the Walsh–Hadamard matrix are orthonormal. -/
theorem walshHadamard_dotProduct (i j : Position k) : walshHadamard k i ⬝ᵥ walshHadamard k j = if i = j then 1 else 0 := by
  have oneBit (a b : Bool) : ∑ c, bitSign (a && c) * bitSign (b && c) = if a = b then 2 else 0 := by
    cases a <;> cases b <;> norm_num
  simp only [dotProduct, walshHadamard, of_apply, div_mul_div_comm, ← sum_div, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun a c => bitSign (i a && c) * bitSign (j a && c), Real.mul_self_sqrt (by positivity)]
  simp only [oneBit]
  split_ifs with e
  · simp [e]
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ a) (ite_eq_right ha), zero_div]

theorem walshHadamard_transpose (k : ℕ) : (walshHadamard k)ᵀ = walshHadamard k :=
  Matrix.ext fun i j => walshHadamard_comm j i

theorem walshHadamard_mul_transpose (k : ℕ) : walshHadamard k * (walshHadamard k)ᵀ = 1 :=
  Matrix.ext fun i j => (walshHadamard_dotProduct i j).trans Matrix.one_apply.symm

/-- The forrelation is the inner product of two unit vectors. -/
theorem abs_forr_le_one (z : Input k) : |forr z| ≤ 1 := by
  let list (a : Bool) (i : Position k) := bitSign (z (a, i))
  have length (a) : list a ⬝ᵥ list a = 2 ^ k := by simp [dotProduct, list]
  have rotated (y) : (walshHadamard k *ᵥ y) ⬝ᵥ (walshHadamard k *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul]
    simpa only [walshHadamard_transpose, vecMul_one] using congrArg (fun M => y ᵥ* M ⬝ᵥ y) (walshHadamard_mul_transpose k)
  have cauchySchwarz (x y : Position k → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y
  have := cauchySchwarz (list false) (walshHadamard k *ᵥ list true)
  rw [rotated, length, length, ← sq] at this
  rw [forr, abs_div]
  exact div_le_one_of_le₀ (sq_le_sq.1 this) (abs_nonneg _)

/-- The two variables that the entry `(i, j)` of the matrix connects. -/
def crossPair (i j : Position k) : Finset (Variable k) := {(false, i), (true, j)}

/-- The Fourier expansion of `forr`. -/
theorem forr_eq_sum (z : Input k) : forr z = (∑ i, ∑ j, walshHadamard k i j * Cube.chi (crossPair i j) z) / 2 ^ k := by
  simp [forr, dotProduct, mulVec, mul_sum, crossPair, Cube.chi, mul_left_comm]

/-- On a uniform input, `forr²` has mean `1/N`. -/
theorem ex_forr_sq (k : ℕ) : ((unif (Input k)).ex fun z => forr z ^ 2) = 1 / 2 ^ k := by
  have distinct (i j i' j' : Position k) : crossPair i j = crossPair i' j' ↔ j = j' ∧ i = i' :=
    ⟨fun e => ⟨by simpa [crossPair] using congrArg ((true, j) ∈ ·) e,
      by simpa [crossPair] using congrArg ((false, i) ∈ ·) e⟩, fun e => by rw [e.1, e.2]⟩
  have coefficient (i j) :
      ((unif (Input k)).ex fun z => Cube.chi (crossPair i j) z * forr z) = walshHadamard k i j / 2 ^ k := by
    simp only [forr_eq_sum, ← mul_div_assoc, mul_sum, mul_left_comm (Cube.chi _ _), Law.ex_div_const, Law.ex_sum,
      Law.ex_const_mul, Cube.ex_chi_mul_chi, distinct]
    simp [ite_and]
  calc ((unif (Input k)).ex fun z => forr z ^ 2)
      = (unif (Input k)).ex fun z => (∑ i, ∑ j, walshHadamard k i j * Cube.chi (crossPair i j) z) / 2 ^ k * forr z := by
        simp only [← forr_eq_sum, sq]
    _ = (∑ i, ∑ j, walshHadamard k i j ^ 2) / 2 ^ k / 2 ^ k := by
        simp only [div_mul_eq_mul_div, sum_mul, mul_assoc, Law.ex_div_const, Law.ex_sum, Law.ex_const_mul, coefficient,
          ← mul_div_assoc, ← sum_div, sq]
    _ = 1 / 2 ^ k := by rw [sum_walshHadamard_sq, div_self (by positivity)]

/-- **Lemma 6.3, last part.** A uniform input almost always has the answer "no". -/
theorem pr_unif_not_no (k : ℕ) : (unif (Input k)).pr (· ∉ (forrelation k).no) ≤ 10 ^ 4 / 2 ^ k :=
  calc _ ≤ (unif (Input k)).pr fun z => (1 / 100) ^ 2 ≤ forr z ^ 2 :=
        Law.pr_mono _ fun z (h : ¬|forr z| ≤ 1 / 100) => by rw [← sq_abs (forr z)]; gcongr; exact le_of_not_ge h
    _ ≤ _ := Law.pr_ge_le _ (fun z => sq_nonneg (forr z)) (by norm_num)
    _ = _ := by rw [ex_forr_sq]; ring

end Forrelation
