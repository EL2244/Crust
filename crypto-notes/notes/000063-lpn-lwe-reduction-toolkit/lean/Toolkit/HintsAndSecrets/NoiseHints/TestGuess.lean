import Toolkit.HintsAndSecrets.NoiseHints.Kernel
import Shared.Probability.RandomLinear
/-!
# Testing a guess of the hint

A guess `y` of `Z e` amounts to the equations `Z A s = Z b - y`. The reduction adds random multiples of them to the samples:

    A' = A + V Z A,        b' = b + V (Z b - y).

The columns of `V` are uniform in the kernel of `Z`, so `I + V Z` is invertible and `A'` is uniform. If `b = A s + e`, then
`b' = A' s + e + V (Z e - y)`. The last term vanishes for a right guess, and makes the labels uniform for a wrong one.
-/
namespace Toolkit.NoiseHints
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {F k m n : Type} [Field F] [Fintype F] [Fintype k] [Fintype m] [Fintype n]

/-- The map `(A, b) ↦ (A', b')` for the guess `y`. Here `Y` is a generalized inverse of `Z`. -/
def testGuess (Z : Matrix k m F) (Y : Matrix m k F) (y : k → F) (x : Samples F m n) : Law (Samples F m n) := do
  let U ← unif (Matrix m k F)
  let V ← pure (U - Y * (Z * U))
  pure (x.1 + V * (Z * x.1), x.2 + V *ᵥ (Z *ᵥ x.2 - y))

theorem testGuess_program {B : Operations} [Arith B F] (Z : Matrix k m F) (Y : Matrix m k F) (y : k → F) :
    Program B (testGuess (n := n) Z Y y) (4 * (card m + 1) * (card k + 1) * (card n + card k + 3)) := by
  unfold testGuess; prog; cost

/-- The probability that `D` accepts a real instance with the error `e`, minus the probability that it accepts a random one.
For the solver with the hint `y`, this is the paper's `f(y, e)`. -/
def gapAt (D : Samples F m n → Law Bool) (e : m → F) : ℝ :=
  ((unif (Matrix m n F)).ex fun A => (unif (n → F)).ex fun s => acc D (A, A *ᵥ s + e))
    - (unif (Matrix m n F)).ex fun A => (unif (m → F)).ex fun b => acc D (A, b)

theorem abs_gapAt_le (D : Samples F m n → Law Bool) (e : m → F) : |gapAt D e| ≤ 1 := by
  apply abs_ex_sub_le_one <;> exact fun _ => ⟨ex_nonneg _ _ fun _ => acc_nonneg _ _, ex_le_const _ fun _ => acc_le_one _ _⟩

/-- The advantage is the absolute value of the mean gap. -/
theorem adv_eq_gapAt (χ : Law (m → F)) (D : Samples F m n → Law Bool) : (plain F m n χ).adv D = |χ.ex (gapAt D)| := by
  unfold gapAt
  simp only [Decision.adv_eq, plain, noisy_def, ex_bind', ex_pure', ex_sub, ex_const, ex_comm _ χ]

/-! ## What the map does to instances -/

/-- A map `x ↦ x + N x` that does not change `N x` is a bijection. -/
theorem ex_shear {G : Type} [AddCommGroup G] [Finite G] (N : G → G) (same : ∀ x, N (x + N x) = N x) (f : G → ℝ) :
    ((unif G).ex fun x => f (x + N x)) = (unif G).ex f := by
  refine ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 fun x y (equal : x + N x = y + N y) => ?_)) f
  rw [show N x = N y by rw [← same x, equal, same]] at equal
  exact add_right_cancel equal

variable {Z : Matrix k m F} {Y : Matrix m k F} (hY : Z * Y * Z = Z)
include hY

/-- The new matrix is uniform, for every `V`. -/
theorem testGuess_matrix (U : Matrix m k F) (f : Matrix m n F → ℝ) :
    ((unif (Matrix m n F)).ex fun A => f (A + (U - Y * (Z * U)) * (Z * A))) = (unif _).ex f :=
  ex_shear (fun A : Matrix m n F => (U - Y * (Z * U)) * (Z * A))
    (fun A => by rw [Matrix.mul_add, ← Matrix.mul_assoc Z, in_kernel hY, Matrix.zero_mul, add_zero]) f

/-- A random instance stays random. -/
theorem testGuess_random (y : k → F) (f : Samples F m n → ℝ) :
    ((unif (Matrix m n F)).ex fun A => (unif (m → F)).ex fun b => (testGuess Z Y y (A, b)).ex f)
      = (unif (Matrix m n F)).ex fun A => (unif (m → F)).ex fun b => f (A, b) := by
  simp only [testGuess, ex_bind', ex_pure', ex_comm _ (unif (Matrix m k F))]
  refine (ex_congr _ fun U => ?_).trans (ex_const _ _)
  refine (ex_congr _ fun A => ?_).trans (testGuess_matrix hY U _)
  exact ex_shear (fun b : m → F => (U - Y * (Z * U)) *ᵥ (Z *ᵥ b - y))
    (fun b => by rw [mulVec_add, mulVec_mulVec _ Z, in_kernel hY, zero_mulVec, add_zero]) fun b => f (_, b)

/-- A real instance gets the further term `V (Z e - y)` in its labels. -/
theorem testGuess_real (y : k → F) (e : m → F) (f : Samples F m n → ℝ) :
    ((unif (Matrix m n F)).ex fun A => (unif (n → F)).ex fun s => (testGuess Z Y y (A, A *ᵥ s + e)).ex f)
      = (unif (Matrix m n F)).ex fun A => (unif (n → F)).ex fun s => (unif (Matrix m k F)).ex fun U =>
        f (A, A *ᵥ s + (U - Y * (Z * U)) *ᵥ (Z *ᵥ e - y) + e) := by
  simp only [testGuess, ex_bind', ex_pure', ex_comm _ (unif (Matrix m k F))]
  refine ex_congr _ fun U => (ex_congr _ fun A => ?_).trans (testGuess_matrix hY U _)
  refine ex_congr _ fun s => congrArg (fun b => f (_, b)) ?_
  generalize U - Y * (Z * U) = V
  simp only [add_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec]
  abel

/-! ## Right and wrong guesses -/

/-- True equations do no harm: the solver keeps its gap. -/
theorem right_guess (D : Samples F m n → Law Bool) (e : m → F) :
    gapAt (fun x => testGuess Z Y (Z *ᵥ e) x >>= D) e = gapAt D e := by
  simp only [gapAt, acc_bind, testGuess_random hY]
  simp only [testGuess_real hY, sub_self, mulVec_zero, add_zero, ex_const]

/-- False equations leave the solver nothing to distinguish, unless `Z A'` has smaller rank than `Z`. -/
theorem wrong_guess (wide : card k ≤ card n) (D : Samples F m n → Law Bool) {y : k → F} {e : m → F} (wrong : Z *ᵥ e ≠ y) :
    |gapAt (fun x => testGuess Z Y y x >>= D) e| ≤ (card F : ℝ)⁻¹ ^ (card n - card k) := by
  simp only [gapAt, acc_bind, testGuess_random hY]
  rw [testGuess_real hY, ← ex_sub]
  refine (abs_ex_le _ _).trans (le_trans (ex_mono _ fun A => ?_) (pr_not_spans hY wide))
  by_cases spans : Spans Z A
  · simp only [sub_mulVec, ← mulVec_mulVec]
    have spread := law_mulVec (m := m) (sub_ne_zero.2 wrong)
    rw [ex_congr _ fun s => ex_unif_comp spread fun u => acc D (A, A *ᵥ s + (u - Y *ᵥ (Z *ᵥ u)) + e),
      spans.uniform_sum Y fun b => acc D (A, b + e), ex_unif_add_right e fun b => acc D (A, b)]
    simp [spans]
  · rw [ite_eq_left spans]
    exact abs_ex_sub_le_one (fun _ => ⟨ex_nonneg _ _ fun _ => acc_nonneg _ _, ex_le_const _ fun _ => acc_le_one _ _⟩)
      fun _ => ⟨acc_nonneg _ _, acc_le_one _ _⟩

end
end Toolkit.NoiseHints
