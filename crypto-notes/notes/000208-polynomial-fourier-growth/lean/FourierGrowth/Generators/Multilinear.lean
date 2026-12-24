import FourierGrowth.Definitions
import Shared.Probability.Basic
import Shared.Probability.Fourier.Degree
/-!
# Inside the cube

Read bits as signs, so that a function on the cube lives on the corners of [-1, 1]^ι. Its Fourier expansion is a
multilinear polynomial, which extends it to the inside. The Fourier coefficients are the Taylor coefficients at the
centre. Those at any other point are averages of Fourier coefficients of restrictions, so a bound on the Fourier growth
of all restrictions bounds them too (`sum_abs_taylorCoeff_le`). This is how the generator uses Fourier growth.
-/
noncomputable section
namespace FourierGrowth
open Finset
open Complexity (Restriction)

variable {ι : Type} [Fintype ι] (F : (ι → Bool) → ℝ)

/-! ## The multilinear extension -/

/-- The multilinear extension of `F`, evaluated at the real point `y`. -/
def multilinear (y : ι → ℝ) : ℝ := ∑ S : Finset ι, Cube.coeff F S * ∏ i ∈ S, y i

/-- At a corner, the extension is the function. -/
theorem multilinear_corner (x : ι → Bool) : multilinear F (fun i => bitSign (x i)) = F x :=
  Cube.sum_coeff_mul_chi F x

/-- The mean of `F` on independent bits is its extension at the means of their signs. -/
theorem ex_pi_eq_multilinear (μ : ι → Law Bool) : (Law.pi μ).ex F = multilinear F fun i => (μ i).ex bitSign := by
  rw [Cube.ex_eq_sum_coeff]
  exact sum_congr rfl fun S _ => congrArg _ (Law.ex_pi_prod_finset μ S fun _ b => bitSign b)

/-- At the centre, the extension is the mean. -/
theorem multilinear_zero : multilinear F 0 = (unif (ι → Bool)).ex F := by
  rw [unif_pi, ex_pi_eq_multilinear]
  exact congrArg _ (funext fun _ => ex_unif_bitSign.symm)

/-- A random bit whose sign has the mean `t`. -/
def biasedBit (t : ℝ) : Law Bool := coin ((1 - t) / 2)

theorem ex_biasedBit {t : ℝ} (ht : |t| ≤ 1) (φ : Bool → ℝ) :
    (biasedBit t).ex φ = (1 + t) / 2 * φ false + (1 - t) / 2 * φ true := by
  obtain ⟨lo, hi⟩ := abs_le.1 ht
  rw [biasedBit, ex_coin (by linarith) (by linarith)]
  ring

/-- Round each coordinate of `y` to a sign, independently and without changing its mean. -/
def randomCorner (y : ι → ℝ) : Law (ι → Bool) := Law.pi fun i => biasedBit (y i)

theorem ex_randomCorner {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) : (randomCorner y).ex F = multilinear F y := by
  rw [randomCorner, ex_pi_eq_multilinear]
  refine congrArg _ (funext fun i => ?_)
  rw [ex_biasedBit (hy i), bitSign_false, bitSign_true]
  ring

/-! ## Taylor coefficients -/

variable [DecidableEq ι]

/-- The derivative of the extension at `y`, taken once in each variable of `S`. -/
def taylorCoeff (y : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T : Finset ι, Cube.coeff F T * if S ⊆ T then ∏ i ∈ T \ S, y i else 0

/-- Taylor's formula. -/
theorem multilinear_add (y z : ι → ℝ) :
    multilinear F (fun i => y i + z i) = ∑ S : Finset ι, taylorCoeff F y S * ∏ i ∈ S, z i := by
  simp only [multilinear, taylorCoeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have subsets : T.powerset = univ.filter (· ⊆ T) := by ext; simp
  simp only [add_comm (y _)]
  rw [prod_add, subsets, sum_filter, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- Fix the variable `i` to the sign of `y i` with probability `|y i|`, and otherwise leave it free. -/
def randomFixing (y : ι → ℝ) : Law (Restriction ι) :=
  Law.pi fun i => (coin |y i|).map fun fix => if fix then some (decide (y i < 0)) else none

theorem abs_mul_bitSign (t : ℝ) : |t| * bitSign (decide (t < 0)) = t := by
  by_cases h : t < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.1 h)]

/-- The Fourier coefficients of a random restriction are, on average, the Taylor coefficients at `y`, with each variable
scaled by its distance from the boundary. -/
theorem ex_coeff_randomFixing {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) (S : Finset ι) :
    ((randomFixing y).ex fun fixed => Cube.coeff (fun x => F (fixed.fill x)) S) =
      taylorCoeff F y S * ∏ i ∈ S, (1 - |y i|) := by
  have expansion (x : ι → Bool) : ((randomFixing y).ex fun fixed => F (fixed.fill x)) =
      ∑ S, (taylorCoeff F y S * ∏ i ∈ S, (1 - |y i|)) * Cube.chi S x :=
    calc _ = ((randomFixing y).map fun fixed i => (fixed i).getD (x i)).ex F := rfl
      _ = multilinear F fun i => y i + (1 - |y i|) * bitSign (x i) := by
        rw [randomFixing, ← Law.pi_map _ fun i (o : Option Bool) => o.getD (x i), ex_pi_eq_multilinear]
        refine congrArg _ (funext fun i => ?_)
        rw [Law.ex_map, Law.ex_map, ex_coin (abs_nonneg _) (hy i)]
        simp [abs_mul_bitSign]
      _ = _ := by simp only [multilinear_add, prod_mul_distrib, Cube.chi, mul_assoc]
  rw [← Cube.coeff_ex]
  simp only [expansion]
  exact Cube.coeff_sum_mul_chi _ S

/-- If all restrictions of `f` have L_{1,k} ≤ B, then so do its scaled Taylor coefficients at every point of the
solid cube. -/
theorem sum_abs_taylorCoeff_le {f : (ι → Bool) → Bool} {k : ℕ} {B : ℝ}
    (growth : ∀ fixed, Cube.levelL1 (plusMinus (restrict f fixed)) k ≤ B) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    ∑ S ∈ univ.powersetCard k, |taylorCoeff (plusMinus f) y S| * ∏ i ∈ S, (1 - |y i|) ≤ B :=
  calc _ = ∑ S ∈ univ.powersetCard k,
        |(randomFixing y).ex fun fixed => Cube.coeff (plusMinus (restrict f fixed)) S| := by
        refine sum_congr rfl fun S _ => Eq.trans ?_ (congrArg _ (ex_coeff_randomFixing (plusMinus f) hy S).symm)
        rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => sub_nonneg.2 (hy i))]
    _ ≤ ∑ S ∈ univ.powersetCard k, (randomFixing y).ex fun fixed => |Cube.coeff (plusMinus (restrict f fixed)) S| :=
        sum_le_sum fun S _ => Law.abs_ex_le _ _
    _ ≤ B := by rw [← Law.ex_sum]; exact Law.ex_le_const _ growth

end FourierGrowth
