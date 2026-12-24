import TwoWeak.Cascade.Dense
import TwoWeak.Cascade.Quasirandom
import TwoWeak.Shuffle.Degree
import Shared.Probability.Concentration.Chebyshev

/-!
# The mixing lemma (Lemma 10.4)

Let `ν` be a family of permutations that looks uniform to bounded polynomials of low degree. One dense part of `ν` may be
visibly biased, but the product of two looks uniform.

The paper carries the quasirandomness of the symmetric group over to `ν` by the trace method. Here the Cauchy–Schwarz inequality
is used twice instead, each time to trade a dense part of `ν` for a uniform permutation. As a result, `ν` only has to look
uniform to within about `1/N²`.
-/

noncomputable section
namespace TwoWeak.Cascade
open Equiv Fintype Shared.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {δ ρ : ℝ} {ν ν₁ ν₂ : Law (Perm V)} {f p : Perm V → ℝ}

/-- By Cauchy–Schwarz, a mean over a dense part of `ν` is bounded by a mean square over the whole group. -/
theorem sq_ex_dense_le (fools : FoolsDegree (2 * d) δ ν) (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (small : ∀ π, |f π| ≤ 1)
    (pos : 0 < ρ) (dense : IsDensePart ρ ν₁ ν) : ρ * ν₁.ex f ^ 2 ≤ ((unif (Perm V)).ex fun π => f π ^ 2) + δ :=
  calc ρ * ν₁.ex f ^ 2 ≤ ρ * ν₁.ex fun π => f π ^ 2 := mul_le_mul_of_nonneg_left (ν₁.ex_sq_le f) pos.le
    _ ≤ ν.ex fun π => f π ^ 2 := dense.mul_ex_le pos fun _ _ => sq_nonneg _
    _ ≤ _ := sub_le_iff_le_add'.1 <| le_of_abs_le <| fools _ (by simpa only [sq, two_mul] using degree.mul degree)
      fun π => ⟨sq_nonneg _, sq_abs (f π) ▸ pow_le_one₀ (abs_nonneg _) (small π)⟩

variable (large : 5 ≤ card V) (low : d + 2 ≤ card V) (fools : FoolsDegree (2 * d) δ ν) (accurate : δ * (card V - 1) ^ 2 ≤ 1 / 8)
  (pos : 0 < ρ) (le_one : ρ ≤ 1) (dense₁ : IsDensePart ρ ν₁ ν) (dense₂ : IsDensePart ρ ν₂ ν)
include large low fools accurate pos le_one dense₂

/-- After averaging over the second factor, a centred function `f` is small at almost every first factor. -/
theorem mean_square_le (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (small : ∀ π, |f π| ≤ 1)
    (centred : (unif (Perm V)).ex f = 0) (variance : ((unif (Perm V)).ex fun π => f π ^ 2) ≤ 1 / 4) :
    ρ * (card V - 1) * ((unif (Perm V)).ex fun x => (ν₂.ex fun y => f (x * y)) ^ 2) ≤ 1 / 2 := by
  let φ (x : Perm V) := ν₂.ex fun y => f (x * y)
  let ψ (y : Perm V) := (unif (Perm V)).ex fun x => φ x * f (x * y)
  -- The mean square of `φ` is the mean of `ψ` over the dense part, and quasirandomness makes `ψ` much smaller than `φ`.
  have mean : ν₂.ex ψ = (unif (Perm V)).ex fun x => φ x ^ 2 := by simp only [ψ, ν₂.ex_comm, Law.ex_const_mul, sq, φ]
  have trade := sq_ex_dense_le (f := ψ) fools
    (.ex _ fun x _ => (Shuffle.degreeIn_mul_mul degree x 1).map (φ x * ·) (mul_add _))
    (fun y => Law.abs_ex_le_const _ fun x =>
      (abs_mul _ _).trans_le (mul_le_one₀ (ν₂.abs_ex_le_const fun _ => small _) (abs_nonneg _) (small _))) pos dense₂
  have nonneg : 0 ≤ (unif (Perm V)).ex fun x => φ x ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have shrinks : (card V - 1) * ((unif (Perm V)).ex fun y => ψ y ^ 2) ≤ _ :=
    (quasirandom large degree low centred φ).trans (mul_le_mul_of_nonneg_left variance nonneg)
  have many : (0 : ℝ) ≤ card V - 1 := sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ card V))
  rw [mean] at trade
  show _ * ((unif (Perm V)).ex fun x => φ x ^ 2) ≤ _
  generalize ((unif (Perm V)).ex fun x => φ x ^ 2) = a, (card V - 1 : ℝ) = D at *
  have quadratic : (ρ * D * a) ^ 2 ≤ ρ * D * a / 4 + 1 / 8 := by
    linarith [mul_le_mul_of_nonneg_left trade (mul_nonneg pos.le (sq_nonneg D)),
      mul_le_mul_of_nonneg_left shrinks (mul_nonneg pos.le many), mul_le_mul_of_nonneg_left accurate pos.le]
  linarith [sq_nonneg (ρ * D * a - 1 / 2)]

include dense₁

/-- **Lemma 10.4.** The product of two dense parts of `ν` looks uniform, with any fixed permutations around and between them. -/
theorem dense_product_mixes (degree : DegreeIn (fun π : Perm V => ⇑π) d p) (range : ∀ π, p π ∈ Set.Icc 0 1) (u v w : Perm V) :
    |(ν₁.ex fun x => ν₂.ex fun y => p (u * x * v * y * w)) - (unif (Perm V)).ex p| ≤ 1 / (ρ * √(card V - 1)) := by
  have invariant (a b : Perm V) (φ : Perm V → ℝ) : ((unif (Perm V)).ex fun x => φ (a * x * b)) = (unif (Perm V)).ex φ :=
    ex_unif_equiv ((Equiv.mulLeft a).trans (.mulRight b)) φ
  let f (π : Perm V) := p (u * π * w) - (unif (Perm V)).ex p
  have f_degree : DegreeIn (fun π : Perm V => ⇑π) d f := by
    simpa only [f, sub_eq_add_neg] using (Shuffle.degreeIn_mul_mul degree u w).add (.const _)
  have small (π : Perm V) : |f π| ≤ 1 := abs_sub_le_of_nonneg_of_le (range _).1 (range _).2
    (Law.ex_nonneg _ _ fun π => (range π).1) (Law.ex_le_const _ fun π => (range π).2)
  have variance : ((unif (Perm V)).ex fun π => f π ^ 2) ≤ 1 / 4 :=
    (invariant u w fun π => (p π - (unif (Perm V)).ex p) ^ 2).trans_le
      ((Law.variance_le_of_bounded _ p fun π _ => range π).trans_eq (by norm_num))
  have second := mean_square_le large low fools accurate pos le_one dense₂ f_degree small
    (by simp only [f, Law.ex_sub, invariant, Law.ex_const, sub_self]) variance
  have first := sq_ex_dense_le (f := fun x => ν₂.ex fun y => f (1 * x * v * y)) fools
    (.ex _ fun y _ => by simpa only [mul_assoc] using Shuffle.degreeIn_mul_mul f_degree 1 (v * y))
    (fun _ => ν₂.abs_ex_le_const fun _ => small _) pos dense₁
  rw [invariant 1 v fun x => (ν₂.ex fun y => f (x * y)) ^ 2] at first
  have bias : (ν₁.ex fun x => ν₂.ex fun y => f (1 * x * v * y)) =
      (ν₁.ex fun x => ν₂.ex fun y => p (u * x * v * y * w)) - (unif (Perm V)).ex p := by
    simp only [f, Law.ex_sub, Law.ex_const, one_mul, mul_assoc]
  have many : (1 : ℝ) ≤ card V - 1 := le_sub_iff_add_le.2 (by exact_mod_cast (by omega : 1 + 1 ≤ card V))
  rw [← bias]
  generalize (card V - 1 : ℝ) = D at *
  have D_pos : 0 < D := one_pos.trans_le many
  have negligible : δ * D ≤ 1 / 8 := le_of_mul_le_mul_right (by linarith) D_pos
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt D_pos.le, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left first (mul_pos pos D_pos).le, mul_le_mul_of_nonneg_left negligible pos.le]

end TwoWeak.Cascade
