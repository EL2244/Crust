import Shared.Probability.Fourier.Cube

/-!
# Means and fractions over a finite set

The proofs write `(-1)ᵃ` as the shared library's `bitSign a`.
-/

namespace ModThree

open Finset
open scoped BigOperators

variable {ι Ω : Type} [Fintype Ω]

theorem neg_one_pow_val (a : ZMod 2) : (-1 : ℝ) ^ a.val = bitSign a := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  all_goals simp [ZMod.val_one]

theorem dens_eq_expect (E : Ω → Prop) [DecidablePred E] : (dens {x | E x} : ℝ) = 𝔼 x, if E x then 1 else 0 := by
  rw [nnratCast_dens, Fintype.expect_eq_sum_div_card, sum_boole]

theorem dens_eq_pr [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] : (dens {x | E x} : ℝ) = (unif Ω).pr E := by
  rw [nnratCast_dens, pr_unif]

theorem dens_agree [Nonempty Ω] {R : Type} [DecidableEq R] (f g : Ω → R) :
    (dens {x | f x = g x} : ℝ) = 1 - hammingDist f g / Fintype.card Ω := by
  rw [hammingDist, ← pr_unif, Law.pr_not, sub_sub_cancel, dens_eq_pr]

/-- The correlation of two bits says how often they agree. -/
theorem expect_bitSign_mul [Nonempty Ω] {B : Type} [BitType B] [DecidableEq B] (f g : Ω → B) :
    𝔼 x, bitSign (f x) * bitSign (g x) = 2 * (dens {x | f x = g x} : ℝ) - 1 := by
  rw [Fintype.expect_eq_sum_div_card, ← ex_unif, Law.ex_bitSign_mul, dens_eq_pr]

/-- The coordinates of a random point are independent. -/
theorem expect_prod [Fintype ι] [DecidableEq ι] (f : Ω → ℂ) :
    𝔼 x : ι → Ω, ∏ i, f (x i) = (𝔼 a, f a) ^ Fintype.card ι := by
  simp [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum fun (_ : ι) => f, div_pow]

theorem norm_expect_le_of_forall_le [Nonempty Ω] {F : Ω → ℂ} {M : ℝ} (h : ∀ x, ‖F x‖ ≤ M) : ‖𝔼 x, F x‖ ≤ M :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => h x)

/-- A combination of functions with small means has a small mean. -/
theorem norm_expect_le_of_eq_sum {F : Ω → ℂ} {M : ℝ} (s : Finset ι) (a : ι → ℂ) (g : ι → Ω → ℂ)
    (eq : ∀ x, F x = ∑ i ∈ s, a i * g i x) (small : ∀ i ∈ s, ‖𝔼 x, g i x‖ ≤ M) : ‖𝔼 x, F x‖ ≤ (∑ i ∈ s, ‖a i‖) * M := by
  simp only [eq, expect_sum_comm, ← mul_expect, sum_mul]
  exact norm_sum_le_of_le _ fun i hi => norm_mul_le_of_le le_rfl (small i hi)

end ModThree
