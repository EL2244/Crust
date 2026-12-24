import Mathlib
import Shared.Probability.Basic

/-!
# Averages

An average `𝔼` over a finite type is an expectation under the uniform law, and commutes with any other expectation.
-/

namespace SuperlinearShares

open Finset
open scoped BigOperators

variable {ι α : Type} [Fintype ι]

theorem expect_eq_ex_unif [Nonempty ι] (φ : ι → ℝ) : 𝔼 i, φ i = (unif ι).ex φ := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]

theorem ex_expect (μ : Law α) (φ : α → ι → ℝ) : (μ.ex fun a => 𝔼 i, φ a i) = 𝔼 i, μ.ex fun a => φ a i := by
  simp only [Fintype.expect_eq_sum_div_card, Law.ex_div_const, Law.ex_sum]

theorem abs_expect_le_const [Nonempty ι] {φ : ι → ℝ} {B : ℝ} (h : ∀ i, |φ i| ≤ B) : |𝔼 i, φ i| ≤ B :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => h i)

end SuperlinearShares
