import Superlinear.LinearSystems.LowDegree

/-! # A solver has a large Fourier coefficient of high rank (Section 21.3, Step 2)

A solver does not see the matrix, but a long description `θ` of it, which is drawn from a distribution `μ`. Average its
answer over all descriptions of a given matrix. If all Fourier coefficients of high rank were tiny, we could drop them,
and be left with a function of low degree that solves linear systems. By `LowDegree.lean` there is none. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {m : ℕ} {Θ : Type} (μ : Law Θ) (M : Θ → Square m) (f : Θ → ℝ)

/-- The correlation of `f θ` with a character of the matrix `M θ`. -/
def coefficient (Ξ : Square m) : ℝ := μ.ex fun θ => f θ * character Ξ (M θ)

/-- The function of the matrix that has these coefficients. It is the mean of `f` over the descriptions of `N`, times
the density of `M θ` at `N`. For `f = 1` it is that density. -/
def averaged (N : Square m) : ℝ := μ.ex fun θ => f θ * if M θ = N then (Fintype.card (Square m) : ℝ) else 0

/-- The same function without its coefficients of rank above `w`. -/
def truncated (w : ℕ) (N : Square m) : ℝ := ∑ Ξ : Square m with Ξ.rank ≤ w, coefficient μ M f Ξ * character Ξ N

/-- The matrix `M θ` is nearly uniform: the mean of a nontrivial character is at most 1/2, divided by the number of
characters. -/
def NearlyUniform : Prop := ∀ Ξ ≠ 0, |μ.ex fun θ => character Ξ (M θ)| ≤ 1 / 2 / Fintype.card (Square m)

theorem rankDegreeLE_truncated (w : ℕ) : RankDegreeLE (truncated μ M f w) w :=
  RankDegreeLE.sum _ _ fun _ low => rankDegreeLE_character (mem_filter.1 low).2

variable {μ M f}

/-- Fourier inversion, with a total error of `ε` in the coefficients. -/
theorem abs_averaged_sub_le {c : Square m → ℝ} {ε : ℝ}
    (close : ∀ Ξ, |coefficient μ M f Ξ - c Ξ| ≤ ε / Fintype.card (Square m)) (N : Square m) :
    |averaged μ M f N - ∑ Ξ, c Ξ * character Ξ N| ≤ ε := by
  have inversion : averaged μ M f N = ∑ Ξ, coefficient μ M f Ξ * character Ξ N := by
    simp only [averaged, coefficient, ← sum_character_mul, mul_sum, Law.ex_sum, ← mul_assoc, Law.ex_mul_const]
  simp only [inversion, ← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_character, mul_one]
  refine (sum_le_sum fun Ξ _ => close Ξ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The density of a nearly uniform matrix is between 1/2 and 3/2. -/
theorem NearlyUniform.density (uniform : NearlyUniform μ M) (N : Square m) :
    |averaged μ M (fun _ => 1) N - 1| ≤ 1 / 2 := by
  have close (Ξ : Square m) :
      |coefficient μ M (fun _ => 1) Ξ - if Ξ = 0 then 1 else 0| ≤ 1 / 2 / Fintype.card (Square m) := by
    split_ifs with zero
    · simp only [coefficient, zero, character_zero, mul_one, Law.ex_const, sub_self, abs_zero]
      positivity
    · simpa only [coefficient, one_mul, sub_zero] using uniform Ξ zero
  simpa only [one_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, character_zero]
    using abs_averaged_sub_le close N

/-- Dropping tiny coefficients changes the function little. -/
theorem abs_averaged_sub_truncated_le {w : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (tiny : ∀ Ξ : Square m, w < Ξ.rank → |coefficient μ M f Ξ| ≤ ε / Fintype.card (Square m)) (N : Square m) :
    |averaged μ M f N - truncated μ M f w N| ≤ ε := by
  simp only [truncated, sum_filter, ← ite_zero_mul]
  refine abs_averaged_sub_le (fun Ξ => ?_) N
  split_ifs with low
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero]
    exact tiny Ξ (not_le.1 low)

/-- A bound that holds for every description of `N` holds for the average, up to the density. -/
theorem le_averaged_mul {N : Square m} {c : ℝ} (sign : ℝ) (h : ∀ θ, M θ = N → c ≤ f θ * sign) :
    c * averaged μ M (fun _ => 1) N ≤ averaged μ M f N * sign := by
  rw [averaged, averaged, ← Law.ex_const_mul, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun θ => ?_
  split_ifs with describes
  · rw [one_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h θ describes) (Nat.cast_nonneg _)
  · simp

/-- **A solver is correlated with a linear form of high rank.** Here `bias y θ` is the expected sign of its answer for
the right-hand side `y`, and the answer is to be the coordinate `i₀` of the solution. -/
theorem exists_high_rank {w : ℕ} {i₀ : Fin m} (bias : Word m → Θ → ℝ) (uniform : NearlyUniform μ M)
    (large : 5 * w + 18 ≤ m) (bounded : ∀ y θ, |bias y θ| ≤ 1)
    (solves : ∀ θ x, IsUnit (M θ) → 1 / 3 ≤ bias (M θ *ᵥ x) θ * bitSign (x i₀)) :
    ∃ (y : Word m) (Ξ : Square m), w ≤ Ξ.rank ∧ 1 / 12 / Fintype.card (Square m) ≤ |coefficient μ M (bias y) Ξ| := by
  by_contra! none
  -- The truncated solver is then within 1/12 of the averaged one.
  have close (y : Word m) (N : Square m) : |averaged μ M (bias y) N - truncated μ M (bias y) w N| ≤ 1 / 12 :=
    abs_averaged_sub_truncated_le (by norm_num) (fun Ξ high => (none y Ξ high.le).le) N
  -- So it is bounded by 3/2 + 1/12,
  have stillBounded (y : Word m) (N : Square m) : |truncated μ M (bias y) w N| ≤ 2 := by
    have below : -1 * averaged μ M (fun _ => 1) N ≤ averaged μ M (bias y) N * 1 :=
      le_averaged_mul 1 fun θ _ => by linarith [(abs_le.1 (bounded y θ)).1]
    have above : -1 * averaged μ M (fun _ => 1) N ≤ averaged μ M (bias y) N * -1 :=
      le_averaged_mul (-1) fun θ _ => by linarith [(abs_le.1 (bounded y θ)).2]
    have density := (abs_le.1 (uniform.density N)).2
    obtain ⟨_, _⟩ := abs_le.1 (close y N)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- and it leans toward the right answer by 1/3 · 1/2 - 1/12.
  have stillSolves (N : Square m) (x : Word m) (unit : IsUnit N) :
      1 / 12 ≤ truncated μ M (bias (N *ᵥ x)) w N * bitSign (x i₀) := by
    have margin : 1 / 3 * averaged μ M (fun _ => 1) N ≤ averaged μ M (bias (N *ᵥ x)) N * bitSign (x i₀) :=
      le_averaged_mul _ (by rintro θ rfl; exact solves θ x unit)
    have density := (abs_le.1 (uniform.density N)).1
    obtain ⟨_, _⟩ := abs_le.1 (close (N *ᵥ x) N)
    rcases bitSign_eq_or (x i₀) with sign | sign <;> rw [sign] at margin ⊢ <;> linarith
  exact not_lt.2 large (lt_of_solves (fun y => rankDegreeLE_truncated μ M (bias y) w) stillBounded stillSolves)

end Superlinear.LinearSystems
