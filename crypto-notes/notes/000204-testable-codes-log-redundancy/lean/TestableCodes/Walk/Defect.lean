import TestableCodes.Stablest

/-!
# The theorem on the cube, in a form that can be averaged

A random restriction meets the hypothesis of Majority is Stablest only most of the time, and the paper handles the
exceptions by Markov's inequality. We make the same argument once, on the cube: the theorem holds for every function,
with an extra error proportional to a *defect*. It will then be enough to bound the mean defect.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset

variable {Y : Type} [Fintype Y] [DecidableEq Y] {ρ ε p s : ℝ} {h h₀ : (Y → F₂) → ℝ}

/-- The **defect** of a function `h` on a cube is small if its mean is close to `p`, and if it is close to a function
`h₀` with small influences. -/
def defect (p : ℝ) (h h₀ : (Y → F₂) → ℝ) : ℝ :=
  ((unif _).ex h - p) ^ 2 + ∑ y, Cube.influence h₀ y ^ 2 + (unif _).ex fun x => (h x - h₀ x) ^ 2

/-- On every cube, the noise stability exceeds `Γ_ρ (p) + ε` by at most the defect divided by `σ`. -/
def StablestUpToDefect (ρ ε σ : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (p : ℝ) (h h₀ : (Y → F₂) → ℝ), (∀ x, h x ∈ Set.Icc 0 1) →
    ∑ S : Finset Y, ρ ^ #S * Cube.coeff h S ^ 2 ≤ gaussianStability ρ p + ε + defect p h h₀ / σ

theorem defect_nonneg : 0 ≤ defect p h h₀ :=
  add_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)

theorem influence_le_of_close (h h₀ : (Y → F₂) → ℝ) (y : Y) :
    Cube.influence h y ≤ 2 * Cube.influence h₀ y + 2 * (unif _).ex fun x => (h x - h₀ x) ^ 2 := by
  grw [← Cube.sum_coeff_sq_le _ {S | y ∈ S}]
  simp only [Cube.influence_eq_sum, Cube.coeff_sub, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun S _ => by linarith [sq_nonneg (Cube.coeff h S - 2 * Cube.coeff h₀ S)]

/-- A function with a small defect has nearly the right mean, and small influences. -/
theorem of_defect_le (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (small : defect p h h₀ ≤ s ^ 2) :
    |(unif _).ex h - p| ≤ s ∧ ∀ y, Cube.influence h y ≤ 4 * s := by
  -- The three terms of the defect are nonnegative, so each of them is small.
  have mean := sq_nonneg ((unif _).ex h - p)
  have influences := sum_nonneg fun y (_ : y ∈ univ) => sq_nonneg (Cube.influence h₀ y)
  have distance := (unif _).ex_nonneg _ fun x => sq_nonneg (h x - h₀ x)
  rw [defect] at small
  refine ⟨abs_le_of_sq_le_sq (by linarith) hs₀, fun y => ?_⟩
  have term := single_le_sum (fun y _ => sq_nonneg (Cube.influence h₀ y)) (mem_univ y)
  have flat : Cube.influence h₀ y ≤ s := le_of_sq_le_sq (by linarith) hs₀
  have square : s ^ 2 ≤ s := pow_le_of_le_one hs₀ hs₁ two_ne_zero
  linarith [influence_le_of_close h h₀ y]

/-- If the defect is small, then (8.3) applies. Otherwise it is enough that the noise stability is at most `1`. -/
theorem exists_stablestUpToDefect (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hε : 0 < ε) :
    ∃ σ > 0, StablestUpToDefect ρ (2 * ε) σ := by
  obtain ⟨τ, hτ, stablest⟩ := majority_is_stablest hρ₀ hρ₁ hε
  obtain ⟨s, hs₀, hsε, hsτ, hs₁⟩ : ∃ s > 0, s ≤ ε / 2 ∧ s ≤ τ / 4 ∧ s ≤ 1 :=
    ⟨min (ε / 2) (min (τ / 4) 1), by positivity, by simp⟩
  refine ⟨s ^ 2, by positivity, fun Y _ _ p h h₀ bounded => ?_⟩
  obtain small | large := le_total (defect p h h₀) (s ^ 2)
  · obtain ⟨near, flat⟩ := of_defect_le hs₀.le hs₁ small
    have nonneg : 0 ≤ defect p h h₀ / s ^ 2 := div_nonneg defect_nonneg (sq_nonneg s)
    have cube := stablest Y h bounded fun y => by linarith [flat y]
    have lipschitz := gaussianStability_le_add (abs_le.2 ⟨by linarith, hρ₁.le⟩) ((unif _).ex h) p
    linarith
  · have nonneg : 0 ≤ gaussianStability ρ p := MeasureTheory.measureReal_nonneg
    calc ∑ S : Finset Y, ρ ^ #S * Cube.coeff h S ^ 2
      _ ≤ ∑ S : Finset Y, Cube.coeff h S ^ 2 :=
        sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ₀.le hρ₁.le)
      _ ≤ 1 := Cube.sum_coeff_sq_le_one (fun x => (abs_of_nonneg (bounded x).1).trans_le (bounded x).2) _
      _ ≤ defect p h h₀ / s ^ 2 := (one_le_div (pow_pos hs₀ 2)).2 large
      _ ≤ gaussianStability ρ p + 2 * ε + defect p h h₀ / s ^ 2 := by linarith

end TestableCodes.Walk
