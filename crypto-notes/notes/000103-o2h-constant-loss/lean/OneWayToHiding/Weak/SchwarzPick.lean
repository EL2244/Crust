import OneWayToHiding.Weak.Runs

/-! # The Schwarz–Pick lemma for a finite step

The paper bounds the derivative in ζ of a run's final state by the chance of a report, and integrates. An extractor here has
finitely many programs, so we need the same for a finite step, in terms of the chance of a report at its middle.

We follow three runs at once, at the middle of the step and at its two ends, and find a quadratic form in their states that no
measurement increases. -/

noncomputable section
namespace OneWayToHiding.Weak
open Matrix Shared.Quantum
variable {ι : Type} [Fintype ι] {ζ τ : ℝ}

/-- The image of τ under the map of the unit disc that takes 0 to ζ. -/
def shift (ζ τ : ℝ) : ℝ := (ζ + τ) / (1 + ζ * τ)

/-- The form weighs the first difference of three states, their second difference, and the middle one. -/
def spread (τ : ℝ) (x y z : Ket ι) : ℝ :=
  (1 - τ ^ 4) * (τ ^ 2 * normSq (x - z) + normSq (x - y + (z - y))) + 4 * τ ^ 4 * normSq y

/-- The same for one real coordinate. -/
def spreadAt (τ x y z : ℝ) : ℝ := (1 - τ ^ 4) * (τ ^ 2 * (x - z) ^ 2 + (x - y + (z - y)) ^ 2) + 4 * τ ^ 4 * y ^ 2

theorem spread_eq_sum (τ : ℝ) (x y z : Ket ι) :
    spread τ x y z = ∑ i, (spreadAt τ (x i).re (y i).re (z i).re + spreadAt τ (x i).im (y i).im (z i).im) := by
  simp only [spread, normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spreadAt, Complex.sq_norm, Complex.normSq_apply, Pi.add_apply, Pi.sub_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

variable (hζ : ζ ^ 2 ≤ 1) (hτ : τ ^ 2 < 1)
include hζ hτ

/-- On a crucial coordinate, a measurement lowers the form by 1 - ζ² times a square. -/
theorem spreadAt_le (x y z : ℝ) : spreadAt τ (shift ζ τ * x) (ζ * y) (shift ζ (-τ) * z) ≤ spreadAt τ x y z := by
  have cancel {σ : ℝ} (small : σ ^ 2 < 1) (x : ℝ) : ∃ v, shift ζ σ * x = (ζ + σ) * v ∧ x = (1 + ζ * σ) * v :=
    have pos : 0 < 1 + ζ * σ := by linarith [sq_nonneg (ζ + σ)]
    ⟨x / (1 + ζ * σ), by rw [shift]; ring, (mul_div_cancel₀ _ pos.ne').symm⟩
  obtain ⟨v, above, rfl⟩ := cancel hτ x
  obtain ⟨w, below, rfl⟩ := cancel (σ := -τ) (by rwa [neg_sq]) z
  rw [above, below]
  refine le_of_le_of_eq (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.2 hζ) (sq_nonneg ((1 - τ ^ 4) * (v + w) - 2 * y)))) ?_
  unfold spreadAt; ring

variable [DecidableEq ι]

theorem Move.spread_le (m : Move ι) (x y z : Ket ι) :
    spread τ (m.op (shift ζ τ) *ᵥ x) (m.op ζ *ᵥ y) (m.op (shift ζ (-τ)) *ᵥ z) ≤ spread τ x y z := by
  classical
  cases m with
  | apply U unitary => simp only [spread, op, ← mulVec_sub, ← mulVec_add, IsIsometry.normSq_mulVec unitary, le_refl]
  | look E =>
    rw [spread_eq_sum, spread_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases crucial : E i
    · simp only [op, damp_mulVec, ite_eq_left crucial, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact add_le_add (spreadAt_le hζ hτ ..) (spreadAt_le hζ hτ ..)
    · simp only [op, damp_mulVec, ite_eq_right crucial, le_refl]

theorem Run.spread_le (T : Run ι) (x y z : Ket ι) :
    spread τ (T.op (shift ζ τ) *ᵥ x) (T.op ζ *ᵥ y) (T.op (shift ζ (-τ)) *ᵥ z) ≤ spread τ x y z := by
  induction T generalizing x y z with
  | nil => simp only [op, one_mulVec, le_refl]
  | cons m T ih =>
    simp only [op, ← mulVec_mulVec]
    exact (ih ..).trans (m.spread_le hζ hτ x y z)

/-- **The runs on either side of ζ end close together, unless the run at ζ is likely to report.** -/
theorem Run.schwarz_pick (T : Run ι) (ψ : Ket ι) :
    (1 - τ ^ 4) * normSq (T.op (shift ζ τ) *ᵥ ψ - T.op (shift ζ (-τ)) *ᵥ ψ) ≤ 4 * τ ^ 2 * ((1 - ζ ^ 2) * T.mass ζ ψ) := by
  rcases eq_or_ne τ 0 with rfl | step
  · simp
  have falls := T.spread_le hζ hτ ψ ψ ψ
  have start : spread τ ψ ψ ψ = 4 * τ ^ 4 * normSq ψ := by simp [spread]
  rw [start, spread, normSq_op] at falls
  have weight : 0 ≤ 1 - τ ^ 4 := by linarith [pow_le_one₀ (n := 2) (sq_nonneg τ) hτ.le]
  have second := mul_nonneg weight
    (normSq_nonneg (T.op (shift ζ τ) *ᵥ ψ - T.op ζ *ᵥ ψ + (T.op (shift ζ (-τ)) *ᵥ ψ - T.op ζ *ᵥ ψ)))
  exact le_of_mul_le_mul_left (a := τ ^ 2) (by linarith) (by positivity)

end OneWayToHiding.Weak
