import Shared.Quantum.Operators
import Shared.LinearAlgebra.Estimates

/-! # Amplitude amplification

Two reflections make a rotation (Brassard, Høyer, Mosca and Tapp). If the amplitude of success is sin θ, then `n` rounds turn it
into sin((2n + 1)θ). -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S P : Op ι} {ψ : Ket ι} {θ : ℝ}

/-- The reflection that changes the sign of the range of `P`. -/
def flipSign (P : Op ι) : Op ι := 1 - (2 : ℂ) • P

/-- One round of amplification. `P` projects on success, and `S` on the starting state. -/
def groverIterate (S P : Op ι) : Op ι := -flipSign S * flipSign P

theorem flipSign_mulVec (P : Op ι) (ψ : Ket ι) : flipSign P *ᵥ ψ = ψ - (2 : ℂ) • P *ᵥ ψ := by
  rw [flipSign, sub_mulVec, one_mulVec, smul_mulVec]

theorem isUnitary_flipSign (h : IsStarProjection P) : IsUnitary (flipSign P) := isIsometry_of_normSq fun ψ => by
  rw [flipSign_mulVec, two_smul, normSq_sub, normSq_add, braket_add_right, Complex.add_re, ← normSq_eq_re,
    ← normSq_projection_mulVec h]
  ring

omit [Fintype ι] in
theorem flipSign_proj (E : ι → Prop) [DecidablePred E] : flipSign (proj E) = diagonal fun i => if E i then -1 else 1 := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hE : E i <;> norm_num [flipSign, proj, hE]
  · simp [flipSign, proj, h]

/-- To reflect in `U ψ`, undo `U`, reflect in `ψ`, and apply `U` again. -/
theorem flipSign_ketbra_mulVec {U : Op ι} (hU : IsUnitary U) (ψ : Ket ι) :
    flipSign (ketbra (U *ᵥ ψ) (U *ᵥ ψ)) = U * flipSign (ketbra ψ ψ) * Uᴴ := by
  rw [flipSign, flipSign, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU.mul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    mul_ketbra, ketbra_mul, conjTranspose_conjTranspose]

/-- The rounds only rescale the good and the bad part of `ψ`. `S` may project on more than `ψ`, as it does in oblivious
amplification. -/
theorem groverIterate_pow_mulVec (hP : P * P = P) (hS : S *ᵥ ψ = ψ) (hθ : S *ᵥ P *ᵥ ψ = ((sin θ ^ 2 : ℝ) : ℂ) • ψ) (n : ℕ) :
    ∃ a b : ℝ, groverIterate S P ^ n *ᵥ ψ = (a : ℂ) • P *ᵥ ψ + (b : ℂ) • (ψ - P *ᵥ ψ) ∧
      a * sin θ = sin ((2 * n + 1) * θ) ∧ b * cos θ = cos ((2 * n + 1) * θ) := by
  induction n with
  | zero => exact ⟨1, 1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, e, ha, hb⟩ := ih
    have twice : P *ᵥ P *ᵥ ψ = P *ᵥ ψ := by rw [mulVec_mulVec, hP]
    have angle : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ = (2 * n + 1) * θ + 2 * θ := by push_cast; ring
    refine ⟨2 * (b * (1 - sin θ ^ 2) - a * sin θ ^ 2) + a, 2 * (b * (1 - sin θ ^ 2) - a * sin θ ^ 2) - b, ?_, ?_, ?_⟩
    · generalize sin θ ^ 2 = p at hθ
      rw [pow_succ', ← mulVec_mulVec, e, groverIterate, ← mulVec_mulVec, neg_mulVec]
      simp only [flipSign_mulVec, mulVec_add, mulVec_sub, mulVec_smul, twice, hS, hθ]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    · rw [angle, sin_add, ← ha, ← hb, sin_two_mul, cos_two_mul]
      linear_combination (-2 * (a + b) * sin θ) * sin_sq_add_cos_sq θ
    · rw [angle, cos_add, ← ha, ← hb, sin_two_mul, cos_two_mul]
      linear_combination (-2 * b * cos θ) * sin_sq_add_cos_sq θ

/-- Amplitude amplification: `n` rounds multiply the good part of `ψ` by sin((2n + 1)θ) / sin θ. -/
theorem amplitude_amplification (hP : IsStarProjection P) (hψ : IsState ψ) (hθ : normSq (P *ᵥ ψ) = sin θ ^ 2) (n : ℕ) :
    ∃ a : ℝ, P *ᵥ groverIterate (ketbra ψ ψ) P ^ n *ᵥ ψ = (a : ℂ) • P *ᵥ ψ ∧ a * sin θ = sin ((2 * n + 1) * θ) := by
  have twice : P *ᵥ P *ᵥ ψ = P *ᵥ ψ := by rw [mulVec_mulVec, hP.mul_self]
  obtain ⟨a, b, e, ha, -⟩ := groverIterate_pow_mulVec (S := ketbra ψ ψ) (ψ := ψ) (θ := θ) hP.mul_self
    (by rw [ketbra_mulVec, hψ.braket_self, one_smul])
    (by rw [ketbra_mulVec, ← hθ, ← braket_self, braket_mulVec_left, hP.isHermitian.eq, twice]) n
  exact ⟨a, by simp only [e, mulVec_add, mulVec_sub, mulVec_smul, twice, sub_self, smul_zero, add_zero], ha⟩

/-- The probability of success after `n` rounds. -/
theorem normSq_amplified (hP : IsStarProjection P) (hψ : IsState ψ) (hθ : normSq (P *ᵥ ψ) = sin θ ^ 2) (n : ℕ) :
    normSq (P *ᵥ groverIterate (ketbra ψ ψ) P ^ n *ᵥ ψ) = sin ((2 * n + 1) * θ) ^ 2 := by
  obtain ⟨a, e, ha⟩ := amplitude_amplification hP hψ hθ n
  rw [e, normSq_smul, hθ, ← ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

/-! ## A random number of rounds (Boyer, Brassard, Høyer and Tapp) -/

theorem sum_sin_odd_sq (θ : ℝ) (m : ℕ) :
    4 * sin (2 * θ) * ∑ n ∈ range m, sin ((2 * n + 1) * θ) ^ 2 = 2 * m * sin (2 * θ) - sin (4 * m * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, sin_sq_eq_half_sub, show 4 * (m : ℝ) * θ = 2 * ((2 * m + 1) * θ) - 2 * θ by ring,
      show 4 * ((m + 1 : ℕ) : ℝ) * θ = 2 * ((2 * m + 1) * θ) + 2 * θ by push_cast; ring, sin_sub, sin_add]
    push_cast; ring

/-- If `m ≥ 1 / sin θ`, then a uniform number of rounds below `m` succeeds with probability at least 1/4. -/
theorem le_sum_sin_odd_sq {m : ℕ} (hθ : θ ≤ π / 2) (h₀ : 0 ≤ θ) (hm : 1 ≤ m * sin θ) :
    (m : ℝ) / 4 ≤ ∑ n ∈ range m, sin ((2 * n + 1) * θ) ^ 2 := by
  have m₀ : (0 : ℝ) ≤ m := m.cast_nonneg
  have sin_pos : 0 < sin θ := by by_contra h; nlinarith [not_lt.1 h]
  rcases hθ.eq_or_lt with rfl | hθ
  · have one (n : ℕ) : sin ((2 * n + 1) * (π / 2)) ^ 2 = 1 := by
      rw [show (2 * (n : ℝ) + 1) * (π / 2) = n * π + π / 2 by ring, sin_add_pi_div_two, ← sin_sq_add_cos_sq (n * π),
        sin_nat_mul_pi]
      ring
    simp only [one, sum_const, card_range, nsmul_eq_mul]; linarith
  have chord : 2 / π * (π / 2 - θ) ≤ cos θ := sin_pi_div_two_sub θ ▸ mul_le_sin (by linarith) (by linarith)
  have cos_pos : 0 < cos θ := (mul_pos (div_pos two_pos pi_pos) (sub_pos.2 hθ)).trans_le chord
  have pos : 0 < sin (2 * θ) := by rw [sin_two_mul]; positivity
  suffices sin (4 * m * θ) ≤ m * sin (2 * θ) from
    le_of_mul_le_mul_left (by linarith [sum_sin_odd_sq θ m]) pos
  rcases le_or_gt 1 (m * sin (2 * θ)) with large | small
  · exact (sin_le_one _).trans large
  -- Otherwise θ is so close to π/2 that the sine on the left is negative.
  have half : cos θ ≤ 1 / 2 := by rw [sin_two_mul] at small; nlinarith
  have near := chord.trans half
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at near
  have chord' : 2 / π * (π - 2 * θ) ≤ sin (2 * θ) := sin_pi_sub (2 * θ) ▸ mul_le_sin (by linarith) (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at chord'
  have : 0 ≤ sin (m * (2 * (π - 2 * θ))) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg m₀ (by linarith))
    (by linarith [mul_le_mul_of_nonneg_left chord' m₀, mul_le_mul_of_nonneg_right small.le pi_pos.le])
  rw [show 4 * (m : ℝ) * θ = -(m * (2 * (π - 2 * θ))) + m * (2 * π) by ring, sin_add_nat_mul_two_pi, sin_neg]
  linarith [mul_nonneg m₀ pos.le]

end Shared.Quantum
