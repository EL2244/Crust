import AddingPhases.Reduction.Decoders
import Shared.Probability.Fourier.Binary
import Shared.Probability.Fourier.ComplexMean

/-!
# Reading all parities at once

The amplitudes after the Hadamard gates are Fourier coefficients. A phase that has turned by `Θ`, one way where `⟨x, e⟩` is even
and the other way where it is odd, gives the outcome `e` the amplitude `i sin Θ`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Finset Cube

variable {n : ℕ} {f : Str n → ℂ} {e y : Str n}

theorem norm_amplitude_sq (f : Str n → ℂ) (y : Str n) :
    ‖amplitude f y‖ ^ 2 = coeffAt (fun x => (f x).re) y ^ 2 + coeffAt (fun x => (f x).im) y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [amplitude, coeffAt, Law.re_cex, Law.im_cex, sq, dotProduct_comm y, mul_comm]

/-- Parseval's identity. -/
theorem sum_norm_amplitude_sq (f : Str n → ℂ) : ∑ y, ‖amplitude f y‖ ^ 2 = (unif (Str n)).ex fun x => ‖f x‖ ^ 2 := by
  simp only [norm_amplitude_sq, sum_add_distrib, parseval_coeffAt, ← Law.ex_add]
  exact Law.ex_congr _ fun x => by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem mass_readOut (hf : ∀ x, ‖f x‖ ≤ 1) (hy : y ≠ 0) : (readOut f).mass y = ‖amplitude f y‖ ^ 2 := by
  have total : ∑ y, ‖amplitude f y‖ ^ 2 ≤ 1 :=
    (sum_norm_amplitude_sq f).trans_le (Law.ex_le_const _ fun x => pow_le_one₀ (norm_nonneg _) (hf x))
  have exists_law : ∃ μ : Law (Str n), ∀ y ≠ 0, μ.mass y = ‖amplitude f y‖ ^ 2 :=
    ⟨.ofMass (fun y => ‖amplitude f y‖ ^ 2 + if y = 0 then 1 - ∑ y, ‖amplitude f y‖ ^ 2 else 0)
      (fun y => add_nonneg (sq_nonneg _) (by split_ifs <;> linarith)) (by simp [sum_add_distrib]),
      fun y hy => by rw [Law.mass_ofMass, ite_eq_right hy, add_zero]⟩
  rw [readOut, dite_eq_left exists_law]
  exact exists_law.choose_spec y hy

theorem cex_amplitude {α : Type} (μ : Law α) (f : α → Str n → ℂ) (y : Str n) :
    (μ.cex fun a => amplitude (f a) y) = amplitude (fun x => μ.cex (f · x)) y := by
  simp only [amplitude, Law.cex_comm μ, Law.cex_const_mul]

theorem norm_amplitude_sub_le (f g : Str n → ℂ) (y : Str n) :
    ‖amplitude f y - amplitude g y‖ ≤ (unif (Str n)).ex fun x => ‖f x - g x‖ := by
  rw [amplitude, amplitude, ← Law.cex_sub]
  exact (Law.norm_cex_le _ _).trans_eq (by simp [← mul_sub, abs_bitSign])

/-- The algorithm of Bernstein and Vazirani, with a turn by `±Θ` in place of a sign. -/
theorem amplitude_of_turn (he : e ≠ 0) (Θ : ℝ) :
    amplitude (fun x => Complex.exp ((bitSign (x ⬝ᵥ e) * Θ : ℝ) * Complex.I)) e = Real.sin Θ * Complex.I := by
  have pointwise (b : F2) : bitSign b * Complex.exp ((bitSign b * Θ : ℝ) * Complex.I) =
      bitSign b * Complex.cos Θ + Real.sin Θ * Complex.I := by
    rw [Complex.exp_mul_I]
    rcases bitSign_eq_or b with h | h <;> simp [h, add_comm]
  have balanced : ((unif (Str n)).ex fun x => bitSign (x ⬝ᵥ e)) = 0 := by
    simp only [← dotProduct_comm e, ex_bitSign_dotProduct, ite_eq_right he]
  simp only [amplitude, pointwise, Law.cex_add, Law.cex_mul_const, Law.cex_const, Law.cex_ofReal, balanced]
  simp

end AddingPhases
