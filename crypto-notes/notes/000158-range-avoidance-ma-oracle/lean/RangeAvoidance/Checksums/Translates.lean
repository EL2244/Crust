import RangeAvoidance.Strings
import Shared.Probability.Fourier.Binary
import Shared.Probability.Concentration.Chebyshev

/-!
# A random translate is a fair sample

If all character sums over `S` are small, then the sum of any function over a random translate `a +ᵥ S` varies not
much more than its sum over a random set of the same size (Lemma 9.1).
-/

noncomputable section

namespace RangeAvoidance.Checksum

open Complexity Finset Pointwise

variable {h : ℕ} {κ : ℝ} {S : Finset (Str h)}

theorem sum_translate {M : Type} [AddCommMonoid M] (S : Finset (Str h)) (a : Str h) (ψ : Str h → M) :
    ∑ b ∈ a +ᵥ S, ψ b = ∑ s ∈ S, ψ (a + s) := sum_image (add_right_injective a).injOn

/-- The squares of the character sums over `S` are at most `κ` times what they would typically be for a random set. -/
def Pseudorandom (κ : ℝ) (S : Finset (Str h)) : Prop := ∀ y : Str h, y ≠ 0 → (∑ s ∈ S, bitSign (y ⬝ᵥ s)) ^ 2 ≤ κ * #S

theorem pseudorandom_univ (hκ : 0 ≤ κ) : Pseudorandom κ (univ : Finset (Str h)) := fun y hy => by
  rw [Cube.sum_bitSign_dotProduct, ite_eq_right hy, zero_pow two_ne_zero]
  positivity

theorem ex_sum_translate (S : Finset (Str h)) (ψ : Str h → ℝ) :
    (unif (Str h)).ex (fun a => ∑ b ∈ a +ᵥ S, ψ b) = #S / 2 ^ h * ∑ b, ψ b := by
  simp only [sum_translate]
  rw [Law.ex_sum, sum_congr rfl fun s _ => ex_unif_comp (law_add_right s) ψ, sum_const, nsmul_eq_mul,
    Cube.sum_eq_two_pow_mul_ex, Fintype.card_fin]
  field_simp

/-- **Lemma 9.1.** Summing over translates multiplies each Fourier coefficient by a character sum. -/
theorem Pseudorandom.variance_le (hS : Pseudorandom κ S) (hκ : 0 ≤ κ) (ψ : Str h → ℝ) :
    (unif (Str h)).variance (fun a => ∑ b ∈ a +ᵥ S, ψ b) ≤ κ * (#S / 2 ^ h * ∑ b, ψ b ^ 2) := by
  have coeff (y : Str h) : Cube.coeffAt (fun a => ∑ b ∈ a +ᵥ S, ψ b) y =
      (∑ s ∈ S, bitSign (y ⬝ᵥ s)) * Cube.coeffAt ψ y := by
    simp only [sum_translate]
    rw [Cube.coeffAt_sum S fun s a => ψ (a + s), sum_mul]
    exact sum_congr rfl fun s _ => Cube.coeffAt_comp_add ..
  rw [Law.variance_eq, ← Cube.parseval_coeffAt, ← Cube.coeffAt_zero, ← add_sum_erase _ _ (mem_univ 0), add_sub_cancel_left]
  calc _ ≤ ∑ y ∈ univ.erase 0, κ * #S * Cube.coeffAt ψ y ^ 2 := sum_le_sum fun y hy => by
        rw [coeff, mul_pow]
        exact mul_le_mul_of_nonneg_right (hS y (ne_of_mem_erase hy)) (sq_nonneg _)
    _ ≤ ∑ y, κ * #S * Cube.coeffAt ψ y ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by
      rw [← mul_sum, Cube.parseval_coeffAt, Cube.sum_eq_two_pow_mul_ex, Fintype.card_fin]
      field_simp

/-- The sum of `g` over the part `D'` of `D` is about what one expects of a sample of the density `ρ`. The error is at most
`δ` times the expected size of the sample, plus `δ μ`. -/
def Typical {X : Type} (δ μ ρ : ℝ) (D D' : Finset X) (g : X → ℝ) : Prop :=
  |∑ b ∈ D', g b - ρ * ∑ b ∈ D, g b| ≤ δ * (ρ * #D + μ)

/-- By Chebyshev's inequality, a random translate cuts a typical part out of any set. -/
theorem Pseudorandom.pr_not_typical {δ μ : ℝ} (hS : Pseudorandom κ S) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hμ : 0 < μ)
    (D : Finset (Str h)) {g : Str h → ℝ} (hg : ∀ b, |g b| ≤ 1) :
    (unif (Str h)).pr (fun a => ¬Typical δ μ (#S / 2 ^ h) D ((a +ᵥ S) ∩ D) g) ≤ κ / (δ ^ 2 * μ) := by
  let ψ (b : Str h) : ℝ := if b ∈ D then g b else 0
  have sums (T : Finset (Str h)) : ∑ b ∈ T, ψ b = ∑ b ∈ T ∩ D, g b := sum_ite_mem ..
  have squares : ∑ b, ψ b ^ 2 ≤ #D := calc
    _ ≤ ∑ b, if b ∈ D then (1 : ℝ) else 0 := sum_le_sum fun b _ => by
      have := abs_le.1 (hg b)
      dsimp only [ψ]
      split <;> nlinarith
    _ = _ := by simp
  have load : (0 : ℝ) ≤ #S / 2 ^ h * #D := by positivity
  have variance : (unif (Str h)).variance (fun a => ∑ b ∈ a +ᵥ S, ψ b) ≤ κ * (#S / 2 ^ h * #D) :=
    (hS.variance_le hκ ψ).trans (by gcongr)
  refine le_trans (Law.pr_mono _ fun a far => ?_)
    (le_trans ((unif (Str h)).chebyshev (X := fun a => ∑ b ∈ a +ᵥ S, ψ b) (t := δ * (#S / 2 ^ h * #D + μ))
      (by positivity)) ?_)
  · rw [ex_sum_translate, sums, sums, univ_inter]
    exact (not_le.1 far).le
  · generalize (#S / 2 ^ h * #D : ℝ) = l at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ κ * (l + μ) * (δ ^ 2 * (l + μ)) := by
          gcongr
          · exact variance.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)
          · linarith
      _ = _ := by ring

end RangeAvoidance.Checksum
