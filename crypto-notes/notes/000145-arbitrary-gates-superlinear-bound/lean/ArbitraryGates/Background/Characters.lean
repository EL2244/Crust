import ArbitraryGates.Sums.Kernels
import Superlinear.Oracles.Fourier

/-! # Small bias and expander mixing

This is Fourier analysis on F₂ⁿ, for any type that is built from bits by pairs and arrays. As in note 000139's
project, `character x y` is the sign of the inner product of two strings, and `coefficient f y` is a Fourier
coefficient. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α Seed : Type} [Strings α] {δ : ℝ}

export Superlinear.Recursion (character character_comm abs_character character_add add_character character_pi
  character_pair ex_character_mul coefficient sum_coefficient_mul ex_sum_character_sq parseval)

theorem character_bit (x y : F2) : character x y = bitSign (x * y) := by
  rw [Recursion.character_eq_sum F2 Unit (Equiv.refl _) x y (fun _ => x * y) fun _ => rfl, Fintype.sum_unique]

/-- An inner product takes two gates for each bit. -/
theorem isSignedSum_character {γ : Type} [Bits γ] (f g : γ → α) (hf : HasCirc f 0 := by gates)
    (hg : HasCirc g 0 := by gates) : IsSignedSum (fun x => character (f x) (g x)) (2 * len α) :=
  (Recursion.isSignedSum_character hf hg).mono (by omega)

variable [AddCommGroup α] [LinearBits α]

@[simp] theorem zero_character (x : α) : character 0 x = 1 := by
  rw [character, show bits (0 : α) = 0 from funext bit_zero, zero_dotProduct, bitSign_zero]

/-- A nontrivial character has the mean zero. -/
theorem ex_character (ξ : α) : (unif α).ex (fun x => character ξ x) = 𝟙[ξ = 0] := by
  have := Fintype.ofFinite α
  simpa only [zero_character, mul_one] using ex_character_mul ξ 0

/-- At the value of a uniform seed, every nontrivial character has a mean of absolute value at most `δ`. -/
def SmallBias [Finite Seed] [Nonempty Seed] (generator : Seed → α) (δ : ℝ) : Prop :=
  ∀ ξ ≠ 0, |(unif Seed).ex fun seed => character ξ (generator seed)| ≤ δ

variable [Fintype α] {weight f g : α → ℝ}

/-- Up to `δ`, no character can tell these weights from the uniform distribution. The weights may be negative. -/
def Fools (weight : α → ℝ) (δ : ℝ) : Prop := ∀ ξ, |∑ Δ, weight Δ * character ξ Δ - 𝟙[ξ = 0]| ≤ δ

/-- Under a small bias, each character has almost the mean that it has at a uniform value. -/
theorem SmallBias.close [Finite Seed] [Nonempty Seed] {generator : Seed → α} (h : SmallBias generator δ)
    (nonneg : 0 ≤ δ) (ξ : α) : |(unif Seed).ex (fun seed => character ξ (generator seed)) - 𝟙[ξ = 0]| ≤ δ := by
  by_cases zero : ξ = 0
  · simpa [zero] using nonneg
  · simpa [zero] using h ξ zero

/-- Averaging over shifts with such weights makes any function nearly constant. -/
theorem Fools.smoothing (h : Fools weight δ) (g : α → ℝ) :
    (unif α).ex (fun x => (∑ Δ, weight Δ * g (x + Δ) - (unif α).ex g) ^ 2) ≤ δ ^ 2 * (unif α).ex fun x => g x ^ 2 := by
  -- Each Fourier coefficient of `g` is multiplied by the error of the weights at its character.
  have expand (x : α) : ∑ Δ, weight Δ * g (x + Δ) - (unif α).ex g =
      ∑ ξ, (∑ Δ, weight Δ * character ξ Δ - 𝟙[ξ = 0]) * coefficient g ξ * character ξ x := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, sum_ind_eq, sum_mul]
    congr 1
    · refine Eq.trans (sum_congr rfl fun Δ _ => ?_) sum_comm
      rw [← sum_coefficient_mul g, mul_sum]
      exact sum_congr rfl fun ξ _ => by rw [character_add]; ring
    · simp [coefficient]
  simp only [expand]
  rw [ex_sum_character_sq, ← parseval, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [mul_pow, ← sq_abs (_ - _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h ξ) 2) (sq_nonneg _)

/-- **The expander mixing lemma.** A uniform point and its shift are almost independent. -/
theorem Fools.mixing (h : Fools weight δ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |(unif α).ex (fun x => f x * ∑ Δ, weight Δ * g (x + Δ)) - (unif α).ex f * (unif α).ex g| ≤ δ := by
  have square {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) : (unif α).ex (fun x => f x ^ 2) ≤ 1 :=
    Law.ex_le_const _ fun x => (sq_le_one_iff_abs_le_one _).2 (hf x)
  have smooth := (h.smoothing g).trans (mul_le_of_le_one_right (sq_nonneg _) (square hg))
  -- The rest is the Cauchy-Schwarz inequality.
  rw [← Law.ex_mul_const, ← Law.ex_sub]
  simp only [← mul_sub]
  refine abs_le_of_sq_le_sq ((Law.ex_mul_sq_le _ _ _).trans ?_) ((abs_nonneg _).trans (h 0))
  exact (mul_le_of_le_one_left (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (square hf)).trans smooth

end ArbitraryGates
