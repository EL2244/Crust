import Shared.Probability.Fourier.Cube
import Shared.Algebra.Hamming

/-! # Fourier analysis on `F₂ⁿ`, with vectors as frequencies -/

noncomputable section

open Finset

namespace Cube

variable {ι κ : Type*} [Fintype ι]

/-- The positions at which a vector is 1. -/
def ones (y : ι → ZMod 2) : Finset ι := {i | y i = 1}

@[simp] theorem mem_ones {y : ι → ZMod 2} {i : ι} : i ∈ ones y ↔ y i = 1 := by simp [ones]
theorem card_ones (y : ι → ZMod 2) : (ones y).card = hammingNorm y :=
  congrArg card (filter_congr fun i _ => (by decide : ∀ b : ZMod 2, b = 1 ↔ b ≠ 0) (y i))
theorem ones_eq_empty {y : ι → ZMod 2} : ones y = ∅ ↔ y = 0 := by rw [← card_eq_zero, card_ones, hammingNorm_eq_zero]
theorem ones_bijective : Function.Bijective (ones : (ι → ZMod 2) → Finset ι) := by
  classical
  refine ⟨fun x y h => funext fun i => (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ ?_,
    fun S => ⟨fun i => if i ∈ S then 1 else 0, Finset.ext fun i => ?_⟩⟩
  · rw [← mem_ones, h, mem_ones]
  · by_cases h : i ∈ S <;> simp [h, (by decide : (0 : ZMod 2) ≠ 1)]
theorem sum_ones [DecidableEq ι] (c : Finset ι → ℝ) : ∑ y : ι → ZMod 2, c (ones y) = ∑ S, c S :=
  Fintype.sum_bijective _ ones_bijective _ _ fun _ => rfl
theorem dotProduct_eq_sum_ones (y x : ι → ZMod 2) : y ⬝ᵥ x = ∑ i ∈ ones y, x i := by
  rw [ones, sum_filter]
  exact sum_congr rfl fun i _ => (by decide : ∀ a b : ZMod 2, a * b = if a = 1 then b else 0) _ _
theorem bitSign_dotProduct (y x : ι → ZMod 2) : bitSign (y ⬝ᵥ x) = chi (ones y) x := by
  rw [dotProduct_eq_sum_ones, chi_eq_bitSign_sum]
theorem coeffAt_eq_coeff (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) : coeffAt f y = coeff f (ones y) := by
  simp only [coeffAt, coeff, bitSign_dotProduct]

@[simp] theorem coeffAt_zero (f : (ι → ZMod 2) → ℝ) : coeffAt f 0 = (unif (ι → ZMod 2)).ex f := by simp [coeffAt]
theorem coeffAt_add (f g : (ι → ZMod 2) → ℝ) (y) : coeffAt (fun x => f x + g x) y = coeffAt f y + coeffAt g y := by
  simp only [coeffAt_eq_coeff, coeff_add]
theorem coeffAt_sub (f g : (ι → ZMod 2) → ℝ) (y) : coeffAt (fun x => f x - g x) y = coeffAt f y - coeffAt g y := by
  simp only [coeffAt_eq_coeff, coeff_sub]
theorem coeffAt_const_mul (c : ℝ) (f : (ι → ZMod 2) → ℝ) (y) : coeffAt (fun x => c * f x) y = c * coeffAt f y := by
  simp only [coeffAt_eq_coeff, coeff_const_mul]
theorem coeffAt_sum (s : Finset κ) (f : κ → (ι → ZMod 2) → ℝ) (y) :
    coeffAt (fun x => ∑ k ∈ s, f k x) y = ∑ k ∈ s, coeffAt (f k) y := by simp only [coeffAt_eq_coeff, coeff_sum]
theorem coeffAt_ex (μ : Law κ) (f : κ → (ι → ZMod 2) → ℝ) (y) :
    coeffAt (fun x => μ.ex fun k => f k x) y = μ.ex fun k => coeffAt (f k) y := by simp only [coeffAt_eq_coeff, coeff_ex]
theorem abs_coeffAt_le (f : (ι → ZMod 2) → ℝ) (y) : |coeffAt f y| ≤ (unif (ι → ZMod 2)).ex fun x => |f x| :=
  coeffAt_eq_coeff f y ▸ abs_coeff_le f _
theorem coeffAt_comp_add (f : (ι → ZMod 2) → ℝ) (a y : ι → ZMod 2) :
    coeffAt (fun x => f (x + a)) y = bitSign (y ⬝ᵥ a) * coeffAt f y := by
  rw [coeffAt, coeffAt, ← ex_unif_comp (law_add_right a) fun x => f x * _, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun x => ?_
  rw [dotProduct_add, bitSign_add]
  rcases bitSign_eq_or (y ⬝ᵥ a) with h | h <;> rw [h] <;> ring
theorem coeffAt_bitSign_mul (f : (ι → ZMod 2) → ℝ) (z y : ι → ZMod 2) :
    coeffAt (fun x => bitSign (z ⬝ᵥ x) * f x) y = coeffAt f (z + y) :=
  Law.ex_congr _ fun x => by rw [add_dotProduct, bitSign_add]; ring
/-- The transform turns convolution into multiplication. -/
theorem coeffAt_convolution (f g : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    coeffAt (fun x => (unif (ι → ZMod 2)).ex fun a => f a * g (x + a)) y = coeffAt f y * coeffAt g y := by
  simp only [coeffAt_ex, coeffAt_const_mul, coeffAt_comp_add, ← mul_assoc, Law.ex_mul_const]
  rfl
theorem ex_bitSign_dotProduct (y : ι → ZMod 2) :
    ((unif (ι → ZMod 2)).ex fun x => bitSign (y ⬝ᵥ x)) = if y = 0 then 1 else 0 := by
  classical
  simp only [bitSign_dotProduct, ex_chi, ones_eq_empty]

/-- A character sums to zero over a subspace, unless it is trivial there. -/
theorem sum_bitSign_of_add_mem {C : Finset (ι → ZMod 2)} (hC : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (y : ι → ZMod 2) :
    ∑ c ∈ C, bitSign (y ⬝ᵥ c) = if ∀ c ∈ C, y ⬝ᵥ c = 0 then (C.card : ℝ) else 0 := by
  split_ifs with h
  · rw [sum_congr rfl fun c hc => congrArg bitSign (h c hc)]
    simp
  push Not at h
  obtain ⟨a, ha, ne⟩ := h
  have twice (c : ι → ZMod 2) : c + a + a = c := funext fun i => (by decide : ∀ u v : ZMod 2, u + v + v = u) _ _
  have shift : ∑ c ∈ C, bitSign (y ⬝ᵥ (c + a)) = ∑ c ∈ C, bitSign (y ⬝ᵥ c) :=
    sum_nbij' (· + a) (· + a) (fun c hc => hC c hc a ha) (fun c hc => hC c hc a ha) (fun c _ => twice c)
      (fun c _ => twice c) fun _ _ => rfl
  simp only [dotProduct_add, bitSign_add, (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ ne, bitSign_one, ← sum_mul] at shift
  linarith

variable [DecidableEq ι]

theorem sum_eq_two_pow_mul_ex (f : (ι → ZMod 2) → ℝ) : ∑ x, f x = 2 ^ Fintype.card ι * (unif (ι → ZMod 2)).ex f := by
  simpa using sum_eq_card_mul_ex_unif f
theorem sum_bitSign_dotProduct (y : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, bitSign (y ⬝ᵥ x) = if y = 0 then 2 ^ Fintype.card ι else 0 := by
  rw [sum_eq_two_pow_mul_ex, ex_bitSign_dotProduct, mul_ite, mul_one, mul_zero]
theorem sum_mul_bitSign (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    ∑ x, f x * bitSign (y ⬝ᵥ x) = 2 ^ Fintype.card ι * coeffAt f y := sum_eq_two_pow_mul_ex _
/-- Fourier inversion. -/
theorem sum_coeffAt_mul_bitSign (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ∑ y, coeffAt f y * bitSign (y ⬝ᵥ x) = f x := by
  simp only [coeffAt_eq_coeff, bitSign_dotProduct]
  rw [sum_ones fun S => coeff f S * chi S x, sum_coeff_mul_chi]
theorem coeffAt_sum_mul_bitSign (c : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) :
    coeffAt (fun x => ∑ y, c y * bitSign (y ⬝ᵥ x)) z = c z := by
  simp [coeffAt_eq_coeff, bitSign_dotProduct, coeff_sum, coeff_const_mul, coeff_chi, ones_bijective.1.eq_iff]
theorem ext_coeffAt {f g : (ι → ZMod 2) → ℝ} (h : ∀ y, coeffAt f y = coeffAt g y) : f = g :=
  funext fun x => by simp only [← sum_coeffAt_mul_bitSign f x, ← sum_coeffAt_mul_bitSign g x, h]
theorem plancherel_coeffAt (f g : (ι → ZMod 2) → ℝ) :
    ∑ y, coeffAt f y * coeffAt g y = (unif (ι → ZMod 2)).ex fun x => f x * g x := by
  simp only [coeffAt_eq_coeff]
  rw [sum_ones fun S => coeff f S * coeff g S, plancherel]
theorem parseval_coeffAt (f : (ι → ZMod 2) → ℝ) : ∑ y, coeffAt f y ^ 2 = (unif (ι → ZMod 2)).ex fun x => f x ^ 2 := by
  simp only [sq, plancherel_coeffAt]
/-- Parseval's identity for the Walsh–Hadamard transform, which is not normalized. -/
theorem parseval_sum (f : (ι → ZMod 2) → ℝ) :
    ∑ y : ι → ZMod 2, (∑ x, f x * bitSign (y ⬝ᵥ x)) ^ 2 = 2 ^ Fintype.card ι * ∑ x, f x ^ 2 := by
  simp only [sum_mul_bitSign, mul_pow, ← mul_sum, parseval_coeffAt]
  rw [sum_eq_two_pow_mul_ex, sq, mul_assoc]
theorem coeffAt_mul (f g : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    coeffAt (fun x => f x * g x) y = ∑ z, coeffAt f z * coeffAt g (z + y) := by
  simp only [← coeffAt_bitSign_mul, ← coeffAt_const_mul, ← coeffAt_sum, ← mul_assoc, ← sum_mul, sum_coeffAt_mul_bitSign]
/-- The correlation of `f` with a shift of `g`. -/
theorem ex_mul_comp_add (f g : (ι → ZMod 2) → ℝ) (a : ι → ZMod 2) :
    ((unif (ι → ZMod 2)).ex fun x => f x * g (x + a)) = ∑ y, coeffAt f y * coeffAt g y * bitSign (y ⬝ᵥ a) := by
  rw [← plancherel_coeffAt f fun x => g (x + a)]
  exact sum_congr rfl fun y _ => by rw [coeffAt_comp_add]; ring
/-- The identity behind the linearity test of Blum, Luby and Rubinfeld. -/
theorem ex_ex_mul_mul_comp_add (f g h : (ι → ZMod 2) → ℝ) :
    ((unif (ι → ZMod 2)).ex fun a => (unif (ι → ZMod 2)).ex fun x => f a * (g x * h (x + a))) =
      ∑ y, coeffAt f y * (coeffAt g y * coeffAt h y) := by
  simp only [Law.ex_const_mul, ex_mul_comp_add, mul_sum, Law.ex_sum]
  exact sum_congr rfl fun y _ => (Law.ex_congr _ fun a => by ring).trans (Law.ex_mul_const _ (fun a => f a * bitSign (y ⬝ᵥ a)) _)
/-- Few coefficients are large. -/
theorem card_large_coeffAt_mul_sq_le (f : (ι → ZMod 2) → ℝ) {θ : ℝ} (h : 0 ≤ θ) :
    #{y | θ ≤ |coeffAt f y|} * θ ^ 2 ≤ (unif (ι → ZMod 2)).ex fun x => f x ^ 2 := by
  rw [← parseval_coeffAt, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split_ifs with large
  exacts [(pow_le_pow_left₀ h large 2).trans_eq (sq_abs _), sq_nonneg _]
/-- Poisson summation, over a coset of a subspace `C`. -/
theorem poisson_summation {C : Finset (ι → ZMod 2)} (hC : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (f : (ι → ZMod 2) → ℝ)
    (a : ι → ZMod 2) :
    ∑ c ∈ C, f (a + c) = C.card * ∑ y with ∀ c ∈ C, y ⬝ᵥ c = 0, coeffAt f y * bitSign (y ⬝ᵥ a) := by
  conv_lhs => simp only [← sum_coeffAt_mul_bitSign f, dotProduct_add, bitSign_add, ← mul_assoc]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, sum_bitSign_of_add_mem hC]
  split_ifs <;> ring

end Cube
