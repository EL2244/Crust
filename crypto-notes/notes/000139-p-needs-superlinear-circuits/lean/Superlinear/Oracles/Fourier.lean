import Superlinear.Oracles.Kernels
import Shared.Probability.Concentration.Jensen
import Shared.Probability.Fourier.Binary

/-! # Fourier analysis on any type of strings

Section 18 takes Fourier transforms of functions of arrays, of pairs of arrays, and so on. All of these are strings of
bits, so their characters are the signs of inner products. This file carries orthogonality and inversion over from the
Boolean cube, and draws two consequences: Parseval's identity, and the smoothing effect of shifts that fool all
characters. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {α β ι : Type} [Strings α] [Strings β]

/-- The sign of the inner product of two strings. -/
def character (x y : α) : ℝ := bitSign (bits x ⬝ᵥ bits y)

theorem character_comm (x y : α) : character x y = character y x := by
  rw [character, dotProduct_comm, character]

@[simp] theorem abs_character (x y : α) : |character x y| = 1 := abs_bitSign _

@[simp] theorem character_mul_self (x y : α) : character x y * character x y = 1 := bitSign_mul_self _

theorem character_add [AddCommGroup α] [LinearBits α] (x y z : α) :
    character x (y + z) = character x y * character x z := by
  have linear : bits (y + z) = bits y + bits z := funext fun j => LinearBits.bit_add j y z
  rw [character, linear, dotProduct_add, bitSign_add]
  rfl

theorem add_character [AddCommGroup α] [LinearBits α] (x y z : α) :
    character (x + y) z = character x z * character y z := by
  rw [character_comm, character_add, character_comm z, character_comm z]

/-- The bits may be named in any way `e`. -/
theorem character_eq_sum (α ι : Type) [Strings α] [Fintype ι] (e : ι ≃ Idx α) (x y : α) (f : ι → F2)
    (h : ∀ j, f j = bit (e j) x * bit (e j) y) : character x y = bitSign (∑ j, f j) := by
  rw [Fintype.sum_equiv e f (fun j => bits x j * bits y j) h, character, dotProduct]

/-- A character of an array is a product of characters of its entries. -/
theorem character_pi [Fintype ι] (x y : ι → α) : character x y = ∏ i, character (x i) (y i) := by
  rw [character_eq_sum (ι → α) (Σ _ : ι, Idx α) (Equiv.refl _) x y
    (fun j => bits (x j.1) j.2 * bits (y j.1) j.2) fun _ => rfl, Fintype.sum_sigma, bitSign_sum]
  simp only [character, dotProduct]

theorem character_pair (x y : α × β) : character x y = character x.1 y.1 * character x.2 y.2 := by
  rw [character_eq_sum (α × β) (Idx α ⊕ Idx β) (Equiv.refl _) x y
    (Sum.elim (fun j => bits x.1 j * bits y.1 j) fun j => bits x.2 j * bits y.2 j) (by rintro (_ | _) <;> rfl),
    Fintype.sum_sum_type, bitSign_add]
  simp only [character, dotProduct, Sum.elim_inl, Sum.elim_inr]

theorem character_word {w : ℕ} (x y : Word w) : character x y = bitSign (x ⬝ᵥ y) := by
  rw [character_pi, dotProduct, bitSign_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [character_eq_sum F2 Unit (Equiv.refl _) (x j) (y j) (fun _ => x j * y j) fun _ => rfl, Fintype.sum_unique]

/-- A character costs two gates for each bit. -/
theorem isSignedSum_character {γ : Type} [Bits γ] {f g : γ → α} {s t : ℕ} (hf : HasCirc f s) (hg : HasCirc g t) :
    IsSignedSum (fun x => character (f x) (g x)) (s + t + 2 * len α) :=
  .sign (card_idx (α := α) ▸ Circ.dotProduct (Circ.bits hf) (Circ.bits hg))

/-! ## Fourier series -/

variable [Fintype α]

/-- Characters are orthonormal. -/
theorem ex_character_mul (x y : α) : (unif α).ex (fun z => character x z * character y z) = 𝟙[x = y] := by
  classical
  have same : bits x - bits y = 0 ↔ x = y := sub_eq_zero.trans Faithful.inj.eq_iff
  simp only [character, ← bitSign_sub, ← sub_dotProduct]
  rw [ex_unif_comp (law_bijective (Strings.bijective (α := α))) fun v => bitSign ((bits x - bits y) ⬝ᵥ v),
    Cube.ex_bitSign_dotProduct, ← same, ind_eq_ite]

/-- The Fourier coefficient of `f` at `y`. -/
def coefficient (f : α → ℝ) (y : α) : ℝ := (unif α).ex fun x => f x * character y x

/-- It is the usual coefficient of `f` as a function of the bits. -/
theorem coefficient_comp_bits (g : (Idx α → F2) → ℝ) (y : α) : coefficient (g ∘ bits) y = Cube.coeffAt g (bits y) :=
  ex_unif_comp (law_bijective (Strings.bijective (α := α))) fun v => g v * bitSign (bits y ⬝ᵥ v)

/-- Fourier inversion. -/
theorem sum_coefficient_mul (f : α → ℝ) (x : α) : ∑ y, coefficient f y * character y x = f x := by
  classical
  obtain ⟨g, rfl⟩ := (Faithful.inj (α := α)).surjective_comp_right f
  simp only [coefficient_comp_bits]
  exact ((Strings.bijective (α := α)).sum_comp _).trans (Cube.sum_coeffAt_mul_bitSign g (bits x))

/-- The mean square of the Fourier series with the coefficients `c`. -/
theorem ex_sum_character_sq (c : α → ℝ) :
    (unif α).ex (fun x => (∑ y, c y * character y x) ^ 2) = ∑ y, c y ^ 2 := by
  have expand (x : α) :
      (∑ y, c y * character y x) ^ 2 = ∑ y, ∑ z, character y x * character z x * (c y * c z) := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  simp only [expand, Law.ex_sum, Law.ex_mul_const, ex_character_mul, sum_ind_eq']
  simp only [sq]

/-- Parseval's identity. -/
theorem parseval (f : α → ℝ) : ∑ y, coefficient f y ^ 2 = (unif α).ex fun x => f x ^ 2 := by
  simp only [← ex_sum_character_sq, sum_coefficient_mul]

/-- The transform of a product of functions of separate entries is the product of their transforms. -/
theorem coefficient_prod [Fintype ι] [Fintype (ι → α)] (f : ι → α → ℝ) (y : ι → α) :
    coefficient (fun x => ∏ i, f i (x i)) y = ∏ i, coefficient (f i) (y i) := by
  simp only [coefficient, character_pi, ← prod_mul_distrib]
  exact ex_unif_prod (Ω := fun _ : ι => α) fun i x => f i x * character (y i) x

/-- Let the signed measure `μ` give every character its uniform mean, up to `δ`. Then averaging a bounded function `g`
over shifts drawn from `μ` makes it constant up to `δ`, in the mean square. -/
theorem smoothing [AddCommGroup α] [LinearBits α] {μ g : α → ℝ} {δ : ℝ}
    (fools : ∀ ξ, |∑ Δ, μ Δ * character ξ Δ - (unif α).ex (character ξ)| ≤ δ) (bounded : ∀ x, |g x| ≤ 1) :
    (unif α).ex (fun x => (∑ Δ, μ Δ * g (x + Δ) - (unif α).ex g) ^ 2) ≤ δ ^ 2 := by
  -- The error has the Fourier coefficients of `g`, each multiplied by the error of `μ` at that character.
  have expand (x : α) : ∑ Δ, μ Δ * g (x + Δ) - (unif α).ex g =
      ∑ ξ, coefficient g ξ * (∑ Δ, μ Δ * character ξ Δ - (unif α).ex (character ξ)) * character ξ x := by
    have series (Δ : α) : g (x + Δ) = ∑ ξ, coefficient g ξ * character ξ x * character ξ Δ := by
      rw [← sum_coefficient_mul g]; simp only [character_add, mul_assoc]
    rw [← ex_unif_comp (law_add_left x) g]
    simp only [series, Law.ex_sum, Law.ex_const_mul, mul_sum, mul_sub, sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun ξ _ => sum_congr rfl fun Δ _ => by ring
    · exact sum_congr rfl fun ξ _ => mul_right_comm _ _ _
  simp only [expand]
  rw [ex_sum_character_sq]
  calc _ ≤ ∑ ξ, coefficient g ξ ^ 2 * δ ^ 2 := sum_le_sum fun ξ _ => by
        rw [mul_pow, ← sq_abs (_ - _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (fools ξ) 2) (sq_nonneg _)
    _ ≤ δ ^ 2 := by
      rw [← sum_mul, parseval]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (Law.ex_le_const _ fun x => (sq_le_one_iff_abs_le_one _).2 (bounded x))

/-! ## Two forms of Jensen's inequality -/

/-- The mean absolute value is at most the root of the mean square. -/
theorem ex_abs_le_of_sq {γ : Type} {μ : Law γ} {f : γ → ℝ} {δ : ℝ} (h : μ.ex (fun x => f x ^ 2) ≤ δ ^ 2)
    (δ0 : 0 ≤ δ) : μ.ex (fun x => |f x|) ≤ δ :=
  (μ.ex_abs_le_sqrt_ex_sq f).trans (Real.sqrt_le_iff.2 ⟨δ0, h⟩)

/-- A lower bound on a mean can be raised to the power `2 ^ y`. -/
theorem le_ex_pow {γ : Type} {μ : Law γ} {f : γ → ℝ} {m : ℕ} (h : 1 / 2 ^ m ≤ μ.ex f) :
    ∀ y : ℕ, 1 / 2 ^ (m * 2 ^ y) ≤ μ.ex fun x => f x ^ 2 ^ y
  | 0 => by simpa using h
  | y + 1 => by
    rw [pow_mul, ← one_div_pow]
    exact (pow_le_pow_left₀ (by positivity) h _).trans (μ.jensen_even_pow f (even_two.pow_of_ne_zero y.succ_ne_zero))

end Superlinear.Recursion
