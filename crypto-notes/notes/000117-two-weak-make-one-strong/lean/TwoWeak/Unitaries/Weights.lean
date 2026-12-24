import TwoWeak.Unitaries.Derivatives

/-!
# Weights

Multiply each column of `U` by a phase. Then a monomial is multiplied by a product of powers of these phases, and the list of
exponents is its *weight*. Grouping the monomials of a polynomial by weight gives its Fourier series on the diagonal torus.
-/

noncomputable section
namespace TwoWeak.Poincare
open Matrix Shared.Quantum
variable {ι α : Type} [Fintype ι] {w v : ι → ℤ}

/-! ## The torus and its characters -/

/-- A phase for each column. -/
abbrev Torus (ι : Type) : Type := ι → Circle

def character (w : ι → ℤ) (t : Torus ι) : ℂ := ∏ a, (t a : ℂ) ^ w a

theorem norm_character (w : ι → ℤ) (t : Torus ι) : ‖character w t‖ = 1 := by simp [character, Circle.norm_coe]

theorem character_zero (t : Torus ι) : character 0 t = 1 := by simp [character]

theorem character_add (t : Torus ι) : character (w + v) t = character w t * character v t := by
  simp [character, zpow_add₀, Finset.prod_mul_distrib]

theorem character_neg (t : Torus ι) : character (-w) t = star (character w t) := by simp [character, ← Circle.coe_inv_eq_conj]

variable [DecidableEq ι]

theorem character_single (a : ι) (t : Torus ι) : character (Pi.single a 1) t = t a := by simp [character, Pi.single_apply]

theorem exists_character_eq_neg_one (nonzero : w ≠ 0) : ∃ t, character w t = -1 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 nonzero
  refine ⟨Pi.mulSingle a (Circle.exp (Real.pi / w a)), (Fintype.prod_eq_single a fun b ne => by simp [ne]).trans ?_⟩
  rw [Pi.mulSingle_eq_same, ← Circle.coe_zpow, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha)]
  exact Complex.exp_pi_mul_I

/-- The diagonal matrix of the phases. -/
def Torus.unitary (t : Torus ι) : unitaryGroup ι ℂ :=
  ⟨diagonal fun a => t a, by simp [mem_unitaryGroup_iff', star_eq_conjTranspose, Complex.conj_mul', Circle.norm_coe]⟩

/-! ## Functions of one weight -/

theorem diagonal_mul_single (d : ι → ℂ) (a b : ι) : diagonal d * single a b (1 : ℂ) = d a • single a b 1 := by
  ext i j
  by_cases same : a = i <;> simp [single_apply, same]

def HasWeight (w : ι → ℤ) (f : unitaryGroup ι ℂ → ℂ) : Prop := ∀ U (t : Torus ι), f (U * t.unitary) = character w t * f U

variable {f g : unitaryGroup ι ℂ → ℂ} {f' g' : Op ι → unitaryGroup ι ℂ → ℂ}

namespace HasWeight

/-- A linear form in column number `a`. -/
theorem column (ℓ : Op ι →ₗ[ℂ] ℂ) (a b : ι) : HasWeight (Pi.single a 1) fun U => ℓ (U.1 * single a b 1) := fun U t => by
  change ℓ (U.1 * diagonal (fun a => (t a : ℂ)) * single a b 1) = _
  rw [Matrix.mul_assoc, diagonal_mul_single, Matrix.mul_smul, map_smul, character_single, smul_eq_mul]

theorem zero : HasWeight w fun _ => 0 := fun _ _ => (mul_zero _).symm

theorem conj (h : HasWeight w f) : HasWeight (-w) fun U => star (f U) := fun U t => by simp only [h U t, character_neg, star_mul']

theorem add (h : HasWeight w f) (h' : HasWeight w g) : HasWeight w fun U => f U + g U := fun U t => by
  simp only [h U t, h' U t, mul_add]

theorem mul (h : HasWeight w f) (h' : HasWeight v g) : HasWeight (w + v) fun U => f U * g U := fun U t => by
  simp only [h U t, h' U t, character_add]
  ring

theorem sum {s : Finset α} {f : α → unitaryGroup ι ℂ → ℂ} (h : ∀ j ∈ s, HasWeight w (f j)) :
    HasWeight w fun U => ∑ j ∈ s, f j U :=
  fun U t => (Finset.sum_congr rfl fun j hj => h j hj U t).trans (Finset.mul_sum ..).symm

theorem cast (h : HasWeight w f) (same : w = v) : HasWeight v f := same ▸ h

end HasWeight

/-- A polynomial of weight `w`, with what this says about its derivatives. -/
structure IsHomogeneous (w : ι → ℤ) (f : unitaryGroup ι ℂ → ℂ) (f' : Op ι → unitaryGroup ι ℂ → ℂ) : Prop where
  derivative : HasDerivative f f'
  weight : HasWeight w f
  /-- Differentiating along a matrix unit replaces a factor from column `b` by one from column `a`. -/
  shift : ∀ a b, HasWeight (w + (Pi.single a 1 - Pi.single b 1)) (f' (single a b 1))
  /-- Euler's identity for homogeneous functions. -/
  euler : ∀ d U, f' (diagonal d) U = (∑ a, w a * d a) * f U

namespace IsHomogeneous

theorem const (c : ℂ) : IsHomogeneous (0 : ι → ℤ) (fun _ => c) fun _ _ => 0 :=
  ⟨.const c, fun _ t => by rw [character_zero, one_mul], fun _ _ => .zero, by simp⟩

theorem column (ℓ : Op ι →ₗ[ℂ] ℂ) (c : ι) :
    IsHomogeneous (Pi.single c 1) (fun U => ℓ (U.1 * single c c 1)) fun X U => ℓ (U.1 * X * single c c 1) where
  derivative := .linear_mul ℓ _
  weight := .column ℓ c c
  shift a b := by
    obtain rfl | ne := eq_or_ne b c
    · simpa [Matrix.mul_assoc] using HasWeight.column ℓ a b
    · simpa [Matrix.mul_assoc, ne] using HasWeight.zero
  euler d U := by
    rw [Matrix.mul_assoc, diagonal_mul_single, Matrix.mul_smul, map_smul]
    simp [Pi.single_apply]

theorem conj (h : IsHomogeneous w f f') : IsHomogeneous (-w) (fun U => star (f U)) fun X U => -star (f' Xᴴ U) where
  derivative := h.derivative.conj
  weight := h.weight.conj
  shift a b := by
    simpa using ((const (-1)).weight.mul (h.shift b a).conj).cast (v := -w + (Pi.single a 1 - Pi.single b 1)) (by abel)
  euler d U := by simp [h.euler]

theorem mul (h : IsHomogeneous w f f') (h' : IsHomogeneous v g g') :
    IsHomogeneous (w + v) (fun U => f U * g U) fun X U => f' X U * g U + f U * g' X U where
  derivative := h.derivative.mul h'.derivative
  weight := h.weight.mul h'.weight
  shift a b :=
    (((h.shift a b).mul h'.weight).cast (add_right_comm ..)).add ((h.weight.mul (h'.shift a b)).cast (add_assoc ..).symm)
  euler d U := by
    simp only [h.euler, h'.euler, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ring

theorem sum {s : Finset α} {f : α → unitaryGroup ι ℂ → ℂ} {f' : α → Op ι → unitaryGroup ι ℂ → ℂ}
    (h : ∀ j ∈ s, IsHomogeneous w (f j) (f' j)) : IsHomogeneous w (fun U => ∑ j ∈ s, f j U) fun X U => ∑ j ∈ s, f' j X U where
  derivative := .sum s fun j hj => (h j hj).derivative
  weight := .sum fun j hj => (h j hj).weight
  shift a b := .sum fun j hj => (h j hj).shift a b
  euler d U := (Finset.sum_congr rfl fun j hj => (h j hj).euler d U).trans (Finset.mul_sum ..).symm

end IsHomogeneous

/-! ## Splitting a polynomial by weight -/

/-- Multiplying out a polynomial gives a sum of homogeneous terms. -/
theorem HasDerivative.exists_terms (h : HasDerivative f f') :
    ∃ (J : Type) (_ : Fintype J) (w : J → ι → ℤ) (g : J → unitaryGroup ι ℂ → ℂ) (g' : J → Op ι → unitaryGroup ι ℂ → ℂ),
      (∀ j, IsHomogeneous (w j) (g j) (g' j)) ∧ (∀ U, f U = ∑ j, g j U) ∧ ∀ X U, f' X U = ∑ j, g' j X U := by
  induction h with
  | const c => exact ⟨Unit, inferInstance, _, _, _, fun _ => .const c, by simp, by simp⟩
  | linear ℓ =>
    have columns (M : Op ι) : ℓ M = ∑ c, ℓ (M * single c c 1) := by rw [← map_sum, ← Finset.mul_sum, sum_single_one, mul_one]
    exact ⟨ι, inferInstance, _, _, _, IsHomogeneous.column ℓ, fun _ => columns _, fun _ _ => columns _⟩
  | conj _ ih =>
    obtain ⟨J, _, _, _, _, each, sum, sum'⟩ := ih
    exact ⟨J, inferInstance, _, _, _, fun j => (each j).conj, by simp [sum], by simp [sum']⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨J, _, w, f, f', left, hf, hf'⟩, K, _, v, g, g', right, hg, hg'⟩ := And.intro ih ih'
    exact ⟨J ⊕ K, inferInstance, Sum.elim w v, Sum.elim f g, Sum.elim f' g', Sum.rec left right,
      by simp [hf, hg], by simp [hf', hg']⟩
  | mul _ _ ih ih' =>
    obtain ⟨⟨J, _, _, _, _, left, hf, hf'⟩, K, _, _, _, _, right, hg, hg'⟩ := And.intro ih ih'
    refine ⟨J × K, inferInstance, _, _, _, fun p => (left p.1).mul (right p.2), fun _ => ?_, fun _ _ => ?_⟩ <;>
      simp only [hf, hg, hf', hg', Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- A polynomial is a sum of homogeneous parts with different weights. -/
theorem HasDerivative.exists_parts (h : HasDerivative f f') :
    ∃ (s : Finset (ι → ℤ)) (g : (ι → ℤ) → unitaryGroup ι ℂ → ℂ) (g' : (ι → ℤ) → Op ι → unitaryGroup ι ℂ → ℂ),
      (∀ w, IsHomogeneous w (g w) (g' w)) ∧ f = (fun U => ∑ w ∈ s, g w U) ∧ f' = fun X U => ∑ w ∈ s, g' w X U := by
  obtain ⟨J, _, w, g, g', each, sum, sum'⟩ := h.exists_terms
  have group (F : J → ℂ) : ∑ j, F j = ∑ v ∈ Finset.univ.image w, ∑ j with w j = v, F j :=
    (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem w) F).symm
  exact ⟨Finset.univ.image w, _, _, fun v => IsHomogeneous.sum (s := {j | w j = v}) (f := g) (f' := g') fun j hj =>
    (Finset.mem_filter.1 hj).2 ▸ each j, funext fun U => (sum U).trans (group _), funext₂ fun X U => (sum' X U).trans (group _)⟩

end TwoWeak.Poincare
