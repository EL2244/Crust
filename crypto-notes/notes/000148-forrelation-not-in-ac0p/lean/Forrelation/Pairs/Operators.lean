import Forrelation.Background.Subcubes

/-!
# The operators that fix a variable

A point `T` of the cube stands for the monomial that is the product of the variables with `T i = true`. A *quantity* gives a
number to each set of monomials; the main example is the rank of the submatrix on that set. The *states* of the paper are the
subcubes of monomials. To delete `i` is to keep the monomials without `i`, and to contract `i` is to keep those with `i`. A
contracted variable still counts towards the degree, so the operator `X` does not have to lower the bound on the degree.
-/

noncomputable section
namespace Forrelation
open Finset

variable {ι : Type}

/-- A function of sets of monomials. -/
abbrev Quantity (ι : Type) : Type := Set (ι → Bool) → ℝ

open Classical in
/-- The quantity that counts the one monomial `T`. -/
def countOne (T : ι → Bool) : Quantity ι := fun S => if T ∈ S then 1 else 0

/-- A linear operator on quantities. -/
abbrev Operator (ι : Type) : Type := Quantity ι →ₗ[ℝ] Quantity ι

/-- `Rᵢ` deletes the variable `i`. -/
def opR (i : ι) : Operator ι := LinearMap.funLeft ℝ ℝ (· ∩ half i false)

/-- `Xᵢ` contracts the variable `i`. -/
def opX (i : ι) : Operator ι := LinearMap.funLeft ℝ ℝ (· ∩ half i true)

/-- `Yᵢ = 1 - Rᵢ`. -/
def opY (i : ι) : Operator ι := LinearMap.id - opR i

/-- `Zᵢ = 1 - Rᵢ - Xᵢ` is the loss from fixing the variable `i`. -/
def opZ (i : ι) : Operator ι := opY i - opX i

variable (i : ι) (h : Quantity ι) (S : Set (ι → Bool))

theorem opX_apply : opX i h S = h (S ∩ half i true) := rfl
theorem opY_apply : opY i h S = h S - h (S ∩ half i false) := rfl
theorem opZ_apply : opZ i h S = h S - h (S ∩ half i false) - h (S ∩ half i true) := rfl

variable [Fintype ι] (g : ι → ℕ) (u : ℕ) (O : ι → Operator ι)

theorem countOne_subcube (T : ι → Bool) (ρ : Complexity.Restriction ι) :
    countOne T (subcube ρ) = ∏ i, if ρ i ≠ some (!T i) then 1 else 0 := by
  rw [prod_boole]
  simp [countOne, mem_subcube]

/-- The degree of a monomial, if the variable `i` has the weight `g i`. -/
def degree (T : ι → Bool) : ℕ := ∑ i with T i = true, g i

theorem degree_mono {T T' : ι → Bool} (h : T ≤ T') : degree g T ≤ degree g T' :=
  sum_le_sum_of_subset (monotone_filter_right _ fun i _ => h i)

/-- The operator `u - O`, where `O = ∑ gᵢ Oᵢ`. For `O = X` and `O = Y` it counts empty slots. -/
def slack : Operator ι := (u : ℝ) • LinearMap.id - ∑ i, (g i : ℝ) • O i

theorem slack_apply : slack g u O h S = u * h S - ∑ i, g i * O i h S := by simp [slack]

theorem slack_slack : slack g u O (slack g u O h) S =
    ∑ i, g i * ∑ j, g j * O i (O j h) S - 2 * u * ∑ i, g i * O i h S + u ^ 2 * h S := by
  have inner (i : ι) : O i (slack g u O h) S = u * O i h S - ∑ j, g j * O i (O j h) S := by simp [slack]
  simp only [slack_apply, inner, mul_sub, sum_sub_distrib, mul_left_comm _ (u : ℝ), ← mul_sum]
  ring

end Forrelation
