import MappingClasses.Groups.Induced
import MappingClasses.Sanity.Group

/-!
# The action on homology

On a surface with one vertex, a basis of the fundamental group is a basis of homology, whether the surface is closed or
not. So the mapping class group acts by integer matrices.
-/

noncomputable section

namespace MappingClasses

open Equiv Matrix

namespace Sanity

variable {α : Type} [DecidableEq α] {W : List (α × Bool)}

/-- The sum of the exponents of the generator `i` in `w`. -/
def exponents (w : FreeGroup α) (i : α) : ℤ :=
  (FreeGroup.lift (fun j => Multiplicative.ofAdd (if i = j then 1 else 0 : ℤ)) w).toAdd

/-- The matrix by which an endomorphism acts on homology. -/
def onHomology (ψ : FreeGroup α →* FreeGroup α) : Matrix α α ℤ := .of fun i j => exponents (ψ (.of j)) i

variable [Fintype α]

theorem toAdd_eq_dotProduct (χ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    (χ w).toAdd = (fun i => (χ (.of i)).toAdd) ⬝ᵥ exponents w := by
  induction w using FreeGroup.induction_on with
  | one | of i | inv_of i => simp [exponents, dotProduct]
  | mul u v hu hv => simp [hu, hv, exponents, dotProduct, mul_add, Finset.sum_add_distrib]

theorem exponents_apply (ψ : FreeGroup α →* FreeGroup α) (w : FreeGroup α) :
    exponents (ψ w) = onHomology ψ *ᵥ exponents w :=
  funext fun _ => toAdd_eq_dotProduct ((FreeGroup.lift _).comp ψ) w

/-- The matrix depends only on the mapping class, and gives a representation of the mapping class group. -/
theorem exists_representation (hW : IsBoundaryWord W) (M : Marking W) {closed : Bool} (h) :
    ∃ ρ : Surface.Mod ⟨M.T, closed, h⟩ →* Matrix α α ℤ,
      ∀ {φ ψ} (acts : M.Induces φ ψ), ρ (Surface.classOf _ acts.isLift) = onHomology ψ := by
  let S : Surface := ⟨M.T, closed, h⟩
  choose ψ acts using fun φ : S.maps => M.exists_action φ.2
  have unique (φ : S.maps) {ψ'} (acts' : M.Induces φ ψ') : ψ φ = ψ' :=
    MonoidHom.ext fun w => M.iso.injective (Subtype.ext (by rw [← acts'.conj, (acts φ).conj]))
  have trivial (φ : S.maps) (isotopic : S.Isotopic φ 1) : onHomology (ψ φ) = 1 := Matrix.ext fun i j => by
    let χ := FreeGroup.lift fun j => Multiplicative.ofAdd (if i = j then 1 else 0 : ℤ)
    obtain ⟨δ, mem, inner⟩ := isotopic
    obtain ⟨u, rfl⟩ := M.exists_word mem
    have one := M.eq_one_of_contractible hW χ (w := ψ φ (.of j) * (u * .of j * u⁻¹)⁻¹) h
      (by simpa [← (acts φ).conj] using inner _ (M.iso (.of j)).2)
    rw [map_mul, map_inv, mul_inv_eq_one] at one
    simpa [χ, onHomology, exponents, Matrix.one_apply] using congrArg Multiplicative.toAdd one
  let ρ : S.maps →* Matrix α α ℤ :=
    { toFun φ := onHomology (ψ φ)
      map_one' := trivial 1 S.trivialMaps.one_mem
      map_mul' φ φ' := by
        rw [unique (φ * φ') ((acts φ).mul (acts φ'))]
        exact Matrix.ext fun i j => congrFun (exponents_apply (ψ φ) _) i }
  exact ⟨QuotientGroup.lift _ ρ trivial, fun acts' => congrArg onHomology (unique ⟨_, acts'.isLift⟩ acts')⟩

end Sanity

end MappingClasses
