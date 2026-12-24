import AnyHardCode.Calculus.Literals
import Shared.Complexity.PermGroups

/-! # Drawing masks from any group of permutations

To draw from a subgroup, draw any permutation and divide it by the canonical member of its coset. So every subgroup that the
parties can compute can serve them as a group of masks. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv PermGroups
open scoped Pointwise

theorem draw_eq_law {V : Type} [Coded V] [Fintype V] [DecidableEq V] (K : Subgroup (Perm V)) :
    Masking.draw K = law fun g : Perm V => (pick (g • (K : Set (Perm V))))⁻¹ * g := by
  let quotient (g : Perm V) : K := ⟨(pick (g • (K : Set (Perm V))))⁻¹ * g, by
    simpa using K.inv_mem (mem_smul_iff.1 (pick_mem (Set.Nonempty.smul_set (a := g) ⟨1, K.one_mem⟩)))⟩
  have shift (g : Perm V) (k : K) : quotient (g * k) = quotient g * k := by
    ext1
    simp [quotient, mul_smul, mul_assoc]
  have uniform : law quotient = unif K := law_eq_unif_of_symm fun k k' => ⟨.mulRight (k'⁻¹ * k : K), fun g => by
    rw [coe_mulRight, shift, ← mul_assoc, mul_eq_right, mul_inv_eq_one]⟩
  exact congrArg (Law.map · Subtype.val) uniform.symm

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]

@[ptime] theorem efficient_masks [∀ a, DecidableEq (V a)] {K : ∀ a, Subgroup (Perm (V a))} (hK : PTime e K) :
    Masking.Efficient e K :=
  ⟨(Cryptography.PApprox.law (.perm_of_listed hK.coeSubgroup.points) (by polytime)).congr fun a => draw_eq_law (K a)⟩

end AnyHardCode.Advice
