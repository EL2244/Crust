import Lueck.Definitions.Approximation
import Shared.Algebra.Groups.Index
import Shared.LinearAlgebra.Rank

/-!
# The kernel of a matrix over a group algebra

The equations that describe the kernel, and the ordinary matrix of the induced map.
-/

noncomputable section

open Module

namespace Lueck

variable {k Γ I J : Type*} [Field k] [Group Γ]

theorem index_cast_pos (N : Subgroup Γ) [N.FiniteIndex] : (0 : ℝ) < N.index := Nat.cast_pos.2 Subgroup.index_pos

/-- The sum `∑ γ, x(γ) w(γ)`, for an element `x` of the group algebra and a function `w` on the group. -/
def pair (x : MonoidAlgebra k Γ) (w : Γ → k) : k := x.coeff.sum fun γ c => c * w γ

omit [Group Γ] in
theorem pair_eq_sum {x : MonoidAlgebra k Γ} {s : Finset Γ} (hs : x.coeff.support ⊆ s) (w : Γ → k) :
    pair x w = ∑ γ ∈ s, x.coeff γ * w γ :=
  Finsupp.sum_of_support_subset _ hs _ fun _ _ => zero_mul _

omit [Group Γ] in
@[simp] theorem pair_single (γ : Γ) (c : k) (w : Γ → k) : pair (.single γ c) w = c * w γ := by simp [pair]

@[simp] theorem pair_zero (w : Γ → k) : pair 0 w = 0 := by simp [pair]

@[simp] theorem pair_ite (c : Prop) [Decidable c] (x y : MonoidAlgebra k Γ) (w : Γ → k) :
    pair (if c then x else y) w = if c then pair x w else pair y w := by split_ifs <;> rfl

theorem pair_add (x y : MonoidAlgebra k Γ) (w : Γ → k) : pair (x + y) w = pair x w + pair y w :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

@[simp] theorem pair_neg (x : MonoidAlgebra k Γ) (w : Γ → k) : pair (-x) w = -pair x w :=
  eq_neg_of_add_eq_zero_left (by rw [← pair_add, neg_add_cancel, pair_zero])

variable (M : Matrix I J (MonoidAlgebra k Γ)) (N : Subgroup Γ) [N.Normal]

open Classical in
/-- The matrix over `k` of the map that `M` induces at `N`. -/
def matrixAt : Matrix (I × Γ ⧸ N) (J × Γ ⧸ N) k :=
  .of fun x y => pair (M x.1 y.1) fun γ => if x.2 * γ = y.2 then 1 else 0

variable [Fintype J]

/-- The kernel of `M` at `N`. -/
abbrev kernel : Submodule k (J → Γ ⧸ N → k) := LinearMap.ker (inducedMap M N)

variable {M N} in
theorem mem_kernel {f : J → Γ ⧸ N → k} : f ∈ kernel M N ↔ ∀ i g, ∑ j, pair (M i j) (fun γ => f j (g * γ)) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun _ => funext_iff

/-- Solutions lift to a further cover. -/
theorem nullity_mono {N' : Subgroup Γ} [N'.Normal] [N'.FiniteIndex] (le : N' ≤ N) : nullity M N ≤ nullity M N' := by
  let project := QuotientGroup.map N' N (.id Γ) le
  let lift : kernel M N →ₗ[k] kernel M N' :=
    { toFun f := ⟨fun j g => f.1 j (project g),
        mem_kernel.2 fun i => QuotientGroup.forall_mk.2 fun g => mem_kernel.1 f.2 i g⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := lift) fun f f' e =>
    Subtype.ext <| funext₂ fun j => QuotientGroup.forall_mk.2 fun g => congrFun₂ (congrArg Subtype.val e) j g

theorem normalizedNullity_nonneg : 0 ≤ normalizedNullity M N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem nonempty_of_normalizedNullity_pos (h : 0 < normalizedNullity M N) : Nonempty J :=
  not_isEmpty_iff.1 fun _ => by simp [normalizedNullity, nullity, finrank_zero_of_subsingleton] at h

variable [Fintype (Γ ⧸ N)]

theorem matrixAt_mulVec (f : J × Γ ⧸ N → k) (x : I × Γ ⧸ N) :
    (matrixAt M N).mulVec f x = ∑ j, pair (M x.1 j) fun γ => f (j, x.2 * γ) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixAt, Matrix.of_apply, pair, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans ?_
  simp

theorem rank_add_nullity : (matrixAt M N).rank + nullity M N = Fintype.card J * N.index := by
  let curry : LinearMap.ker (matrixAt M N).mulVecLin ≃ₗ[k] kernel M N :=
    { toFun f := ⟨fun j g => f.1 (j, g),
        mem_kernel.2 fun i g => (matrixAt_mulVec M N f.1 (i, g)).symm.trans (congrFun f.2 _)⟩
      invFun f := ⟨fun x => f.1 x.1 x.2, funext fun x => (matrixAt_mulVec M N _ x).trans (mem_kernel.1 f.2 _ _)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  rw [nullity, ← curry.finrank_eq, Matrix.rank_add_finrank_ker, Fintype.card_prod, Subgroup.index,
    Nat.card_eq_fintype_card]

end Lueck
