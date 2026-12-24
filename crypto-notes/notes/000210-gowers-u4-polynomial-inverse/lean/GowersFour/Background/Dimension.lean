import Shared.LinearAlgebra.Rank
/-!
# Dimension as information (Section 7.1)

The dimension of a sum of subspaces obeys Shannon's inequalities, just as the entropy of a tuple of random variables
does. Dimensions and ranks are real numbers here, since they will be averaged.
-/

noncomputable section

open Module

namespace GowersFour

/-- Proves that one sum or intersection of subspaces lies in another, by comparing their terms. -/
syntax "inclusion" : tactic

macro_rules | `(tactic| inclusion) => `(tactic| with_reducible_and_instances first
  | exact le_rfl
  | assumption
  | (apply sup_le <;> inclusion)
  | (apply le_sup_of_le_left; inclusion)
  | (apply le_sup_of_le_right; inclusion)
  | (apply inf_le_of_left_le; inclusion)
  | (apply inf_le_of_right_le; inclusion))

variable {F X Y : Type} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- The dimension of a subspace. -/
def dim (A : Submodule F X) : ℝ := finrank F A

/-- The codimension of a subspace. -/
def codim (A : Submodule F X) : ℝ := finrank F X - dim A

/-- The rank of a linear map. -/
def rank (f : X →ₗ[F] Y) : ℝ := dim (LinearMap.range f)

/-- `dim (A | K)`, the dimension of `A` modulo `K`. -/
def condDim (A K : Submodule F X) : ℝ := dim (A ⊔ K) - dim K

/-- `I(A ; B | K)`, the dimension in which `A` and `B` overlap modulo `K`. -/
def overlap (A B K : Submodule F X) : ℝ := condDim A K - condDim A (B ⊔ K)

/-- A linear relation contains a linear map with the same domain. All the maps that the paper chooses come from here. -/
theorem exists_linear_selection (H : Submodule F (X × Y)) : ∃ N : X →ₗ[F] Y, ∀ x y, (x, y) ∈ H → (x, N x) ∈ H := by
  let first := LinearMap.fst F X Y ∘ₗ H.subtype
  obtain ⟨lift, hlift⟩ := first.rangeRestrict.exists_rightInverse_of_surjective first.range_rangeRestrict
  obtain ⟨N, hN⟩ := LinearMap.exists_extend (LinearMap.snd F X Y ∘ₗ H.subtype ∘ₗ lift)
  refine ⟨N, fun x y h => ?_⟩
  let x' : LinearMap.range first := ⟨x, ⟨(x, y), h⟩, rfl⟩
  have : (x, N x) = (lift x').1 :=
    Prod.ext (congrArg Subtype.val (LinearMap.congr_fun hlift x')).symm (LinearMap.congr_fun hN x')
  exact this ▸ (lift x').2

theorem exists_projection (V : Submodule F X) : ∃ π : X →ₗ[F] X, LinearMap.IsProj V π := by
  obtain ⟨π, h⟩ := LinearMap.exists_extend (LinearMap.id : V →ₗ[F] V)
  exact ⟨V.subtype ∘ₗ π, fun x => (π x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)⟩

theorem dim_nonneg (A : Submodule F X) : 0 ≤ dim A := Nat.cast_nonneg _

@[simp] theorem dim_bot : dim (⊥ : Submodule F X) = 0 := by simp [dim]

@[simp] theorem condDim_bot (A : Submodule F X) : condDim A ⊥ = dim A := by rw [condDim, sup_bot_eq, dim_bot, sub_zero]

variable [FiniteDimensional F X]

theorem dim_mono (A B : Submodule F X) (h : A ≤ B := by inclusion) : dim A ≤ dim B :=
  Nat.cast_le.2 (Submodule.finrank_mono h)

theorem dim_sup_add_dim_inf (A B : Submodule F X) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

theorem dim_sup_le (A B : Submodule F X) : dim (A ⊔ B) ≤ dim A + dim B := by
  linarith [dim_sup_add_dim_inf A B, dim_nonneg (A ⊓ B)]

theorem codim_inf_le (A B : Submodule F X) : codim (A ⊓ B) ≤ codim A + codim B := by
  have : dim (A ⊔ B) ≤ finrank F X := Nat.cast_le.2 (Submodule.finrank_le _)
  unfold codim
  linarith [dim_sup_add_dim_inf A B]

theorem dim_map_add_dim_inf_ker (f : X →ₗ[F] Y) (A : Submodule F X) :
    dim (A.map f) + dim (A ⊓ LinearMap.ker f) = dim A := by
  unfold dim
  exact_mod_cast Submodule.finrank_map_add_finrank_inf_ker f A

theorem dim_map_le (f : X →ₗ[F] Y) (A : Submodule F X) : dim (A.map f) ≤ dim A := Nat.cast_le.2 (A.finrank_map_le f)

theorem codim_ker (f : X →ₗ[F] Y) : codim (LinearMap.ker f) = rank f := by
  rw [codim, ← f.finrank_range_add_finrank_ker, rank, dim, dim, Nat.cast_add, add_sub_cancel_right]

theorem condDim_eq_sub (A K : Submodule F X) : condDim A K = dim A - dim (A ⊓ K) := by
  unfold condDim
  linarith [dim_sup_add_dim_inf A K]

theorem dim_map (f : X →ₗ[F] Y) (A : Submodule F X) : dim (A.map f) = condDim A (LinearMap.ker f) := by
  linarith [dim_map_add_dim_inf_ker f A, condDim_eq_sub A (LinearMap.ker f)]

theorem condDim_nonneg (A K : Submodule F X) : 0 ≤ condDim A K := sub_nonneg.2 (dim_mono _ _)

/-- Submodularity. The other inequalities about `condDim` and `overlap` are instances of this one. -/
theorem condDim_mono (A K A' K' : Submodule F X) (hA : A ≤ A' ⊔ K := by inclusion) (hK : K' ≤ K := by inclusion) :
    condDim A K ≤ condDim A' K' := by
  have : condDim A K ≤ condDim A' K := sub_le_sub_right (dim_mono _ _) _
  linarith [condDim_eq_sub A' K, condDim_eq_sub A' K', dim_mono (A' ⊓ K') (A' ⊓ K) (inf_le_inf_left _ hK)]

theorem condDim_sup (A B K : Submodule F X) : condDim (A ⊔ B) K = condDim A (B ⊔ K) + condDim B K := by
  simp only [condDim, sup_assoc, sub_add_sub_cancel]

theorem condDim_triangle (A B K : Submodule F X) : condDim A K ≤ condDim A B + condDim B K := by
  linarith [condDim_mono A K (A ⊔ B) K, condDim_sup A B K, condDim_mono A (B ⊔ K) A B]

theorem overlap_comm (A B K : Submodule F X) : overlap A B K = overlap B A K := by
  have := condDim_sup B A K
  rw [sup_comm B A, condDim_sup] at this
  unfold overlap
  linarith

theorem overlap_mono (A B B' K : Submodule F X) (h : B ≤ B' := by inclusion) : overlap A B K ≤ overlap A B' K :=
  sub_le_sub_left (condDim_mono _ _ _ _) _

/-- Inequality (7.1). -/
theorem condDim_inf_le_overlap (A B K : Submodule F X) : condDim (A ⊓ B) K ≤ overlap A B K := by
  unfold overlap
  linarith [condDim_sup A (A ⊓ B) K, condDim_mono (A ⊔ A ⊓ B) K A K, condDim_mono A (B ⊔ K) A (A ⊓ B ⊔ K)]

/-- What nearly lies in each of two nearly disjoint spaces is nearly zero. -/
theorem condDim_le_of_two (C A B K : Submodule F X) :
    condDim C K ≤ condDim C (A ⊔ K) + condDim C (B ⊔ K) + overlap A B K := by
  unfold overlap
  linarith [condDim_sup C A K, condDim_sup A C K, condDim_mono (A ⊔ C) K (C ⊔ A) K,
    condDim_triangle A (C ⊔ K) (B ⊔ K), condDim_mono (C ⊔ K) (B ⊔ K) C (B ⊔ K)]

variable [FiniteDimensional F Y]

theorem condDim_map (f : X →ₗ[F] Y) (A : Submodule F X) (K : Submodule F Y) :
    condDim (A.map f) K = condDim A (K.comap f) := by
  have := dim_map (K.mkQ ∘ₗ f) A
  rwa [Submodule.map_comp, dim_map, LinearMap.ker_comp, Submodule.ker_mkQ] at this

end GowersFour
