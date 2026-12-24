import Lueck.Nullity.Basic
import Shared.LinearAlgebra.RankBlocks

/-!
# Changing the field

Writing a matrix over a subfield multiplies its nullities by the degree of the extension. Extending the scalars changes
no nullity, and neither does renaming the group elements, the rows or the columns.
-/

noncomputable section

open Module

namespace Lueck

variable {k K Γ Γ' I J I' J' ι : Type*} [Field k] [Field K] [Group Γ] [Group Γ'] [Fintype J] [Fintype J']

omit [Group Γ] in
theorem pair_map (f : k →+ K) (x : MonoidAlgebra k Γ) (w : Γ → K) :
    pair (x.map f) w = ∑ γ ∈ x.coeff.support, f (x.coeff γ) * w γ :=
  Finsupp.sum_mapRange_index (hf := f.map_zero) fun _ => zero_mul _

omit [Group Γ] [Group Γ'] in
theorem pair_mapDomain (e : Γ → Γ') (x : MonoidAlgebra k Γ) (w : Γ' → k) : pair (x.mapDomain e) w = pair x (w ∘ e) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul ..

theorem nullity_transport [Fintype I] (M : Matrix I J (MonoidAlgebra k Γ)) (f : k →+* K) (e : Γ ≃* Γ')
    (r : I' ≃ I) (c : J' ≃ J) (N : Subgroup Γ') [N.Normal] [N.FiniteIndex] :
    nullity ((M.submatrix r c).map fun x => (x.map f.toAddMonoidHom).mapDomain e) N =
      nullity M (N.comap e.toMonoidHom) := by
  let N₀ := N.comap e.toMonoidHom
  have := Fintype.ofFinite (Γ' ⧸ N)
  have := Fintype.ofFinite (Γ ⧸ N₀)
  let q : Γ' ⧸ N ≃* Γ ⧸ N₀ := MonoidHom.toMulEquiv (QuotientGroup.map N N₀ e.symm.toMonoidHom fun g hg => by simpa [N₀])
    (QuotientGroup.map N₀ N e.toMonoidHom le_rfl) (by ext; simp) (by ext; simp)
  have hq (γ : Γ) : (γ : Γ ⧸ N₀) = q (e γ) := congrArg _ (e.symm_apply_apply γ).symm
  have same : matrixAt ((M.submatrix r c).map fun x => (x.map f.toAddMonoidHom).mapDomain e) N =
      ((matrixAt M N₀).map f).submatrix (r.prodCongr q.toEquiv) (c.prodCongr q.toEquiv) := by
    ext ⟨i, g⟩ ⟨j, g'⟩
    refine ((pair_mapDomain ..).trans (pair_map ..)).trans <|
      (Finset.sum_congr rfl fun γ _ => ?_).trans (map_sum f _ _).symm
    have : q g * γ = q g' ↔ g * e γ = g' := by rw [hq, ← map_mul, q.injective.eq_iff]
    by_cases h : g * e γ = g' <;> simp [this, h]
  have count := rank_add_nullity ((M.submatrix r c).map fun x => (x.map f.toAddMonoidHom).mapDomain e) N
  rw [same, Matrix.rank_submatrix, Matrix.rank_map, Fintype.card_congr c,
    ← N.index_comap_of_surjective (f := e.toMonoidHom) e.surjective, ← rank_add_nullity M N₀] at count
  exact Nat.add_left_cancel count

variable [Algebra k K] [Fintype ι] [DecidableEq ι] (b : Basis ι k K) (M : Matrix I J (MonoidAlgebra K Γ))

/-- The same equations, written in the coordinates of a basis of `K` over `k`. -/
def inCoordinates : Matrix (I × ι) (J × ι) (MonoidAlgebra k Γ) :=
  .of fun x y => (M x.1 y.1).map (.mk' (Algebra.leftMulMatrix b · x.2 y.2) (by simp))

/-- A tuple of functions with values in `K`, as a longer tuple of functions with values in `k`. -/
def coordinates (J Q : Type*) : (J → Q → K) ≃ₗ[k] (J × ι → Q → k) where
  toFun f y g := b.equivFun (f y.1 g) y.2
  invFun f j g := b.equivFun.symm fun β => f (j, β) g
  left_inv _ := by simp only [LinearEquiv.symm_apply_apply]
  right_inv _ := by simp only [LinearEquiv.apply_symm_apply]
  map_add' _ _ := by ext; simp only [Pi.add_apply, map_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

variable (N : Subgroup Γ) [N.Normal]

theorem coordinates_mem_kernel (f : J → Γ ⧸ N → K) :
    coordinates b J _ f ∈ kernel (inCoordinates b M) N ↔ f ∈ kernel M N := by
  have equation (i : I) (α : ι) (g : Γ ⧸ N) :
      ∑ y, pair (inCoordinates b M (i, α) y) (fun γ => coordinates b J _ f y (g * γ)) =
        b.repr (∑ j, pair (M i j) fun γ => f j (g * γ)) α := by
    simp only [inCoordinates, Matrix.of_apply, pair_map, Fintype.sum_prod_type]
    simp only [pair, Finsupp.sum, map_sum, Finsupp.finsetSum_apply, ← Algebra.leftMulMatrix_mulVec_repr]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have zero (c : K) : (∀ α, b.repr c α = 0) ↔ c = 0 := (DFunLike.ext_iff (g := 0)).symm.trans b.repr.map_eq_zero_iff
  simp only [mem_kernel, Prod.forall, equation]
  exact forall_congr' fun i => forall_comm.trans (forall_congr' fun g => zero _)

theorem nullity_inCoordinates : nullity (inCoordinates b M) N = finrank k K * nullity M N := by
  let e : kernel M N ≃ₗ[k] kernel (inCoordinates b M) N :=
    { (coordinates b J _).toEquiv.subtypeEquiv fun f => (coordinates_mem_kernel b M N f).symm with
      map_add' f f' := Subtype.ext ((coordinates b J _).map_add f.1 f'.1)
      map_smul' a f := Subtype.ext ((coordinates b J _).map_smul a f.1) }
  rw [nullity, nullity, finrank_mul_finrank, e.finrank_eq]

end Lueck
