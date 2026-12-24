import AdditiveBases.Consequences.Subspaces
/-!
# 1. Other finite fields

The conjecture of Nagy, Pach and Tomon. Their lemma turns `α` bases over a field of order `p ^ α` into one basis over the prime
field, and Theorem 5.1 does the rest. They prove the lemma by Rado's theorem. Here it follows from a determinant, with one block
for each automorphism of the field.
-/
namespace AdditiveBases
open Finset Matrix Module

/-- If the rows of an invertible matrix are combinations, one term can be chosen from each to form an invertible matrix. -/
theorem exists_det_ne_zero {ι τ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [CommRing F] {a : ι → τ → F}
    {s : ι → τ → ι → F} (nonzero : (of fun e => ∑ t, a e t • s e t).det ≠ 0) :
    ∃ t : ι → τ, (of fun e => s e (t e)).det ≠ 0 := by
  by_contra! zero
  refine nonzero (((detRowAlternating (n := ι) (R := F)).toMultilinearMap.map_sum fun e t => a e t • s e t).trans ?_)
  refine sum_eq_zero fun t _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (zero t)

/-- **The lemma of Nagy, Pach and Tomon.** Let `r` be a basis of a finite field `F` over a subfield `K`, with `α` members. The vectors
of any `α` bases of `Fⁿ`, each multiplied by a suitable member of `r`, span `Fⁿ` over `K`. -/
theorem exists_multipliers {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F] {α n : ℕ} (r : Basis (Fin α) K F)
    (b : Fin α → Basis (Fin n) F (Fin n → F)) :
    ∃ t : Fin n × Fin α → Fin α, Submodule.span K (Set.range fun e => r (t e) • b e.2 e.1) = ⊤ := by
  have degree : finrank K F = α := by rw [finrank_eq_card_basis r, Fintype.card_fin]
  let σ : Fin α ≃ (F ≃ₐ[K] F) := (Finite.equivFinOfCardEq ((IsGalois.card_aut_eq_finrank K F).trans degree)).symm
  -- The automorphisms are linearly independent, so the matrix of the conjugates of `r` is invertible.
  let A : Matrix (Fin α) (Fin α) F := of fun s t => σ s (r t)
  have unit : IsUnit A := linearIndependent_rows_iff_isUnit.1 <|
    ((linearIndependent_algHom_toLinearMap K F F).comp (fun s => (σ s : F →ₐ[K] F))
      (AlgEquiv.coe_toAlgHom_injective.comp σ.injective)).map' (r.constr F).symm.toLinearMap (LinearEquiv.ker _)
  -- List the conjugates of a vector one after another. A combination of the multiples of `b i j` keeps only conjugate `i`.
  let φ : (Fin n → F) →ₗ[K] Fin n × Fin α → F := .pi fun x => (σ x.2).toLinearMap ∘ₗ .proj x.1
  have blocks : (of fun e : Fin n × Fin α => ∑ t, A⁻¹ t e.2 • φ (r t • b e.2 e.1)) =
      blockDiagonal fun i => (σ i : F →+* F).mapMatrix (of fun j => b i j) := by
    ext ⟨j, i⟩ ⟨l, s⟩
    have := congrFun (congrFun (A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).1 unit)) s) i
    rw [mul_apply, one_apply] at this
    calc _ = (∑ t, A s t * A⁻¹ t i) * σ s (b i j l) := by
          simp [φ, A, Finset.sum_mul, mul_left_comm, mul_assoc]
      _ = _ := by
          rw [this, blockDiagonal_apply]
          by_cases h : i = s
          · simp [h]
          · simp [h, Ne.symm h]
  obtain ⟨t, nonzero⟩ := exists_det_ne_zero (a := fun e t => A⁻¹ t e.2) (s := fun e t => φ (r t • b e.2 e.1)) <| by
    rw [blocks, det_blockDiagonal]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    rw [← RingHom.map_det, _root_.map_ne_zero]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (b i).linearIndependent)).ne_zero
  have independent : LinearIndependent K fun e => r (t e) • b e.2 e.1 :=
    .of_comp φ ((linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 nonzero.isUnit)).restrict_scalars' K)
  exact ⟨t, independent.span_eq_top_of_card_eq_finrank' (by simp [finrank_pi_fintype, degree])⟩

theorem bases_over_finite_fields : BasesOverFiniteFields := by
  classical
  intro p α n F _ _ hp r b w
  have : Fact p.Prime := ⟨hp⟩
  have : Finite F := .of_equiv _ r.equivFun.toEquiv.symm
  -- Each group of `α` bases gives one spanning set over the prime field.
  choose t spans using fun g => exists_multipliers r fun i => b (finProdFinEquiv (g, i))
  let c (e : Fin (2 * (p - 1) * α) × Fin n) : F := r (t (finProdFinEquiv.symm e.1).1 (e.2, (finProdFinEquiv.symm e.1).2))
  obtain ⟨U, -, sum⟩ := mem_subsetSums_of_spanning (p := p) (v := fun e => c e • b e.1 e.2) (N := univ) (W := ⊤)
    (T := fun g => {e | (finProdFinEquiv.symm e.1).1 = g}) (fun _ _ => trivial)
    (fun g => (spans g).ge.trans <| Submodule.span_mono <| Set.range_subset_iff.2 fun e =>
      ⟨(finProdFinEquiv (g, e.2), e.1), by simp [-finProdFinEquiv_symm_apply], by simp [c, -finProdFinEquiv_symm_apply]⟩)
    (fun _ => subset_univ _) (fun g g' ne => disjoint_filter.2 fun e _ h => h ▸ ne) (g := w) trivial
  refine ⟨fun i j => if (i, j) ∈ U then c (i, j) else 0, fun i j => ?_, ?_⟩
  · by_cases h : (i, j) ∈ U <;> simp [h, c]
  · rw [← sum, ← Fintype.sum_ite_mem U, Fintype.sum_prod_type]
    simp [ite_smul]

end AdditiveBases
