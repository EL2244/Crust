import GroupDiameter.Background.Permutations
import Shared.Algebra.Representations.Young.Specht
import Shared.LinearAlgebra.Projections

/-! # Permuting half of the coordinates (Section 2.3)

This is the heart of the proof. A character of `Sym(ℓ)` has mean square at least its degree on the permutations of half
the coordinates, because the other half supplies as large an algebra of operators that commute with them. Applied to
the eigenspaces of a matrix `Y`, this bounds the trace of `Y²` by the mean square of the twisted traces of `Y`.

The `h` coordinates that are permuted are given by an embedding `e`. The paper takes the first `h`. -/

open Equiv Finset Matrix Module UnitaryRep
open Equiv.Perm (viaEmbeddingHom)
open scoped ComplexOrder

namespace GroupDiameter

variable {G m m' : Type} [Group G] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {h ℓ : ℕ}

/-- If a representation commutes with an equivalent one on the same space, then its commutant has at least the
dimension of the space. -/
theorem dim_le_commutant [Fintype G] {A B : UnitaryRep G m} (equiv : A.Equivalent B)
    (comm : ∀ g g', A g * B g' = B g' * A g) : Fintype.card m ≤ multiplicity A A := by
  obtain ⟨ι, _, d, φ, hφ⟩ := exists_isCompleteFamily G
  -- The algebra of `B`, of dimension `∑ dᵢ²`, lies in the commutant of `A`, of dimension `∑ mᵢ²`.
  have algebra_le : ∑ i with multiplicity (φ i) A ≠ 0, d i ^ 2 ≤ multiplicity A A := by
    have : Submodule.span ℂ (Set.range B) ≤ intertwiners A A :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun g' g => comm g g')
    refine le_of_eq_of_le ?_ (Submodule.finrank_mono this)
    simp only [hφ.finrank_span_range, multiplicity_congr_right _ equiv.character_eq, Fintype.card_fin]
  -- The space has dimension `∑ mᵢ dᵢ`, which is at most the mean of these two.
  have : 2 * Fintype.card m ≤ ∑ i with multiplicity (φ i) A ≠ 0, d i ^ 2 + multiplicity A A := by
    rw [hφ.card_eq_sum A, hφ.multiplicity_eq_sum A A, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [Fintype.card_fin]; linarith [two_mul_le_add_sq (multiplicity (φ i) A) (d i)]
    · simp [not_not.1 hi]
  omega

/-- The characters of a symmetric group are real, so their inner product is the mean of their product. -/
theorem ex_character_mul (A : UnitaryRep (Perm (Fin h)) m) (B : UnitaryRep (Perm (Fin h)) m') :
    ((unif (Perm (Fin h))).ex fun π => (A.character π).re * (B.character π).re) = multiplicity B A := by
  have real (π) : (B.character π).im = 0 := Complex.conj_eq_iff_im.1 (star_character_perm B π)
  rw [ex_unif, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)]
  simpa [real, mul_comm] using congrArg Complex.re (sum_character_mul_star B A)

/-- **Lemma 2.1.** On the permutations of at most half the coordinates, the character of a representation of `Sym(ℓ)`
has mean square at least its dimension. -/
theorem dim_le_ex_character_sq (V : UnitaryRep (Perm (Fin ℓ)) m) (e : Fin h ↪ Fin ℓ) (half : 2 * h ≤ ℓ) :
    Fintype.card m ≤ (unif (Perm (Fin h))).ex fun π => (V.character (viaEmbeddingHom e π)).re ^ 2 := by
  -- Choose `h` other coordinates `e'`, and a permutation `τ` that carries `e` to `e'`.
  obtain ⟨e', disjoint⟩ : ∃ e' : Fin h ↪ Fin ℓ, ∀ a a', e a ≠ e' a' := by
    obtain ⟨f⟩ : Nonempty (Fin h ↪ ((univ.map e)ᶜ : Finset (Fin ℓ))) := Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_coe, card_compl]; simp; omega
    exact ⟨f.trans (.subtype _), fun a a' h => mem_compl.1 (f a').2 (mem_map.2 ⟨a, mem_univ a, h⟩)⟩
  obtain ⟨τ, hτ⟩ := Perm.exists_extending_pair e e' e.injective e'.injective
  have := dim_le_commutant (A := V.comp (viaEmbeddingHom e)) (B := V.comp (viaEmbeddingHom e'))
    ⟨V τ, fun π => by simp only [UnitaryRep.comp_apply, ← map_mul, viaEmbeddingHom_conj hτ], by simp, by simp⟩
    fun π π' => by simp only [UnitaryRep.comp_apply, ← map_mul, (commute_viaEmbeddingHom disjoint π π').eq]
  simp only [sq]
  exact (Nat.cast_le.2 this).trans (ex_character_mul _ _).ge

/-- A projection that commutes with a representation cuts out a subrepresentation. -/
theorem exists_subrepresentation (R : UnitaryRep G m) {P : Matrix m m ℂ} (hP : IsStarProjection P)
    (comm : ∀ g, P * R g = R g * P) : ∃ V : UnitaryRep G (Fin P.rank), ∀ g, V.character g = (P * R g).trace := by
  obtain ⟨W, isometry, hW⟩ := hP.exists_isometry
  refine ⟨⟨fun g => Wᴴ * R g * W, by simp [isometry], fun g g' => ?_, by simp [apply_inv, Matrix.mul_assoc]⟩,
    fun g => ?_⟩
  · calc Wᴴ * R (g * g') * W = Wᴴ * R g * (R g' * (W * Wᴴ)) * W := by simp [Matrix.mul_assoc, isometry]
      _ = Wᴴ * R g * (W * Wᴴ * R g') * W := by rw [hW, comm]
      _ = Wᴴ * R g * W * (Wᴴ * R g' * W) := by simp only [Matrix.mul_assoc]
  · exact (trace_mul_cycle Wᴴ (R g) W).trans (by rw [hW])

/-- **The main inequality (2).** If a positive semidefinite matrix `Y` commutes with a representation `R` of `Sym(ℓ)`,
then `tr Y²` is at most the mean of `(tr Y R_π)²` over the permutations `π` of half the coordinates. -/
theorem trace_sq_le_ex_twisted_sq (R : UnitaryRep (Perm (Fin ℓ)) m) {Y : Matrix m m ℂ} (hY : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y) (e : Fin h ↪ Fin ℓ) (half : 2 * h ≤ ℓ) :
    (Y ^ 2).trace.re ≤ (unif (Perm (Fin h))).ex fun π => (Y * R (viaEmbeddingHom e π)).trace.re ^ 2 := by
  -- The eigenspace of `β` has the projection `P β` and is a representation `V β`, with character `χ β`.
  let spectrum := univ.image hY.1.eigenvalues
  let P (β : ℝ) := cfc (fun x => if x = β then 1 else 0) Y
  have hP (β) : IsStarProjection (P β) := hY.1.isProjection_cfc (· = β)
  choose V hV using fun β => exists_subrepresentation R (hP β) fun π => hY.1.commute_cfc (comm π) _
  let χ (β : ℝ) (π : Perm (Fin h)) := ((V β).character (viaEmbeddingHom e π)).re
  have spectral (k : ℕ) : Y ^ k = ∑ β ∈ spectrum, β ^ k • P β :=
    (hY.1.cfc_pow_id k).symm.trans (hY.1.cfc_eq_sum_projections _)
  have twisted (π) : (Y * R (viaEmbeddingHom e π)).trace.re = ∑ β ∈ spectrum, β * χ β π := by
    conv_lhs => rw [← pow_one Y, spectral]
    simp [sum_mul, trace_sum, χ, hV]
  have nonneg : ∀ β ∈ spectrum, 0 ≤ β := forall_mem_image.2 fun i _ => hY.eigenvalues_nonneg i
  have no_cancelling (β γ) : 0 ≤ (unif (Perm (Fin h))).ex fun π => χ β π * χ γ π :=
    (Nat.cast_nonneg _).trans (ex_character_mul ((V β).comp (viaEmbeddingHom e)) ((V γ).comp (viaEmbeddingHom e))).ge
  calc (Y ^ 2).trace.re = ∑ β ∈ spectrum, β * β * (P β).rank := by
        rw [spectral]; simp [trace_sum, (hP _).trace_eq_rank, sq]
    _ ≤ ∑ β ∈ spectrum, β * β * (unif (Perm (Fin h))).ex fun π => χ β π * χ β π :=
        sum_le_sum fun β _ => mul_le_mul_of_nonneg_left
          (by simpa only [sq, Fintype.card_fin] using dim_le_ex_character_sq (V β) e half) (mul_self_nonneg β)
    _ ≤ ∑ β ∈ spectrum, ∑ γ ∈ spectrum, β * γ * (unif (Perm (Fin h))).ex fun π => χ β π * χ γ π :=
        sum_le_sum fun β hβ => single_le_sum
          (fun γ hγ => mul_nonneg (mul_nonneg (nonneg β hβ) (nonneg γ hγ)) (no_cancelling β γ)) hβ
    _ = _ := by
        simp only [twisted, sq, sum_mul_sum, Law.ex_sum, ← Law.ex_const_mul]
        exact sum_congr rfl fun β _ => sum_congr rfl fun γ _ => Law.ex_congr _ fun π => mul_mul_mul_comm ..

end GroupDiameter
