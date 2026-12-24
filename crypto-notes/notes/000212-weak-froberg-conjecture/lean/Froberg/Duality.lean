import Froberg.Duality.Contraction
import Froberg.Dual.Matrices
import Froberg.GrowthOfQuotients.ReplacingForms
/-!
# Admissible modules are commuting matrices of linear forms

Sections 8 to 10 compute the infimum h_D over admissible modules, which are abstract and transposed. This file
translates back. Commuting matrices of linear forms give an admissible module, and every admissible module arises in
this way, so h_D is the infimum of Theorem 1.2. Forms act on the module of rank one, so that Lemma 8.4(a) becomes a
bound on their Hilbert series.
-/
noncomputable section
namespace Froberg.Dual
open Module Submodule
open MvPolynomial (X isHomogeneous_X homogeneousSubmodule_one_eq_span_X)
open PowerSeries (coeff)
universe u

variable {F : Type u} [Field F] {n r : ℕ} {Λ : Type}

/-! ## Matrices of linear forms -/

/-- The matrix of linear forms ∑ⱼ xⱼ cⱼᵀ. -/
def linearMatrix (c : Fin n → Matrix (Fin r) (Fin r) F) : Matrix (Fin r) (Fin r) (Poly F n) :=
  .of fun a b => ∑ j, c j b a • X j

theorem hasDegree_linearMatrix (c : Fin n → Matrix (Fin r) (Fin r) F) : HasDegree (Poly.forms F n) (linearMatrix c) 1 :=
  fun a b => (Poly.forms F n 1).sum_mem (t := Finset.univ) fun j _ => smul_mem _ (c j b a) (isHomogeneous_X F j)

theorem exists_linearMatrix {Y : Matrix (Fin r) (Fin r) (Poly F n)} (h : HasDegree (Poly.forms F n) Y 1) :
    ∃ c, linearMatrix c = Y := by
  choose c hc using fun a b => (mem_span_range_iff_exists_fun F).1 (homogeneousSubmodule_one_eq_span_X.le (h a b))
  exact ⟨fun j => .of fun b a => c a b j, Matrix.ext hc⟩

theorem transposed_linearMatrix (c : Fin n → Matrix (Fin r) (Fin r) F) :
    transposed (linearMatrix c) = matrixOf c (ringVar F n) :=
  LinearMap.ext fun φ => funext fun b => by
    simp only [transposed_apply, matrixOf_apply, linearMatrix, Matrix.of_apply, map_sum, map_smul, contract_X,
      LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_comm

variable (F n Λ) in
/-- Commuting matrices of linear forms, one for each element of `Λ`. -/
abbrev LinearTuple := CommutingTuple (Poly.forms F n) fun _ : Λ => 1

/-- The normalized Hilbert series of the powers Yᵢ^dᵢ. -/
def seriesOfPowers (Y : LinearTuple F n Λ) (d : Λ → ℕ) : PowerSeries ℝ :=
  normalizedSeries (Poly.forms F n) fun i => Y.matrix i ^ d i

/-! ## From matrices to admissible modules and back -/

theorem dim_vectors_zero : dim (vectors (Fin r) (ringComponent F n 0)) = r := by
  simp [dim_vectors_fin, dim_ringComponent]

/-- The admissible module Sʳ, on which yᵢ acts as the matrix Yᵢ. -/
def Admissible.ofTuple (Y : LinearTuple F n Λ) : Admissible F n Λ where
  M := Fin Y.size → (Fin n → ℕ) → F
  G e := vectors (Fin Y.size) (ringComponent F n e)
  x j := diag (Fin Y.size) (ringVar F n j)
  y i := transposed (Y.matrix i)
  maps := Set.range (fun j => diag (Fin Y.size) (ringVar F n j)) ∪ Set.range fun i => transposed (Y.matrix i)
  x_mem j := .inl ⟨j, rfl⟩
  y_mem i := .inr ⟨i, rfl⟩
  free := (isFree_ring n).copies _
  commuting := by
    have ring := (isFree_ring (F := F) n).isGenerated
    choose c hc using fun i => exists_linearMatrix (Y.degree i)
    have linear (j i) : Commute (diag (Fin Y.size) (ringVar F n j)) (transposed (Y.matrix i)) := by
      rw [← hc, transposed_linearMatrix]
      exact commute_diag_matrixOf _ (ring.commute j)
    constructor
    · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact lowersDegree_diag _ (ring.lowers j)
      · simpa only [← hc, transposed_linearMatrix] using lowersDegree_matrixOf (c i) ring.lowers
    · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩) _ (⟨j', rfl⟩ | ⟨i', rfl⟩)
      · exact commute_diag _ (ring.commute j j')
      · exact linear j i'
      · exact (linear j' i).symm
      · simp only [Commute, SemiconjBy, ← transposed_mul, (Y.commute i i').eq]
  pos := by
    rw [dim_vectors_zero]
    exact Nat.cast_pos.2 Y.size_pos

theorem Admissible.rank_ofTuple (Y : LinearTuple F n Λ) : (ofTuple Y).rank = Y.size := dim_vectors_zero

variable [Fintype Λ]

theorem Admissible.dim_quotient_ofTuple (Y : LinearTuple F n Λ) (d : Λ → ℕ) (D : ℕ) :
    dim ((ofTuple Y).quotient Finset.univ d D) = coeff D (seriesOfPowers Y d) * Y.size := by
  have count := dim_jointKernel_transposed (fun i => HasDegree.pow (Y.degree i) (d i)) D
  rw [Fintype.card_fin] at count
  refine (congrArg dim (Submodule.ext fun φ => mem_moduloPowers.trans (and_congr_right' ?_))).trans count
  simp only [Finset.mem_univ, forall_true_left, transposed_pow]
  rfl

/-- Conversely, in a basis of an admissible module the yᵢ are commuting matrices of linear forms. -/
theorem Admissible.exists_tuple (Z : Admissible F n Λ) :
    ∃ Y : LinearTuple F n Λ, ∀ d D, coeff D (seriesOfPowers Y d) * Z.rank ≤ dim (Z.quotient Finset.univ d D) := by
  obtain ⟨r, θ, c, rank, embeds, onto, matrix⟩ := Z.free.exists_matrices
  let A (i : Λ) := linearMatrix (c (Z.y i))
  have degree (i) : HasDegree (Poly.forms F n) (A i) 1 := hasDegree_linearMatrix _
  have lowers (i) := Z.commuting.lowers _ (Z.y_mem i)
  have acts (i) : ∀ e, ∀ v ∈ Z.G e, θ (Z.y i v) = transposed (A i) (θ v) := by
    rw [transposed_linearMatrix]
    exact matrix _ (Z.isLinearMatrix (Z.y_mem i))
  have product (i l) {v} (hv : v ∈ Z.G 2) : transposed (A i * A l) (θ v) = θ (Z.y l (Z.y i v)) := by
    rw [acts l _ _ ((lowers i).mem hv), acts i _ _ hv, transposed_mul, End.mul_apply]
  have commute (i l) : Commute (A i) (A l) :=
    eq_of_transposed_eq ((degree i).mul (degree l)) ((degree l).mul (degree i)) fun φ hφ => by
      obtain ⟨v, hv, rfl⟩ := onto _ φ hφ
      rw [product i l hv, product l i hv, (Z.commuting.commute _ (Z.y_mem i) _ (Z.y_mem l)).apply_comm]
  let Y : LinearTuple F n Λ := ⟨r, Nat.cast_pos.1 (Z.pos.trans_eq rank.symm), A, degree, commute⟩
  refine ⟨Y, fun d D => ?_⟩
  have covered : moduloPowers (vectors (Fin r) (ringComponent F n D)) Finset.univ (fun i => transposed (A i)) d ≤
      (Z.quotient Finset.univ d D).map θ := fun φ hφ => by
    obtain ⟨homogeneous, killed⟩ := mem_moduloPowers.1 hφ
    obtain ⟨v, hv, rfl⟩ := onto D φ homogeneous
    exact ⟨v, mem_moduloPowers.2 ⟨hv, fun i hi => (embeds _ _ ((lowers i).pow_mem (d i) hv)).2
      ((Intertwines.pow ⟨lowers i, acts i⟩ (d i) hv).trans (killed i hi))⟩, rfl⟩
  rw [show Z.rank = Y.size from rank.symm, ← dim_quotient_ofTuple]
  exact ((dim_mono covered).trans (dim_map_le _ θ) :)

/-- So h_D is the infimum over commuting matrices of linear forms. -/
theorem isGLB_hInf (d : Λ → ℕ) (D : ℕ) :
    IsGLB (Set.range fun Y : LinearTuple F n Λ => coeff D (seriesOfPowers Y d)) (hInf F n Finset.univ d D) := by
  refine ⟨Set.forall_mem_range.2 fun Y => hInf_le (.ofTuple Y) ?_, fun b lower => ?_⟩
  · rw [Admissible.dim_quotient_ofTuple, Admissible.rank_ofTuple]
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨Z, close⟩ := exists_dim_le_hInf F n Finset.univ d D hδ
    obtain ⟨Y, hY⟩ := Z.exists_tuple
    exact (lower ⟨Y, rfl⟩).trans (le_of_mul_le_mul_right ((hY d D).trans close) Z.rank_pos)

/-! ## Forms -/

/-- A form of degree `d` acts as a combination of products of `d` variables. -/
theorem forms_le_formsIn : ∀ d, Poly.forms F n d ≤ (formsIn (ringVar F n) d).comap contract.toLinearMap
  | 0 => by
    rw [ConnectedGrading.zero (forms := Poly.forms F n), Submodule.one_le]
    simpa using one_mem_formsIn (x := ringVar F n)
  | d + 1 => Poly.generates.spans d _ fun j p hp => by
    simpa [contract_X] using mul_mem_formsIn j (forms_le_formsIn d hp)

/-- **Lemma 8.4(a).** Forms leave at least as much as the powers of the best matrices do. -/
theorem hInf_le_hilbertSeries [Infinite F] {m : ℕ} {d : Fin m → ℕ} {f : Fin m → Poly F n}
    (hf : ∀ i, f i ∈ Poly.forms F n (d i)) (D : ℕ) :
    hInf F n Finset.univ d D ≤ coeff D (hilbertSeries (Poly.forms F n) f) := by
  have count := dim_jointKernel_transposed (ι := Fin 1) (fun i => hasDegree_scalar (hf i)) D
  rw [normalizedSeries_size_one, Fintype.card_fin, Nat.cast_one, mul_one] at count
  rw [← count]
  refine (hInf_le_forms d (fun i => contract (f i)) (fun i => forms_le_formsIn _ (hf i)) D).trans
    (dim_le_of_injective (.pi fun _ => .id) (fun φ hφ => ⟨mem_vectors.2 fun _ => hφ.1, fun i => funext fun b => ?_⟩)
      fun φ _ h => congrFun h 0)
  simpa [transposed_apply, Subsingleton.elim b 0] using hφ.2 i

end Froberg.Dual
