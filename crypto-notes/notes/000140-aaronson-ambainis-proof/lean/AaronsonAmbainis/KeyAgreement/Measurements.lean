import Shared.LinearAlgebra.Projections
import Shared.Quantum.Mixed.Density

/-!
# States can be told apart without error exactly if they are orthogonal

In that case there is a measurement that does so without disturbing them.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder

variable {R Key E : Type} [Fintype R] [DecidableEq R]

/-! ## From a measurement to orthogonality -/

/-- An outcome that is impossible in a mixture is impossible in each of its branches. -/
theorem mulVec_eq_zero_of_impossible [Fintype E] {D : Op R} (positive : D.PosSemidef) {ψ : E → Ket R}
    (impossible : expectation D (∑ e, ketbra (ψ e) (ψ e)) = 0) (e : E) : D *ᵥ ψ e = 0 := by
  rw [expectation_sum_right,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ => expectation_nonneg positive (posSemidef_ketbra _)] at impossible
  rw [← positive.dotProduct_mulVec_zero_iff, ← braket_eq_dotProduct, ← trace_ketbra, ← mul_ketbra,
    ← ofReal_expectation positive.1 (posSemidef_ketbra _).1, impossible e (Finset.mem_univ e), Complex.ofReal_zero]

/-- If every outcome of a measurement is impossible for one of two states, then they are orthogonal. -/
theorem orthogonal_of_distinguishable [Fintype Key] {D : Key → Op R} (povm : IsPOVM D) {φ ψ : Ket R}
    (h : ∀ k, D k *ᵥ φ = 0 ∨ D k *ᵥ ψ = 0) : braket φ ψ = 0 := by
  rw [← one_mulVec ψ, ← povm.sum_eq_one, sum_mulVec, braket_sum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain h | h := h k
  · rw [braket_mulVec_right, (povm.posSemidef k).1, h, braket_zero_left]
  · rw [h, braket_zero_right]

/-! ## From orthogonality to a measurement -/

/-- The orthogonal projection on the span of `V`. -/
theorem exists_projection_span (V : Set (Ket R)) :
    ∃ P : Op R, Pᴴ = P ∧ (∀ v ∈ V, P *ᵥ v = v) ∧ ∀ w, (∀ v ∈ V, braket v w = 0) → P *ᵥ w = 0 := by
  obtain ⟨P, projection, range⟩ := exists_isProjection_range_eq (Submodule.span ℂ V)
  refine ⟨P, projection.isHermitian, fun v hv => projection.mem_range_iff.1 (range.ge (Submodule.subset_span hv)),
    fun w orthogonal => ?_⟩
  rw [projection.mulVec_eq_zero_iff, range]
  exact fun _ => Submodule.span_induction orthogonal (by simp) (by simp +contextual) (by simp +contextual)

/-- Pairwise orthogonal sets of states are told apart, and left as they are, by some measurement. -/
theorem exists_measurement [Fintype Key] [DecidableEq Key] [Nonempty Key] (V : Key → Set (Ket R))
    (orthogonal : ∀ k j, k ≠ j → ∀ v ∈ V k, ∀ w ∈ V j, braket v w = 0) :
    ∃ K : Key → Op R, ∑ k, (K k)ᴴ * K k = 1 ∧ ∀ k j, ∀ v ∈ V j, K k *ᵥ v = if k = j then v else 0 := by
  choose P hermitian fixes kills using fun k => exists_projection_span (V k)
  have acts (k j) (v) (hv : v ∈ V j) : P k *ᵥ v = if k = j then v else 0 := by
    split_ifs with h
    exacts [fixes k v (h ▸ hv), kills k v fun u hu => orthogonal k j h u hu v hv]
  have product (j k) : P j * P k = if k = j then P j else 0 := by
    have absorbs (X : Op R) (h : ∀ v ∈ V j, Xᴴ *ᵥ v = 0) : P j * X = 0 := ext_ket fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      exact kills j _ fun v hv => by rw [braket_mulVec_right, h v hv, braket_zero_left]
    split_ifs with h
    · simpa only [mul_sub, mul_one, sub_eq_zero] using
        absorbs (P k - 1) fun v hv => by simp [hermitian, sub_mulVec, h, fixes j v hv]
    · exact absorbs _ fun v hv => by rw [hermitian, acts k j v hv, ite_eq_right h]
  -- What is orthogonal to all the sets counts as an arbitrary outcome `k₀`.
  obtain ⟨k₀⟩ := ‹Nonempty Key›
  let K (k : Key) : Op R := P k + if k = k₀ then 1 - ∑ j, P j else 0
  have projection (k) : (K k)ᴴ * K k = K k := by
    by_cases h : k = k₀ <;>
      simp [K, h, conjTranspose_sum, hermitian, add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, product]
  refine ⟨K, ?_, fun k j v hv => ?_⟩
  · simp only [projection]
    simp [K, Finset.sum_add_distrib]
  · rw [add_mulVec, acts k j v hv, add_eq_left]
    split_ifs <;> simp [sub_mulVec, sum_mulVec, acts _ j v hv]

end AaronsonAmbainis
