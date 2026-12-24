import ShamirLeakage.Relations.Basic

/-! # Making a relation by changing a few parties' polynomials -/

namespace ShamirLeakage

open Finset Polynomial

/-- A tuple that is a relation when the shares of the parties in `U` are held fixed becomes a relation outright when
their polynomials are changed. This is Lemma 11.3(c), applied to each coefficient. -/
theorem exists_corrected_relation {p : ℕ} [Fact p.Prime] {I U : Finset (ZMod p)} {d k ν : ℕ} {R : ZMod p → (ZMod p)[X]}
    {Q : (ZMod p)[X]} (hU : U ⊆ I) (phase : ∀ z, IsPhase d (R z)) (ne : Q ≠ 0) (deg : 2 * Q.natDegree ≤ ν)
    (hν : ν ≤ k / 100) (orthogonal : ∀ j, Orthogonal I (fun z => (R z).coeff j) (Q * vanishing U) (j * k - ν)) :
    ∃ ρ : Relation I d k, ρ.modulus = Q * Q ∧ ρ.IsAdmissible ν ∧ ∀ z ∉ U, ρ.poly z = R z := by
  choose w same corrected using fun j => (orthogonal j).correct hU
  let poly z := ∑ j ∈ Icc 1 d, monomial j (w j z)
  have coeff (z j) : (poly z).coeff j = if 1 ≤ j ∧ j ≤ d then w j z else 0 := by simp [poly, coeff_monomial]
  have isPhase (z) : IsPhase d (poly z) :=
    ⟨natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [coeff, ite_eq_right (by omega)], by simp [coeff]⟩
  have deg : (Q * Q).natDegree ≤ ν := natDegree_mul_le.trans (by omega)
  have orthogonal (j) : Orthogonal I (fun z => (poly z).coeff j) (Q * Q) (j * k - ν) := by
    simp only [coeff]
    split_ifs
    exacts [corrected j, .zero]
  refine ⟨⟨poly, Q * Q, isPhase, mul_ne_zero ne ne, deg.trans hν, fun j => (orthogonal j).mono dvd_rfl (by omega)⟩, rfl,
    ⟨deg, orthogonal⟩, fun z hz => (ext_iff_natDegree_le (isPhase z).1 (phase z).1).2 fun j hj => ?_⟩
  obtain rfl | pos := j.eq_zero_or_pos
  · rw [(isPhase z).2, (phase z).2]
  · rw [coeff, ite_eq_left ⟨pos, hj⟩, same j z hz]

end ShamirLeakage
