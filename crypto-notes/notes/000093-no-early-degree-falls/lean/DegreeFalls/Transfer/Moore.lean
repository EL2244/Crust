import DegreeFalls.Definitions
import Shared.Algebra.Fields.Trace
import Shared.LinearAlgebra.Subspaces

/-!
# Frobenius conjugates and the Moore matrix

Squaring is linear over `𝔽₂`. If the coordinates of a vector span `c` dimensions over `𝔽₂`, then its first `c`
conjugates are linearly independent over the large field.
-/

namespace DegreeFalls
noncomputable section
open Finset Module Submodule

variable {K ν : Type} [Field K]

/-- The conjugate `h^[e]`: every coordinate is raised to the power `2ᵉ`. -/
def conjugate (e : ℕ) (h : ν → K) : ν → K := fun j => h j ^ 2 ^ e

theorem conjugate_conjugate (e e' : ℕ) (h : ν → K) : conjugate e (conjugate e' h) = conjugate (e' + e) h :=
  funext fun j => by simp only [conjugate, pow_add, pow_mul]

theorem conjugate_dotProduct [CharP K 2] [Fintype ν] (e : ℕ) (g h : ν → K) :
    conjugate e g ⬝ᵥ conjugate e h = (g ⬝ᵥ h) ^ 2 ^ e := by
  simp only [dotProduct, conjugate, sum_pow_char_pow, mul_pow]

variable [Algebra 𝔽₂ K]

variable (K) in
/-- A binary vector, as a vector over the large field. -/
def ofBinary (u : ν → 𝔽₂) : ν → K := fun j => algebraMap 𝔽₂ K (u j)

theorem conjugate_ofBinary (e : ℕ) (u : ν → 𝔽₂) : conjugate e (ofBinary K u) = ofBinary K u :=
  funext fun j => by simp only [conjugate, ofBinary, ← map_pow, ZMod.pow_card_pow]

variable (K) in
/-- An infinite field has any number of elements that are independent over `𝔽₂`. -/
theorem exists_independent [Infinite K] (n : ℕ) : ∃ β : Fin n → K, LinearIndependent 𝔽₂ β := by
  refine exists_linearIndependent_of_le_rank (Cardinal.natCast_le_aleph0.trans (not_lt.1 ?_))
  rw [rank_lt_aleph0_iff, Module.finite_iff_finite]
  exact Infinite.not_finite

variable [Fintype ν]

/-- **The Moore matrix has full rank,** since its columns for `c` independent coordinates form an invertible matrix. -/
theorem linearIndependent_conjugates {h : ν → K} {c : ℕ} (le : c ≤ finrank 𝔽₂ (span 𝔽₂ (Set.range h))) :
    LinearIndependent K fun e : Fin c => conjugate e h := by
  obtain ⟨columns, independent⟩ := exists_linearIndependent_comp_of_le_finrank h le
  obtain ⟨N, inverse⟩ := FiniteField.exists_mul_moore_eq_one independent
  exact .of_comp (LinearMap.funLeft K K columns)
    (Matrix.linearIndependent_rows_of_isUnit (.of_mul_eq_one_right N inverse))

/-- If the coordinates of `h` are independent over `𝔽₂`, then its first conjugates are a basis. -/
theorem span_conjugates {h : ν → K} (independent : LinearIndependent 𝔽₂ h) :
    span K (Set.range fun e : Fin (Fintype.card ν) => conjugate e h) = ⊤ :=
  (linearIndependent_conjugates (finrank_span_eq_card independent).ge).span_eq_top_of_card_eq_finrank' (by simp)

end
end DegreeFalls
