import SearchToDecision.Codes.Monomial
import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Rank

/-!
# Codes and their generator matrices

The statements speak of codes, and the proofs of generator matrices. This is the dictionary between them.
-/

noncomputable section
namespace SearchToDecision
open Matrix LinearCode
open Fintype (card)

variable {F ρ ρ' ι : Type} [Field F] [Fintype ρ]

theorem ofGenerator_le_iff_exists_mul {Y : Matrix ρ' ι F} {G : Matrix ρ ι F} :
    ofGenerator Y ≤ ofGenerator G ↔ ∃ S : Matrix ρ' ρ F, Y = S * G := by
  rw [ofGenerator_le]
  refine ⟨fun rows => ?_, fun ⟨S, same⟩ i => mem_ofGenerator.2 ⟨S i, congrFun same.symm i⟩⟩
  choose S same using fun i => mem_ofGenerator.1 (rows i)
  exact ⟨of S, (funext same).symm⟩

theorem ofGenerator_unit_mul [DecidableEq ρ] {S : Matrix ρ ρ F} (hS : IsUnit S) (Y : Matrix ρ ι F) :
    ofGenerator (S * Y) = ofGenerator Y := by
  obtain ⟨S, rfl⟩ := hS
  exact le_antisymm (ofGenerator_le_iff_exists_mul.2 ⟨_, rfl⟩)
    (ofGenerator_le_iff_exists_mul.2 ⟨S.inv, by rw [← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]⟩)

variable [Fintype ι]

theorem exists_ofGenerator (C : LinearCode F ι) : ∃ (k : ℕ) (G : Matrix (Fin k) ι F), ofGenerator G = C :=
  ⟨dim C, (C.exists_generator rfl).imp fun _ => And.left⟩

theorem dim_ofGenerator_eq_rank (Y : Matrix ρ ι F) : dim (ofGenerator Y) = Y.rank := (rank_eq_finrank_span_row Y).symm

/-- Two bases of one code differ by an invertible row operation. -/
theorem exists_unit_of_ofGenerator_eq [DecidableEq ρ] {Y G : Matrix ρ ι F} (full : G.rank = card ρ)
    (same : ofGenerator Y = ofGenerator G) : ∃ S : Matrix ρ ρ F, IsUnit S ∧ Y = S * G := by
  obtain ⟨S, rfl⟩ := ofGenerator_le_iff_exists_mul.1 same.le
  refine ⟨S, rank_eq_card_iff_isUnit.1 (le_antisymm S.rank_le_card_width ?_), rfl⟩
  calc card ρ = (S * G).rank := by rw [← dim_ofGenerator_eq_rank, same, dim_ofGenerator_eq_rank, full]
    _ ≤ S.rank := rank_mul_le_left S G

namespace MonomialMap
variable [DecidableEq ι] (g h : MonomialMap F ι) (C : LinearCode F ι)

theorem mem_image {g : MonomialMap F ι} {C : LinearCode F ι} {w : ι → F} : w ∈ g.image C ↔ ∃ v ∈ C, v ᵥ* g.matrix = w :=
  Submodule.mem_map

theorem image_ofGenerator (Y : Matrix ρ ι F) : g.image (ofGenerator Y) = ofGenerator (Y * g.matrix) := by
  ext w
  simp only [mem_image, mem_ofGenerator, exists_exists_eq_and, vecMul_vecMul]

theorem image_image : h.image (g.image C) = (g * h).image C := by
  obtain ⟨k, G, rfl⟩ := exists_ofGenerator C
  rw [image_ofGenerator, image_ofGenerator, image_ofGenerator, mul_matrix_mul]

@[simp] theorem one_image : (1 : MonomialMap F ι).image C = C := by
  ext w
  simp [mem_image]

theorem image_injective : Function.Injective g.image :=
  Function.LeftInverse.injective (g := g⁻¹.image) fun C => by rw [image_image, mul_inv_cancel, one_image]

omit [Fintype ρ] in
theorem rank_mul_matrix (Y : Matrix ρ ι F) : (Y * g.matrix).rank = Y.rank := rank_mul_unit Y g.isUnit_matrix.unit

theorem dim_image : dim (g.image C) = dim C := by
  obtain ⟨k, G, rfl⟩ := exists_ofGenerator C
  rw [image_ofGenerator, dim_ofGenerator_eq_rank, dim_ofGenerator_eq_rank, rank_mul_matrix]

end MonomialMap

end SearchToDecision
