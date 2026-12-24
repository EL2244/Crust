import SearchToDecision.Circuits.Echelon
import SearchToDecision.Codes.RandomCodes

/-!
# Dual codes

The duals of equivalent codes are equivalent, so a distinguisher for dimension `k` gives one for dimension `n - k`. The short
reduction needs this when `n` is odd.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)

namespace Short
open MonomialMap
variable {F : Type} [Field F] {n k k' : ℕ}

/-- The same permutation, with the inverse scalars. -/
def dualMap (g : MonomialMap F (Fin n)) : MonomialMap F (Fin n) := ⟨g.perm, fun j => (g.scalar j)⁻¹⟩

theorem dotProduct_dualMap (g : MonomialMap F (Fin n)) (v w : Fin n → F) :
    (v ᵥ* g.matrix) ⬝ᵥ (w ᵥ* (dualMap g).matrix) = v ⬝ᵥ w := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp g.perm fun j => v j * w j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMul_matrix_apply, vecMul_matrix_apply, mul_mul_mul_comm]
  simp [dualMap]

theorem dual_image (g : MonomialMap F (Fin n)) (C : LinearCode F (Fin n)) : dual (g.image C) = (dualMap g).image (dual C) := by
  have inside : (dualMap g).image (dual C) ≤ dual (g.image C) := by
    intro _ mem
    obtain ⟨w, hw, rfl⟩ := mem_image.1 mem
    rw [mem_dual]
    intro _ mem
    obtain ⟨v, hv, rfl⟩ := mem_image.1 mem
    rw [dotProduct_dualMap, mem_dual.1 hw v hv]
  have dimension : dim ((dualMap g).image (dual C)) = dim (dual (g.image C)) := by rw [dim_image, dim_dual, dim_dual, dim_image]
  exact (Submodule.eq_of_le_of_finrank_eq inside dimension).symm

theorem ofGenerator_leftKernel_transpose (Y : Matrix (Fin k) (Fin n) F) : ofGenerator (leftKernel Yᵀ) = dual (ofGenerator Y) := by
  ext w
  rw [dual_ofGenerator, mem_ofParityCheck, ← vecMul_transpose, mem_ofGenerator]
  exact ⟨fun ⟨x, same⟩ => by rw [← same, vecMul_vecMul, leftKernel_mul, vecMul_zero], fun solves => ⟨w, vecMul_leftKernel solves⟩⟩

theorem echelon_dual (sum : k + k' = n) {C : LinearCode F (Fin n)} (dimension : dim C = k') :
    echelonForm k (leftKernel (echelon k' C)ᵀ) = echelon k (dual C) := by
  have generates := ofGenerator_leftKernel_transpose (echelon k' C)
  rw [(echelon_spec dimension).2] at generates
  rw [← echelon_ofGenerator, generates]
  rw [← dim_ofGenerator_eq_rank, generates, dim_dual, Fintype.card_fin]
  omega

theorem exists_dual_distinguisher [Fintype F] [Bits F] {M : Machine F} [M.Fits (Fin n)] [M.Fits (Fin k)] [M.Fits (Fin k')]
    {D : Input F n k → Bool} {s : ℝ} (hD : M.Computes D s) (sum : k + k' = n) :
    ∃ D' : Input F n k' → Bool, M.Computes D' (s + 1) ∧ advantage D' = advantage D := by
  have input : M.Poly (fun x : Input F n k' => x) 0 := .id
  refine ⟨_, hD.comp ((input.fst.transpose.leftKernel.echelonForm (k := k)).pair
    (input.snd.transpose.leftKernel.echelonForm (k := k))).computes, ?_⟩
  have duals : (randomCode F n k').map dual = randomCode F n k := randomCode_map dual_injective fun C => by
    have bound := C.dim_le_card
    rw [dim_dual]
    rw [Fintype.card_fin] at bound ⊢
    omega
  have dimension {C} := dim_of_mem_randomCode (F := F) (C := C) (show k' ≤ n by omega)
  simp only [advantage, Law.pr_eq, ex_equivalentCodes, independentCodes, Law.ex_prod, ← duals, Law.ex_map, present]
  refine congrArg₂ (|· - ·|) (Law.ex_congr_support _ fun C mem => ?_)
    (Law.ex_congr_support _ fun C mem => Law.ex_congr_support _ fun C' mem' => ?_)
  · refine .trans (Law.ex_congr _ fun g => ?_) (mean_of_leftInverse dualMap dualMap (by simp [dualMap]) _)
    simp only [echelon_dual sum (dimension mem), echelon_dual sum ((g.dim_image C).trans (dimension mem)), dual_image]
  · simp only [echelon_dual sum (dimension mem), echelon_dual sum (dimension mem')]

end Short

end SearchToDecision
