import ConstantDepthEncryption.Definitions.SparseKeys
import Shared.Algebra.Hamming
import Shared.Probability.Basic

/-! # First facts about sparse vectors

A product with a regular vector is a sum with one term for each block, and the sampler's vectors have at most `κ` ones. -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset Matrix

section
variable {V P C : Type} [Fintype V] [Fintype P] [DecidableEq P]

theorem regularVector_dotProduct (π : V → P) (c : V × P → F2) : regularVector π ⬝ᵥ c = ∑ v, c (v, π v) := by
  simp [dotProduct, regularVector, Fintype.sum_prod_type]

theorem mulVec_regularVector (A : Matrix C (V × P) F2) (π : V → P) (row : C) :
    (A *ᵥ regularVector π) row = ∑ v, A row (v, π v) := (dotProduct_comm _ _).trans (regularVector_dotProduct π _)

theorem regularVector_vecMul (ρ : V → P) (A : Matrix (V × P) C F2) (column : C) :
    (regularVector ρ ᵥ* A) column = ∑ v, A (v, ρ v) column := regularVector_dotProduct ρ _

end

theorem hammingNorm_le_of_mem_sparseVector {ℓ κ : ℕ} {k : Str ℓ} (mem : k ∈ (sparseVector ℓ κ).support) :
    hammingNorm k ≤ κ := by
  obtain ⟨lists, rfl⟩ := mem_support_law.1 mem
  split
  next list _ =>
    calc _ ≤ #(univ.image fun j => (list j).val) :=
          card_le_card_of_injOn Fin.val (fun i one => by simpa using one) Fin.val_injective.injOn
      _ ≤ κ := card_image_le.trans (by simp)
  next => simp

end ConstantDepthEncryption
