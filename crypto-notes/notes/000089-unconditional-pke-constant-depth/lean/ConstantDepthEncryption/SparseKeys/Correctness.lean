import ConstantDepthEncryption.SparseKeys.Basic
import ConstantDepthEncryption.Statements.SparseKeys
import Shared.Probability.RandomLinear

/-!
# Why Alice can decrypt

In both schemes the secret key lies in the kernel of the public key. So every sum of rows is orthogonal to it, and drops out when
Alice takes her inner product.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset Matrix

/-- A vector of the kernel is orthogonal to every sum of rows. -/
theorem dotProduct_vecMul_of_kernel {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι κ F2} {k : κ → F2}
    (kernel : A *ᵥ k = 0) (z : ι → F2) : k ⬝ᵥ z ᵥ* A = 0 := by
  rw [dotProduct_comm, ← dotProduct_mulVec, kernel, dotProduct_zero]

/-! ## One secret column in each block -/

section
variable {w : ℕ} {P : Type} [Fintype P] [Nonempty P] [DecidableEq P] {keys : Matrix (Fin w × P) (Fin w × P) F2 × (Fin w → P)}

/-- The planted columns sum to zero. -/
theorem blockScheme_kernel (mem : keys ∈ (blockScheme w P).gen.support) : keys.1 *ᵥ regularVector keys.2 = 0 :=
  ((Law.mem_support_cond (pr_unif_pos ⟨(0, keys.2), zero_mulVec _⟩)).1 mem).2

/-- What is left of the ciphertext is Bob's bit on the first block, and that block has exactly one planted column. -/
theorem blockScheme_error [NeZero w] (mem : keys ∈ (blockScheme w P).gen.support) (b : Bool) :
    (blockScheme w P).error keys b = 0 := by
  refine (unif (Fin w → P)).pr_eq_zero fun ρ => not_not.2 (congrArg some ?_)
  rw [dotProduct_add, dotProduct_vecMul_of_kernel (blockScheme_kernel mem), regularVector_dotProduct]
  cases b <;> simp

theorem blockScheme_correct [NeZero w] : (blockScheme w P).Correct 0 :=
  fun b => Law.ex_le_const_support _ fun _ mem => (blockScheme_error mem b).le

end

/-! ## The candidate -/

/-- The secret key of the candidate is a nonzero sparse vector in the kernel of the public key. -/
theorem candidate_keys {ℓ κ R : ℕ} {keys : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F2 × Str (ℓ + 1)}
    (mem : keys ∈ (candidate ℓ κ R).gen.support) : keys.1 *ᵥ keys.2 = 0 ∧ keys.2 ≠ 0 ∧ hammingNorm keys.2 ≤ κ + 1 := by
  obtain ⟨A, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨k, sparse, rfl⟩ := Law.mem_support_map.1 mem
  refine ⟨funext fun i => ?_, fun zero => by simpa using congrFun zero (Fin.last ℓ), ?_⟩
  · simpa [mulVec, dotProduct, Fin.sum_univ_castSucc] using CharTwo.add_self_eq_zero (A i ⬝ᵥ k)
  · simpa [hammingNorm_eq_sum, Fin.sum_univ_castSucc] using hammingNorm_le_of_mem_sparseVector sparse

/-- **Proposition 13.5 (ii).** The inner products are all zero for an encryption of 0, and are independent uniform bits for an
encryption of 1. -/
theorem candidate_correct : Statements.CandidateCorrect := by
  intro ℓ κ R keys mem
  obtain ⟨kernel, nonzero, -⟩ := candidate_keys mem
  constructor
  · simp [Encryption.error, candidate, Law.iid, Law.pi_map, dotProduct_vecMul_of_kernel kernel]
  · have half : (unif (Str (ℓ + 1))).pr (¬keys.2 ⬝ᵥ · = 1) = 1 / 2 := by
      have uniform : (law fun y : Str (ℓ + 1) => keys.2 ⬝ᵥ y) = unif F2 := law_dotProduct nonzero
      rw [Law.pr_not, pr_eq_of_unif uniform]
      norm_num
    calc _ = ((unif (Str (ℓ + 1))).iid (Fin R)).pr fun y => ∀ i, ¬keys.2 ⬝ᵥ y i = 1 := Law.pr_congr _ (by simp [candidate])
      _ = 1 / 2 ^ R := by rw [Law.pr_iid_forall _ (¬keys.2 ⬝ᵥ · = 1), half, Fintype.card_fin, _root_.one_div_pow]

end ConstantDepthEncryption
