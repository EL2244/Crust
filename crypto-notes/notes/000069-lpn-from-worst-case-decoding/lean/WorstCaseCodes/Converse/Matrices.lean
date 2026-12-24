import WorstCaseCodes.Definitions

/-! # The two matrices of Section 4 -/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Matrix

/-- The matrix `L` with ones on and below the diagonal. It takes a vector to the list of its partial sums. -/
def partialSums (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) F2 := of fun i j => if j ≤ i then 1 else 0

/-- The symmetric matrices, as a group under addition. -/
def symmetricMatrices (ℓ : ℕ) : AddSubgroup (Matrix (Fin ℓ) (Fin ℓ) F2) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := IsSymm.add
  neg_mem' := IsSymm.neg

abbrev SymmetricMatrix (ℓ : ℕ) : Type := symmetricMatrices ℓ

/-- A uniform symmetric matrix. -/
def randomSymmetric (ℓ : ℕ) : Law (Matrix (Fin ℓ) (Fin ℓ) F2) := law fun S : SymmetricMatrix ℓ => S.val

end WorstCaseCodes
