import DegreeFalls.Definitions

/-!
# Left and right kernel vectors together (Appendix A)

The cancellation in degree `6` that lies outside the model. That it is a degree fall is an experimental finding of the
paper, and is not proved here.
-/

namespace DegreeFalls
open Finset Matrix
open MvPolynomial (aeval esymm psum mul_esymm_eq_sum)

variable {m n : ℕ}

/-- The second elementary symmetric polynomial: the sum of `aᵢ aⱼ` over the pairs `i < j`. -/
noncomputable def pairs {R : Type} [CommRing R] (a : Fin n → R) : R := aeval a (esymm (Fin n) R 2)

/-- Newton's identity. -/
private theorem two_mul_pairs (a : Fin n → ℤ) : 2 * pairs a = (∑ i, a i) ^ 2 - ∑ i, a i ^ 2 := by
  simpa [pairs, psum, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, ← sq, sub_eq_add_neg] using
    congrArg (aeval a) (mul_esymm_eq_sum (Fin n) ℤ 2)

/-- That polynomial in the entries of a matrix, expanded once by rows and once by columns. -/
private theorem by_rows_eq_by_columns (t : Fin m → Fin n → ℤ) :
    pairs (fun i => ∑ j, t i j) + ∑ i, pairs (t i) = pairs (fun j => ∑ i, t i j) + ∑ j, pairs (t · j) := by
  refine mul_left_cancel₀ two_ne_zero ?_
  simp only [mul_add, mul_sum, two_mul_pairs, sum_sub_distrib, sub_add_sub_cancel]
  rw [sum_comm, sum_comm (f := fun i j => t i j ^ 2)]

/-- **The identity of Appendix A.** With `A = T(x)`, one reads off the formula that the left side is a sum of multiples
of the equations `Ay` and `zᵀA`, of total degree at most `6`, while the right side has total degree at most `5`. -/
theorem both_kernels (A : Matrix (Fin m) (Fin n) 𝔽₂) (y : Fin n → 𝔽₂) (z : Fin m → 𝔽₂) :
    pairs (fun i => z i * (A *ᵥ y) i) + pairs (fun j => y j * (z ᵥ* A) j) =
      ∑ i, z i * pairs (fun j => y j * A i j) + ∑ j, y j * pairs fun i => z i * A i j := by
  have cast {n} (a : Fin n → ℤ) : ((pairs a : ℤ) : 𝔽₂) = pairs fun i => (a i : 𝔽₂) := by simp [pairs, esymm]
  have factor {n} (c : 𝔽₂) (a : Fin n → 𝔽₂) : pairs (fun i => c * a i) = c * pairs a := by
    simp only [pairs, esymm, map_sum, mul_sum]
    exact sum_congr rfl fun s hs => by simp [prod_mul_distrib, (mem_powersetCard.1 hs).2]
  choose t ht using fun i j => ZMod.intCast_surjective (z i * (y j * A i j))
  have rows (i) : ∑ j, (t i j : 𝔽₂) = z i * (A *ᵥ y) i := by simp only [ht, mulVec, dotProduct, mul_sum, mul_comm (y _)]
  have columns (j) : ∑ i, (t i j : 𝔽₂) = y j * (z ᵥ* A) j := by
    simp only [ht, vecMul, dotProduct, mul_sum, mul_left_comm (z _) (y _)]
  have in_row (i) : pairs (fun j => (t i j : 𝔽₂)) = z i * pairs fun j => y j * A i j := by simp only [ht, factor]
  have in_column (j) : pairs (fun i => (t i j : 𝔽₂)) = y j * pairs fun i => z i * A i j := by
    simp only [ht, mul_left_comm (z _) (y _), factor]
  have := congrArg (Int.cast (R := 𝔽₂)) (by_rows_eq_by_columns t)
  simp only [Int.cast_add, Int.cast_sum, cast, rows, columns, in_row, in_column] at this
  exact (by decide : ∀ a b c d : 𝔽₂, a + c = b + d → a + b = c + d) _ _ _ _ this

end DegreeFalls
