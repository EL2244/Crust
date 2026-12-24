import EquivalenceEncryption.Background.Codes

/-! # There are many self-dual codes

If `4 ∣ n`, then `𝔽ⁿ` is hyperbolic: it has a basis made of two self-orthogonal halves `P` and `Q` that are dual to each other.
Each skew-symmetric matrix `L` then gives a different self-dual code, spanned by the rows of `P + L Q`. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix LinearCode
variable {p : OddPrime} {n k : ℕ} {C : Code p n}

/-- Since `-1` is a sum of two squares, there is a matrix of any even size with `J Jᵀ = -1`. -/
theorem exists_mul_transpose_eq_neg_one (p : OddPrime) (even : 2 ∣ k) : ∃ J : Table p k, J * Jᵀ = -1 := by
  obtain ⟨t, rfl⟩ := even
  obtain ⟨a, b, h⟩ : ∃ a b : 𝔽 p, a * a + b * b = -1 := by simpa [sq] using ZMod.sq_add_sq p.val (-1)
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) (𝔽 p), J * Jᵀ = -1 := by
    refine ⟨fromBlocks (a • 1) (b • 1) (-b • 1) (a • 1), ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← add_smul]
    simp [h, add_comm (b * b), mul_comm b a, ← fromBlocks_one, fromBlocks_neg]
  let e : Fin (2 * t) ≃ Fin t ⊕ Fin t := (finCongr (by omega)).trans finSumFinEquiv.symm
  exact ⟨J.submatrix e e, by simp [hJ, submatrix_neg]⟩

/-- The space of even dimension `2 k` is hyperbolic if `k` is even too. -/
theorem exists_hyperbolic_basis (p : OddPrime) (even : 2 ∣ k) :
    ∃ P Q : Matrix (Fin k) (Fin (2 * k)) (𝔽 p), P * Pᵀ = 0 ∧ Q * Qᵀ = 0 ∧ P * Qᵀ = 1 := by
  obtain ⟨J, hJ⟩ := exists_mul_transpose_eq_neg_one p even
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k := (finCongr (by omega)).trans finSumFinEquiv.symm
  have product (X Y : Table p k) : (fromCols 1 X).submatrix id e * ((fromCols 1 Y).submatrix id e)ᵀ = 1 + X * Yᵀ := by
    rw [transpose_submatrix, submatrix_mul_equiv, transpose_fromCols, fromCols_mul_fromRows]
    simp
  refine ⟨(fromCols 1 J).submatrix id e, (2 : 𝔽 p)⁻¹ • (fromCols 1 (-J)).submatrix id e, ?_, ?_, ?_⟩
  · rw [product, hJ, add_neg_cancel]
  · rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, product]
    simp [hJ]
  · rw [transpose_smul, Matrix.mul_smul, product, transpose_neg, Matrix.mul_neg, hJ, neg_neg, ← two_smul (𝔽 p),
      inv_smul_smul₀ two_ne_zero]

/-- Two generator matrices span orthogonal codes exactly when `G Hᵀ = 0`. -/
theorem ofGenerator_le_dual_iff {G H : Matrix (Fin k) (Fin n) (𝔽 p)} : ofGenerator H ≤ dual (ofGenerator G) ↔ G * Hᵀ = 0 := by
  rw [dual_ofGenerator, ofGenerator, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h => Matrix.ext fun i j => congrFun (h j : G *ᵥ H j = 0) i,
    fun h j => show G *ᵥ H j = 0 from funext fun i => congrFun₂ h i j⟩

/-- There are `p ^ C(k, 2)` skew-symmetric matrices: the entries below the diagonal are free. -/
theorem pow_le_card_skew (p : OddPrime) (k : ℕ) : p.val ^ k.choose 2 ≤ Nat.card {L : Table p k // Lᵀ = -L} := by
  let lower (x : ∀ i : Fin k, Fin i → 𝔽 p) : Table p k := of fun i j => if h : j.val < i.val then x i ⟨j, h⟩ else 0
  refine le_of_eq_of_le ?_ (Nat.card_le_card_of_injective (fun x => ⟨lower x - (lower x)ᵀ, by simp⟩)
    fun x y same => funext₂ fun i j => ?_)
  · simp [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]
  · simpa only [lower, Matrix.sub_apply, transpose_apply, of_apply, dite_eq_left j.2, dite_eq_right (Nat.lt_asymm j.2), sub_zero] using
      congrFun₂ (Subtype.mk.inj same) i ⟨j, j.2.trans i.2⟩

/-- **There are at least `p ^ C(n/2, 2)` self-dual codes of length `n`,** which is about `p ^ (n² / 8)`. -/
theorem pow_le_card_selfDual (p : OddPrime) (even : 2 ∣ k) : p.val ^ k.choose 2 ≤ Nat.card {C : Code p (2 * k) // SelfDual C} := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_hyperbolic_basis p even
  have hQP : Q * Pᵀ = 1 := by simpa using congrArg transpose hPQ
  have orthogonal (L L' : Table p k) : ofGenerator (P + L' * Q) ≤ dual (ofGenerator (P + L * Q)) ↔ L + L'ᵀ = 0 := by
    rw [ofGenerator_le_dual_iff]
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc P, ← Matrix.mul_assoc Q, hP, hQ, hPQ, hQP]
  have dimension (L : Table p k) : dim (ofGenerator (P + L * Q)) = k := by
    rw [ofGenerator_eq_range, dim, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    refine Function.LeftInverse.injective (g := (· ᵥ* Qᵀ)) fun x => ?_
    simp only [vecMulLinear_apply, vecMul_vecMul]
    simp [Matrix.add_mul, Matrix.mul_assoc, hPQ, hQ]
  have selfDual (L : {L : Table p k // Lᵀ = -L}) : SelfDual (ofGenerator (P + L.val * Q)) := by
    refine (Submodule.eq_of_le_of_finrank_le ((orthogonal _ _).2 (by simp [L.2])) ?_).symm
    have sum := dim_add_dim_dual (ofGenerator (P + L.val * Q))
    have half := dimension L.val
    simp only [dim, Fintype.card_fin] at sum half
    omega
  refine (pow_le_card_skew p k).trans (Nat.card_le_card_of_injective (fun L => ⟨_, selfDual L⟩) fun L L' same => ?_)
  have zero := (orthogonal L L').1 ((Subtype.mk.inj same).ge.trans (Eq.ge (selfDual L)))
  rw [L'.2, add_neg_eq_zero] at zero
  exact Subtype.ext zero

theorem exists_selfDual (p : OddPrime) (four : 4 ∣ n) : ∃ C : Code p n, SelfDual C := by
  obtain ⟨k, even, rfl⟩ : ∃ k, 2 ∣ k ∧ n = 2 * k := ⟨n / 2, by omega⟩
  exact nonempty_subtype.1 (Nat.card_pos_iff.1 ((Nat.pow_pos p.prime.pos).trans_le (pow_le_card_selfDual p even))).1

theorem mem_support_uniformSelfDual (four : 4 ∣ n) : C ∈ (uniformSelfDual p n).support ↔ SelfDual C :=
  (Law.mem_support_cond (pr_unif_pos (exists_selfDual p four))).trans (and_iff_right (mem_support_unif C))

end EquivalenceEncryption
