import PolynomialFactoring.Mixing.Rigidity

/-!
# Invariant matrices have small eigenvalues

An invariant positive matrix has few eigenvalues above about `n ^ (-1/3)` of its trace, so their eigenvectors span a
small invariant subspace. By Proposition 11.4, these eigenvectors are constant on types.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

open scoped Matrix ComplexOrder

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Coding Ω A] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}
  [M.Short 150 A] [M.Short 150 B] {b : B}

local notation "ν" => grain Ω

/-- An eigenvector of an invariant positive matrix is invariant if its eigenvalue is more than `2 n ^ (-1/3)` of the
trace. The factor two is for the real dimension of a complex space. -/
theorem invariant_of_large_eigenvalue (deep : 2 * rounds Ω ≤ M.depth) {𝕜 : Type} [RCLike 𝕜] {G : Matrix A A 𝕜}
    (h : M.Invariant b fun p : A × A => G p.1 p.2) (positive : G.PosSemidef) {v : A → 𝕜} {μ : ℝ}
    (eigen : G *ᵥ v = μ • v) (large : 2 * RCLike.re G.trace < ν ^ 20 * μ) : M.Invariant b v := by
  have hermitian := positive.isHermitian
  -- The projection onto the eigenvalues from `μ` up is invariant, and has small rank.
  obtain ⟨E, hE⟩ : ∃ E, E = cfc (fun t : ℝ => if μ ≤ t then 1 else 0) G := ⟨_, rfl⟩
  have projection : IsStarProjection E := hE ▸ hermitian.isProjection_cfc _
  have entries : M.Invariant b fun p : A × A => E p.1 p.2 := hE ▸ h.cfc hermitian _
  have fixed : E *ᵥ v = v := by rw [hE, hermitian.cfc_mulVec eigen, ite_eq_left le_rfl, one_smul]
  rw [← hermitian.sum_eigenvalues] at large
  have dimension : E.rank * μ ≤ ∑ i, hermitian.eigenvalues i := by
    rw [hE, (hermitian.isDiagonalization.cfc _).rank_eq, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun i hi => by simpa using hi).trans
      (sum_le_sum_of_subset_of_nonneg (f := hermitian.eigenvalues) (subset_univ _) fun i _ _ =>
        positive.eigenvalues_nonneg i)
  have pos : 0 ≤ μ := by
    have := sum_nonneg fun i (_ : i ∈ univ) => positive.eigenvalues_nonneg i
    exact le_of_mul_le_mul_right (by linarith only [this, large]) (pow_pos M.grain_pos 20)
  obtain ⟨W, -, factor⟩ := projection.exists_isometry
  have small : Fintype.card (Fin E.rank ⊕ Fin E.rank) < ν ^ 20 := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact lt_of_mul_lt_mul_right (by linarith only [dimension, large]) pos
  -- The rows of an orthonormal basis of the subspace, as real vectors.
  let φ (x : A) : Fin E.rank ⊕ Fin E.rank → ℝ := Sum.elim (fun k => RCLike.re (W x k)) fun k => RCLike.im (W x k)
  have gram (x y : A) : φ x ⬝ᵥ φ y = RCLike.re (E x y) := by
    rw [← congrFun (congrFun factor x) y]
    simp [φ, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, map_sum, sum_add_distrib]
  intro x y same
  have rows : φ x = φ y := rigid deep small b φ (by simp only [gram]; invariant) same
  have rows (k : Fin E.rank) : W x k = W y k := RCLike.ext (congrFun rows (.inl k)) (congrFun rows (.inr k))
  have expand : W *ᵥ Wᴴ *ᵥ v = v := by rw [Matrix.mulVec_mulVec, factor, fixed]
  rw [← congrFun expand x, ← congrFun expand y]
  exact congrArg (· ⬝ᵥ Wᴴ *ᵥ v) (funext rows)

/-- For an invariant family of functions on one type, each with sum zero, the square of the operator norm is at most
`2 n ^ (-1/3)` of the sum of the squares of all values. -/
theorem norm_le_of_balanced [Fintype C] [M.Short 150 C] (deep : 2 * rounds Ω ≤ M.depth) {f : C → A → ℝ}
    (h : M.Invariant b fun p : C × A => f p.1 p.2) {o : A} (support : ∀ t x, x ∉ M.tp o b → f t x = 0)
    (balanced : ∀ t, ∑ x, f t x = 0) (v : A → ℝ) :
    ν ^ 20 * ∑ t, (∑ x, f t x * v x) ^ 2 ≤ 2 * (∑ t, ∑ x, f t x ^ 2) * ∑ x, v x ^ 2 := by
  obtain ⟨G, positive, entry⟩ : ∃ G : Matrix A A ℝ, G.PosSemidef ∧ ∀ x y, G x y = ∑ t, f t x * f t y :=
    ⟨_, Matrix.posSemidef_conjTranspose_mul_self (Matrix.of f), fun _ _ => rfl⟩
  have form (v : A → ℝ) : RCLike.re (star v ⬝ᵥ G *ᵥ v) = ∑ t, (∑ x, f t x * v x) ^ 2 := by
    change ∑ x, v x * ∑ y, G x y * v y = _
    simp only [sq]
    rw [inner_sum_sum]
    simp only [entry, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have trace : RCLike.re G.trace = ∑ t, ∑ x, f t x ^ 2 := by
    change ∑ x, G x x = _
    simp only [entry, sq]
    exact sum_comm
  have hermitian := positive.isHermitian
  have diagonal := hermitian.isDiagonalization
  -- An eigenvector with a larger eigenvalue would be constant on the type, and so orthogonal to the family.
  have small (i : A) : ν ^ 20 * hermitian.eigenvalues i ≤ 2 * ∑ t, ∑ x, f t x ^ 2 := by
    refine le_of_not_gt fun large => ?_
    let u := hermitian.eigenvectorsᵀ i
    have constant : M.Invariant b u := invariant_of_large_eigenvalue deep (by simp only [entry]; invariant) positive
      (diagonal.mulVec_col i) (trace ▸ large)
    have orthogonal (t : C) : ∑ x, f t x * u x = 0 := by
      rw [← zero_mul (u o), ← balanced t, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases inside : x ∈ M.tp o b
      · rw [constant (mem_tp.1 inside)]
      · rw [support t x inside, zero_mul, zero_mul]
    rw [← diagonal.re_col_dotProduct_mulVec i, form, sum_eq_zero (f := fun t => (∑ x, f t x * u x) ^ 2)
      fun t _ => by rw [orthogonal]; ring, mul_zero] at large
    exact large.not_ge (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have length : ∑ x, v x ^ 2 = ∑ x, ‖v x‖ ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
  rw [← form, diagonal.re_dotProduct_mulVec_eq, length, ← diagonal.sum_norm_sq, mul_sum, mul_sum _ _ (2 * _)]
  exact sum_le_sum fun i _ => (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (small i) (sq_nonneg _))

end PolynomialFactoring.Coloring
