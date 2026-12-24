import ThreeQueryLCC.Correctors.Readers

/-!
# Matrices with polynomial entries (Lemma 7.5)

Each row of the matrix is a weighted sum of terms, and each term is a product of two readable halves. Dividing its
weight equally between the two orders of the halves makes the blocks symmetric. The noise is bounded if no column has
much weight (Columns), and no half overlaps much with the other terms of its row (Degrees).
-/

namespace ThreeQueryLCC.Correctors

open Matrix Finset

variable {X P U m m' Term : Type} [Fintype U] [Fintype m] [Fintype m'] [DecidableEq m'] [Fintype Term]

/-- Schur's test: a combination of vectors is short if each has a small total overlap with the others. -/
theorem schur_test {c : Term → ℝ} (hc : ∀ t, 0 ≤ c t) {w : Term → U → ℝ} {D : ℝ}
    (h : ∀ t, ∑ t', c t' * |w t ⬝ᵥ w t'| ≤ D) (v : Term → ℝ) :
    l2Norm (∑ t, (c t * v t) • w t) ^ 2 ≤ D * ∑ t, c t * v t ^ 2 := by
  let half (t t') := c t * v t ^ 2 * (c t' * |w t ⬝ᵥ w t'|) / 2
  calc _ = ∑ t, ∑ t', c t * c t' * (v t * v t' * (w t ⬝ᵥ w t')) := by
        rw [← dotProduct_self_eq_l2Norm_sq, sum_dotProduct]
        simp only [dotProduct_sum, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ t, ∑ t', (half t t' + half t' t) := sum_le_sum fun t _ => sum_le_sum fun t' _ => by
        have amgm : v t * v t' * (w t ⬝ᵥ w t') ≤ (v t ^ 2 + v t' ^ 2) / 2 * |w t ⬝ᵥ w t'| := by
          refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
          exact abs_le.2 ⟨by nlinarith [sq_nonneg (v t + v t')], by nlinarith [sq_nonneg (v t - v t')]⟩
        refine (mul_le_mul_of_nonneg_left amgm (mul_nonneg (hc t) (hc t'))).trans_eq ?_
        simp only [half, dotProduct_comm (w t') (w t)]
        ring
    _ = ∑ t, c t * v t ^ 2 * ∑ t', c t' * |w t ⬝ᵥ w t'| := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun t t' => half t' t)]
        simp only [← sum_add_distrib, half, add_halves, Finset.mul_sum]
    _ ≤ ∑ t, c t * v t ^ 2 * D :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (mul_nonneg (hc t) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- **Lemma 7.5.** The term `t` has the halves `α t` and `β t`, lies in the column `col t`, and has the weight `c i t`
in the row `i`. -/
theorem Readable.isQuadratic {y : X → P → ℝ} {k : P → P → ℝ} {L B D : ℝ} (h : Readable y L k) {c : m → Term → ℝ}
    {col : Term → m'} (α β : Term → P) (hc : ∀ i t, 0 ≤ c i t) (hD : 0 ≤ D)
    (columns : ∀ j, ∑ i, ∑ t, (if col t = j then c i t else 0) ≤ B)
    (degrees : ∀ i ξ, ∑ t, c i t * k ξ (α t) ≤ D) (degrees' : ∀ i ξ, ∑ t, c i t * k ξ (β t) ≤ D) :
    IsQuadratic (fun x => of fun i j => ∑ t, if col t = j then c i t * (y x (α t) * y x (β t)) else 0) L (D * B) := by
  obtain ⟨U, _, O, size, mean, overlap⟩ := h
  let both (t) := (2 : ℝ)⁻¹ • (O.op (α t) (β t) + O.op (β t) (α t))
  refine ⟨U, _, ⟨O.state, fun i j => ∑ t, (if col t = j then c i t else 0) • both t, O.unit, fun i j => ?_,
    fun x i j => ?_⟩, size, fun x v => (sub_le_self _ (dotProduct_self_nonneg _)).trans ?_⟩
  · simp only [Matrix.IsSymm, both, transpose_sum, transpose_smul, transpose_add, O.transpose, add_comm]
  · simp only [Reader.mean] at mean
    simp only [both, sum_mulVec, smul_mulVec, add_mulVec, dotProduct_sum, dotProduct_smul, dotProduct_add, mean,
      smul_eq_mul, of_apply]
    exact sum_congr rfl fun t _ => by split_ifs <;> ring
  have row (i) (α β : Term → P) (degrees : ∀ ξ, ∑ t, c i t * k ξ (α t) ≤ D) :=
    schur_test (hc i) (w := fun t => O.op (α t) (β t) *ᵥ O.state x) (fun t => (sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (overlap ..) (hc i t')).trans (degrees (α t))) fun t => v (col t)
  calc _ ≤ ∑ i, D * ∑ t, c i t * v (col t) ^ 2 := sum_le_sum fun i _ => by
        have image : ∑ j, v j • (∑ t, (if col t = j then c i t else 0) • both t) *ᵥ O.state x =
            (2 : ℝ)⁻¹ • (∑ t, (c i t * v (col t)) • O.op (α t) (β t) *ᵥ O.state x +
              ∑ t, (c i t * v (col t)) • O.op (β t) (α t) *ᵥ O.state x) := by
          simp only [sum_mulVec, smul_mulVec, ← sum_add_distrib, Finset.smul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_eq_single (col t) (fun j _ ne => by simp [ne.symm]) (by simp)]
          ext k
          simp [both, smul_mulVec, add_mulVec]
          ring
        rw [Realization.image, image, dotProduct_self_eq_l2Norm_sq, l2Norm_real_smul, mul_pow, sq_abs]
        grw [l2Norm_add_sq_le, row i α β (degrees i), row i β α (degrees' i)]
        linarith
    _ = D * ∑ j, (∑ i, ∑ t, if col t = j then c i t else 0) * v j ^ 2 := by
        simp only [← Finset.mul_sum, Finset.sum_mul]
        rw [sum_comm (γ := m')]
        exact congrArg _ (sum_congr rfl fun i _ => by rw [sum_comm]; simp)
    _ ≤ D * ∑ j, B * v j ^ 2 := by gcongr with j; exact columns j
    _ = _ := by simp only [dotProduct, ← Finset.mul_sum, sq, mul_assoc]

end ThreeQueryLCC.Correctors
