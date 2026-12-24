import Shared.Quantum.Permutation.Central

/-! # Kim's estimate

On a common eigenvector of the central operators, `W` and `Wz z` just list marginals, up to a factor. If the vector has the
exact degree `t`, then `Wz z` lists those of size `t` or those of size `t + 1`. These are the two cases of
Transpositions.lean. -/

noncomputable section
namespace Shared.Quantum.Kim
open Matrix Finset IdealOracle Equiv
variable {X : Type} [Fintype X] [DecidableEq X] {x : X} {s t : ℕ} {c : ℝ} {ψ : Ket (Perm X)}

/-- The marginals at the databases in `S`, as a vector. -/
def listed (ψ : Ket (Perm X)) (S : Finset (Finset (X × X))) : Ket (Finset (X × X)) :=
  fun I => if I ∈ S then marginal (permutation X) ψ I else 0

/-- Its squared length. -/
def weight (ψ : Ket (Perm X)) (S : Finset (Finset (X × X))) : ℝ := ∑ I ∈ S, ‖marginal (permutation X) ψ I‖ ^ 2

theorem weight_nonneg (ψ : Ket (Perm X)) (S) : 0 ≤ weight ψ S := sum_nonneg fun _ _ => sq_nonneg _

theorem braket_listed (ψ : Ket (Perm X)) (S) (h : Ket (Finset (X × X))) :
    braket (listed ψ S) h = ∑ I ∈ S, star (marginal (permutation X) ψ I) * h I := by
  rw [braket_def, ← sum_subset (subset_univ S) fun I _ hI => by rw [listed, ite_eq_right hI, star_zero, zero_mul]]
  exact sum_congr rfl fun I hI => by rw [listed, ite_eq_left hI]

theorem cast_weight (ψ : Ket (Perm X)) (S) :
    (weight ψ S : ℂ) = ∑ I ∈ S, star (marginal (permutation X) ψ I) * marginal (permutation X) ψ I := by
  rw [weight, Complex.ofReal_sum]
  exact sum_congr rfl fun I _ => by rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl

theorem normSq_listed (ψ : Ket (Perm X)) (S) : normSq (listed ψ S) = weight ψ S := by
  rw [normSq, ← sum_subset (subset_univ S) fun I _ hI => by simp [listed, hI]]
  exact sum_congr rfl fun I hI => by rw [listed, ite_eq_left hI]

theorem HasLevel.leading_at (h : HasLevel (permutation X) ((permutation X).Defined (false, x)) s ψ) :
    leading (permutation X) ((permutation X).Defined (false, x)) *ᵥ ψ = listed ψ (withInput x s) := by
  classical
  ext I
  rw [h.leading_mulVec, listed]
  by_cases hI : (permutation X).IsDatabase I
  · exact if_congr (by rw [mem_withInput, defined_forward, inputs]; tauto) rfl rfl
  · simp only [marginal_of_not_isDatabase ψ hI, ite_self]

theorem HasLevel.leading_all (h : HasLevel (permutation X) (fun _ => True) t ψ) (x : X) :
    leading (permutation X) (fun _ => True) *ᵥ ψ = listed ψ (withInput x t ∪ withoutInput x t) := by
  ext I
  rw [h.leading_mulVec, listed]
  by_cases hI : (permutation X).IsDatabase I
  · exact if_congr (by rw [mem_union, mem_withInput, mem_withoutInput]; tauto) rfl rfl
  · simp only [marginal_of_not_isDatabase ψ hI, ite_self]

/-- The results of Transpositions.lean, added up over the real and the imaginary part. -/
theorem HasLevel.weights (h : HasLevel (permutation X) (fun _ => True) t ψ) (eigen : ∀ φ, ∑ y, ψ (φ * swap x y) = c * ψ φ) :
    (c + 1) * weight ψ (withInput x t) ≤ t * weight ψ (withInput x t) ∧
    weight ψ (withInput x t) = (Fintype.card X - t - c) * weight ψ (withoutInput x t) ∧
    (c = Fintype.card X - t →
      (c - t) * c * (c * weight ψ (withInput x (t + 1)) - weight ψ (withoutInput x t)) ≤ t * weight ψ (withoutInput x t)) := by
  have swaps (I) : ∑ y, marginal (permutation X) ψ (swapInputs x y I) = c * marginal (permutation X) ψ I := by
    have (y : X) : marginal (permutation X) ψ (swapInputs x y I) = marginal (permutation X) (fun φ => ψ (φ * swap x y)) I :=
      (relabeling (swap x y) 1).marginal ψ I
    simp only [this]
    simp only [marginal, dotProduct]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun φ _ => by rw [← mul_sum, eigen, mul_left_comm]
  have small (I) := above_eq_self.1 h.1 I trivial
  have re : EigenMarginals x t c fun I => (marginal (permutation X) ψ I).re :=
    ⟨fun z J => by rw [← Complex.re_sum, sum_marginal_insert], fun I => by rw [← Complex.re_sum, swaps]; simp,
      fun I hI => by simp [small I hI]⟩
  have im : EigenMarginals x t c fun I => (marginal (permutation X) ψ I).im :=
    ⟨fun z J => by rw [← Complex.im_sum, sum_marginal_insert], fun I => by rw [← Complex.im_sum, swaps]; simp,
      fun I hI => by simp [small I hI]⟩
  have parts (S) : weight ψ S = ∑ I ∈ S, (marginal (permutation X) ψ I).re ^ 2 + ∑ I ∈ S, (marginal (permutation X) ψ I).im ^ 2 := by
    rw [weight, ← sum_add_distrib]
    exact sum_congr rfl fun I _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [parts]
  exact ⟨by linarith [re.eigenvalue_le, im.eigenvalue_le], by linarith [re.weight_eq, im.weight_eq],
    fun hc => by linarith [re.next_weight_le hc, im.next_weight_le hc]⟩

/-- Decompressing at `x` keeps the marginals that have an entry there, and spreads the others evenly over the answers. -/
theorem HasLevel.decompress (h : HasLevel (permutation X) (fun _ => True) t ψ) {J : Finset (X × X)} {w : X}
    (hJ : (permutation X).IsDatabase J) (hx : x ∉ inputs J) (hw : w ∉ outputs J) :
    ((permutation X).compress (false, x) *ᵥ leading (permutation X) (fun _ => True) *ᵥ ψ) (insert (x, w) J) =
      (if #J + 1 = t then marginal (permutation X) ψ (insert (x, w) J) else 0) +
        ((√(Fintype.card X - #J : ℝ))⁻¹ : ℝ) * if #J = t then marginal (permutation X) ψ J else 0 := by
  have hz := mt defined_forward.1 hx
  refine (compress_mulVec_insert (O := permutation X) (a := w) (validAlong_leading _ ψ) hz
    (mem_answers.2 (isDatabase_insert hJ hx hw))).trans ?_
  rw [h.leading_mulVec, h.leading_mulVec, card_insert_entry hz, cast_card_answers_permutation hJ hz]
  simp only [true_and, permutation_entry_forward]

theorem HasLevel.braket_same (h : HasLevel (permutation X) (fun _ => True) t ψ) :
    braket (listed ψ (withInput x t)) ((permutation X).compress (false, x) *ᵥ leading (permutation X) (fun _ => True) *ᵥ ψ) =
      weight ψ (withInput x t) := by
  rw [braket_listed, cast_weight]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨hI, size, hx⟩ := mem_withInput.1 hI
  obtain ⟨w, J, rfl, hJ, hx, hw⟩ := exists_eq_insert hI hx
  rw [card_insert_of_notMem fun h => hx (mem_inputs.2 ⟨w, h⟩)] at size
  rw [h.decompress hJ hx hw, ite_eq_left size, ite_eq_right (by omega), mul_zero, add_zero]

theorem HasLevel.braket_next (h : HasLevel (permutation X) (fun _ => True) t ψ) :
    braket (listed ψ (withInput x (t + 1))) ((permutation X).compress (false, x) *ᵥ leading (permutation X) (fun _ => True) *ᵥ ψ) =
      ((√(Fintype.card X - t : ℝ))⁻¹ * weight ψ (withoutInput x t) : ℝ) := by
  rw [braket_listed, Complex.ofReal_mul, cast_weight, sum_withInput, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJ, size, hx⟩ := mem_withoutInput.1 hJ
  have total : ∑ w ∈ (outputs J)ᶜ, marginal (permutation X) ψ (insert (x, w) J) = marginal (permutation X) ψ J := by
    rw [← sum_marginal_insert _ ψ (false, x) J, answers_forward hJ hx]; rfl
  rw [sum_congr rfl fun w hw => by rw [h.decompress hJ hx (mem_compl.1 hw), ite_eq_right (by omega), ite_eq_left size, zero_add],
    ← sum_mul, ← star_sum, total, size, mul_left_comm]

theorem close_of_eigenvector (eigen : ∀ M, Central x M → ∃ a : ℝ, M *ᵥ ψ = a • ψ)
    (level : HasLevel (permutation X) (fun _ => True) t ψ) (ht : 4 * t ≤ Fintype.card X) :
    normSq ((permutation X).compress (false, x) *ᵥ embed (permutation X) (fun _ => True) *ᵥ ψ -
      embed (permutation X) ((permutation X).Defined (false, x)) *ᵥ ψ) ≤ 2 * (2 / Fintype.card X) * normSq ψ := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have ht : 4 * (t : ℝ) ≤ Fintype.card X := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have most {u v : ℝ} (h : Fintype.card X * (u - v) ≤ 2 * v) : u ≤ (1 + 2 / Fintype.card X) * v := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀' hN]; exact h
  obtain ⟨s, hs, level'⟩ := exists_hasLevel (fun s => eigen _ (central_above_at s))
    (above_defined_of_mem_degreeLE (false, x) (mem_degreeLE_of_above level.2) (Nat.lt_succ_self _))
  obtain ⟨c, hc⟩ := exists_swap_eigenvalue eigen
  obtain ⟨first, split, second⟩ := level.weights hc
  obtain ⟨g, hg⟩ := eigen _ central_gram
  obtain ⟨g', hg'⟩ := eigen _ central_gram_at
  -- Both vectors are multiples of lists of marginals, and both are as long as ψ.
  set p := (permutation X).compress (false, x) *ᵥ leading (permutation X) (fun _ => True) *ᵥ ψ with hp
  have hW : (permutation X).compress (false, x) *ᵥ embed (permutation X) (fun _ => True) *ᵥ ψ = (√g)⁻¹ • p := by
    rw [embed, polarPart_mulVec_of_eigenvector hg, real_smul_eq, real_smul_eq, mulVec_smul]
  have hWz : embed (permutation X) ((permutation X).Defined (false, x)) *ᵥ ψ = (√g')⁻¹ • listed ψ (withInput x s) := by
    rw [embed, polarPart_mulVec_of_eigenvector hg', level'.leading_at]
  have length : normSq ((√g)⁻¹ • p) = normSq ψ := by
    rw [← hW, (isUnitary_compress _ _).normSq_mulVec]; exact (embedding answer_injective).isIsometry.normSq_mulVec ψ
  have length' : normSq ((√g')⁻¹ • listed ψ (withInput x s)) = normSq ψ := by
    rw [← hWz]; exact ((embedding answer_injective).isIsometry_at (false, x)).normSq_mulVec ψ
  have total : normSq p = weight ψ (withInput x t) + weight ψ (withoutInput x t) := by
    rw [hp, (isUnitary_compress _ _).normSq_mulVec, level.leading_all x, normSq_listed]
    exact sum_union (disjoint_left.2 fun I h h' => (mem_withoutInput.1 h').2.2 (mem_withInput.1 h).2.2)
  have out := weight_nonneg ψ (withoutInput x t)
  by_cases zero : ψ = 0
  · simp [zero]
  rw [hW, hWz]
  obtain lt | rfl | rfl : s < t ∨ t = s ∨ s = t + 1 := by omega
  · exact (zero (level.1.symm.trans (above_of_mem_degreeLE (mem_degreeLE_of_above level'.2) lt))).elim
  · -- The entry at x is nearly always there already.
    have pos : 0 < weight ψ (withInput x t) := (weight_nonneg _ _).lt_of_ne' fun h =>
      zero (normSq_eq_zero.1 (by rw [← length', normSq_real_smul, normSq_listed, h, mul_zero]))
    have small : c + 1 ≤ t := le_of_mul_le_mul_right first pos
    refine normSq_smul_sub_smul_le (by positivity) (by positivity) (by positivity) length length' ?_ ?_
    · rw [re_braket_comm, level.braket_same, normSq_listed, Complex.ofReal_re]
    · rw [total, normSq_listed]
      exact most (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card X - 2 * t - 2 * c) out])
  · -- The entry at x is never there, and its answer is nearly uniform.
    have none : weight ψ (withInput x t) = 0 := sum_eq_zero fun I hI => by
      obtain ⟨-, size, hx⟩ := mem_withInput.1 hI
      simp [above_eq_self.1 level'.1 I (defined_forward.2 hx) (by omega)]
    rw [none, zero_add] at total
    have pos : weight ψ (withoutInput x t) ≠ 0 := fun h =>
      zero (normSq_eq_zero.1 (by rw [← length, normSq_real_smul, total, h, mul_zero]))
    have hc : c = Fintype.card X - t := by linarith [(mul_eq_zero.1 (split.symm.trans none)).resolve_right pos]
    have c0 : 0 < c := by linarith
    have rescale : (√g)⁻¹ • p = ((√g)⁻¹ * √c) • (√c)⁻¹ • p := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 c0).ne', mul_one]
    have even : normSq ((√c)⁻¹ • p) = c⁻¹ * weight ψ (withoutInput x t) := by
      rw [normSq_real_smul, total, inv_pow, Real.sq_sqrt c0.le]
    rw [rescale] at length ⊢
    rw [← normSq_neg, neg_sub]
    refine normSq_smul_sub_smul_le (by positivity) (by positivity) (by positivity) length' length ?_ ?_
    · rw [even, real_smul_eq, braket_smul_right, level.braket_next, ← Complex.ofReal_mul, Complex.ofReal_re, ← hc, ← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt c0.le]
    · rw [even, normSq_listed, mul_left_comm, le_inv_mul_iff₀ c0]
      have room : Fintype.card X * t ≤ 2 * ((c - t) * c) := by rw [hc]; nlinarith
      refine most (le_of_mul_le_mul_left ?_ (mul_pos (by linarith : 0 < c - t) c0))
      linarith [mul_le_mul_of_nonneg_left (second hc) hN.le, mul_le_mul_of_nonneg_right room out]

/-! ## All vectors -/

/-- The estimate for a forward query. -/
theorem normSq_defect_forward (x : X) (ht : 4 * t ≤ Fintype.card X)
    (ψ : Ket (Perm X)) : normSq (defect (permutation X) (false, x) t *ᵥ ψ) ≤ 2 * (2 / Fintype.card X) * normSq ψ := by
  refine normSq_mulVec_le_of_eigenvectors _ (Central x) (fun _ h => h.isHermitian) (fun _ _ h h' => h.comm _ h'.invariant)
    (fun _ h => h.comm _ (invariant_defect t)) (fun v eigen => ?_) ψ
  rw [defect, ← mulVec_mulVec, sub_mulVec (1 : Op (Perm X)), one_mulVec]
  obtain low | high := above_eq_zero_or_self (eigen _ (central_above (t + 1)))
  · obtain ⟨s, hs, level⟩ := exists_hasLevel (fun s => eigen _ (central_above s)) low
    rw [low, sub_zero, sub_mulVec, ← mulVec_mulVec]
    exact close_of_eigenvector eigen level (by omega)
  · rw [high, sub_self, mulVec_zero, normSq_zero]
    exact mul_nonneg (by positivity) (normSq_nonneg v)

/-- An inverse query is a forward query to the inverse permutation. -/
theorem normSq_defect (z : Bool × X) (ht : 4 * t ≤ Fintype.card X)
    (ψ : Ket (Perm X)) : normSq (defect (permutation X) z t *ᵥ ψ) ≤ 2 * (2 / Fintype.card X) * normSq ψ := by
  obtain ⟨_ | _, x⟩ := z
  · exact normSq_defect_forward x ht ψ
  · have := normSq_defect_forward x ht (ψ ∘ (inversion X).oracle)
    rwa [← (inversion_maps x).defect, submatrix_mulVec_equiv, normSq_comp_equiv, normSq_comp_equiv] at this

end Shared.Quantum.Kim
