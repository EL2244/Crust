import TensorIsomorphism.Basic.LinearAlgebra

/-!
# Generator matrices form a ladder (Section 2 and Example 8.1)

Bob watches the weight of his codeword `w M`. Masks preserve it, and each of his choices clears one position.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix Finset

variable {F : GF} {k n : ℕ}

/-! ## Masks -/

namespace Monomial

theorem matrix_apply (Q : Monomial F n) (i j : Fin n) : Q.matrix i j = if Q.1 i = j then (Q.2 j).val else 0 := by
  simp [Monomial.matrix]

theorem vecMul_matrix (x : Fin n → F) (Q : Monomial F n) (j : Fin n) : (x ᵥ* Q.matrix) j = x (Q.1.symm j) * Q.2 j := by
  simp [Monomial.matrix, ← vecMul_vecMul, vecMul_permMatrix, vecMul_diagonal]

theorem mul_matrix (M : Mat F k n) (Q : Monomial F n) (i : Fin k) (j : Fin n) :
    (M * Q.matrix) i j = M i (Q.1.symm j) * Q.2 j :=
  vecMul_matrix (M i) Q j

theorem hammingNorm_vecMul (x : Fin n → F) (Q : Monomial F n) : hammingNorm (x ᵥ* Q.matrix) = hammingNorm x :=
  card_equiv Q.1.symm (by simp [vecMul_matrix])

theorem vecMul_injective (Q : Monomial F n) : Function.Injective Q.matrix.vecMulLinear :=
  (injective_iff_map_eq_zero _).2 fun x zero =>
    hammingNorm_eq_zero.1 ((hammingNorm_vecMul x Q).symm.trans (hammingNorm_eq_zero.2 zero))

/-- The product of two monomial maps. -/
def comp (Q Q' : Monomial F n) : Monomial F n := (Q'.1 * Q.1, fun j => Q.2 (Q'.1.symm j) * Q'.2 j)

theorem matrix_comp (Q Q' : Monomial F n) : (Q.comp Q').matrix = Q.matrix * Q'.matrix := by
  ext i j
  rw [mul_matrix]
  by_cases h : Q'.1 (Q.1 i) = j <;> simp [comp, matrix_apply, Equiv.eq_symm_apply, h]

theorem comp_injective (Q : Monomial F n) : Q.comp.Injective := by
  rintro ⟨π, d⟩ ⟨π', d'⟩ eq
  obtain rfl : π = π' := mul_right_cancel (congrArg Prod.fst eq)
  exact Prod.ext rfl (funext fun j => mul_left_cancel (congrFun (congrArg Prod.snd eq) j))

end Monomial

theorem maskMatrix_eq (g : GLn F k × Monomial F n) (M : Mat F k n) : maskMatrix g M = g.1.val * M * g.2.matrix := rfl

theorem maskMatrix_erases (h : GLn F k × Monomial F n) (M : Mat F k n) :
    law (maskMatrix · (maskMatrix h M)) = law (maskMatrix · M) :=
  erases_of_product (Prod.map (· * h.1) h.2.comp) ((mul_left_injective h.1).prodMap h.2.comp_injective) fun g => by
    simp only [maskMatrix_eq, Prod.map_fst, Prod.map_snd, Monomial.matrix_comp, Units.val_mul, Matrix.mul_assoc]

theorem inv_mul_maskMatrix (g : GLn F k × Monomial F n) (M : Mat F k n) :
    g.1⁻¹.val * maskMatrix g M = M * g.2.matrix := by
  rw [maskMatrix_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem maskMatrix_invariant (g : GLn F k × Monomial F n) :
    (unif (Mat F k n)).map (maskMatrix g) = unif (Mat F k n) := by
  refine unif_map_of_injective fun M M' eq => ?_
  have same : M * g.2.matrix = M' * g.2.matrix := by rw [← inv_mul_maskMatrix, eq, inv_mul_maskMatrix]
  ext i j
  simpa [Monomial.mul_matrix] using congrFun (congrFun same i) (g.2.1 j)

/-! ## Steering -/

/-- The witness is nonzero, and its codeword has weight at most `t`. -/
def WeightAtMost (t : ℕ) (M : Mat F k n) (w : Fin k → F) : Prop := w ≠ 0 ∧ hammingNorm (w ᵥ* M) ≤ t

theorem WeightAtMost.mask {t : ℕ} {M : Mat F k n} {w : Fin k → F} (h : WeightAtMost t M w)
    (g : GLn F k × Monomial F n) : WeightAtMost t (maskMatrix g M) (w ᵥ* g.1⁻¹.val) := by
  refine ⟨fun zero => h.1 ?_,
    by rw [vecMul_vecMul, inv_mul_maskMatrix, ← vecMul_vecMul, g.2.hammingNorm_vecMul]; exact h.2⟩
  simpa only [vecMul_vecMul, Units.inv_mul, vecMul_one, zero_vecMul] using congrArg (· ᵥ* g.1.val) zero

/-- Bob starts with a codeword that vanishes on the first `k - 1` positions. -/
theorem weight_top (pos : 1 ≤ k) (M : Mat F k n) :
    WeightAtMost (n - k + 1) M (orthogonalTo (fun u : Fin (k - 1) => column M u) 1 0) := by
  have inverse := orthogonalTo_mul_genInverse (r := 1) (fun u : Fin (k - 1) => column M u) (by omega)
  have orthogonal := orthogonalTo_mulVec (fun u : Fin (k - 1) => column M u) 1
  generalize orthogonalTo (fun u : Fin (k - 1) => column M u) 1 = U at inverse orthogonal
  have late (j : Fin n) (early : j.val < k - 1) : (U 0 ᵥ* M) j = 0 := by
    simpa [mulVec, vecMul, dotProduct, column] using congrFun (orthogonal ⟨j, early⟩) 0
  refine ⟨fun zero => by simpa [Matrix.mul_apply, zero] using congrFun (congrFun inverse 0) 0, ?_⟩
  calc hammingNorm (U 0 ᵥ* M)
    _ ≤ #(univ.filter fun j : Fin n => j.val < k - 1)ᶜ :=
      card_le_card fun j hj => mem_compl.2 fun early => (mem_filter.1 hj).2 (late j (mem_filter.1 early).2)
    _ ≤ n - k + 1 := by rw [card_compl, Fin.card_filter_val_lt, Fintype.card_fin]; omega

/-- One of the `q + 1` combinations of two columns is orthogonal to `w`. -/
theorem dotProduct_combine (w f₁ f₂ : Fin k → F) : w ⬝ᵥ combine (ratio (w ⬝ᵥ f₂) (-(w ⬝ᵥ f₁))) f₁ f₂ = 0 := by
  by_cases zero : w ⬝ᵥ f₂ = 0 <;> simp [ratio, combine, zero]

/-- **The correct child lowers the weight.** -/
theorem replaceColumn_steers (t : ℕ) : (replaceColumn F k n).Steers (WeightAtMost t) (WeightAtMost (t - 1)) := by
  rintro M w ⟨f₁, f₂⟩ ⟨nonzero, light⟩
  let u := firstNonzero (w ᵥ* M)
  let M' := (replaceColumn F k n).child (u, ratio (w ⬝ᵥ f₂) (-(w ⬝ᵥ f₁))) M (f₁, f₂)
  have cleared (j : Fin n) : (w ᵥ* M') j = if j.val = u.val then 0 else (w ᵥ* M) j := by
    show w ⬝ᵥ (fun i => if j.val = u.val then _ else _) = _
    split_ifs
    exacts [dotProduct_combine w f₁ f₂, rfl]
  refine ⟨nonzero, show hammingNorm (w ᵥ* M') ≤ t - 1 from ?_⟩
  by_cases zero : w ᵥ* M = 0
  · exact (hammingNorm_eq_zero.2 (funext fun j => by simp [cleared, zero])).trans_le (Nat.zero_le _)
  have hit : orZero (w ᵥ* M) u ≠ 0 := orZero_firstNonzero zero
  have inRange : u.val < n := not_le.1 fun le => hit (orZero_of_le _ le)
  rw [orZero_of_lt _ inRange] at hit
  have lighter : hammingNorm (w ᵥ* M') < hammingNorm (w ᵥ* M) := by
    simp only [hammingNorm_eq_sum, cleared]
    exact sum_lt_sum (fun j _ => by by_cases h : j.val = u.val <;> simp [h]) ⟨⟨u, inRange⟩, mem_univ _, by simp [hit]⟩
  omega

/-! ## The ladder -/

/-- A uniform matrix rarely has dependent rows. -/
theorem pr_rank_ne_le (le : k ≤ n) : (unif (Mat F k n)).pr (·.rank ≠ k) ≤ 1 / F.q ^ (n - k) := by
  have bound := pr_rank_ne_card_height_le (m := Fin k) (n := Fin n) (K := F)
  simp only [Fintype.card_fin, GF.card] at bound
  rwa [pow_sub₀ _ F.cast_pos.ne' le, ← div_eq_mul_inv, one_div_div]

/-- The conditions on a ladder, given the preimage sampler, which is in `Codes/Feasible`. -/
theorem codeLadder_valid (pos : 1 ≤ k) (lt : k < n) {size : ℕ}
    (sampling : (replaceColumn F k n).HasPreimageSampler (unif _) (unif _) 0 size) :
    (codeLadder F k n).Valid 0 (1 / F.q ^ (n - k)) size where
  one_le := Nat.le_add_left ..
  erases _ _ := maskMatrix_erases
  invariant _ _ := maskMatrix_invariant
  mask_live j _ g _ _ live := WeightAtMost.mask (t := n - k + 1 - j) live g
  top := ⟨rfl, fun _ h => by obtain ⟨M, rfl⟩ := mem_support_law.1 h; exact weight_top pos M⟩
  correct_child j _ := replaceColumn_steers (n - k + 1 - j)
  preimage_sampling _ _ := sampling
  read := by
    refine ⟨fun (M : Mat F k n) w ⟨nonzero, light⟩ => (rank_le_height M).lt_of_ne fun full => nonzero ?_,
      (Law.pr_mono _ fun _ => Nat.ne_of_lt).trans (pr_rank_ne_le lt.le), F.inv_pow_le_half (by omega)⟩
    exact rank_eq_card_height_iff.1 (full.trans (Fintype.card_fin k).symm) w
      (hammingNorm_eq_zero.1 (Nat.le_zero.1 (light.trans_eq (Nat.sub_self _))))

theorem codeLadder_children (pos : 0 < n) : (codeLadder F k n).D = (n - k + 1) * (n * (F.q + 1)) := by
  show ∑ _ : Fin (n - k + 1), Fintype.card (Position n × Ratio F) = _
  simp [Nat.sub_add_cancel pos]

end TensorIsomorphism
