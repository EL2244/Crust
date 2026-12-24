import AlekhnovichSize.Statements
import AlekhnovichSize.Count
import AlekhnovichSize.Size.Recipient
import AlekhnovichSize.Size.FewVectors
import AlekhnovichSize.Size.ManyVectors

/-!
# No efficient decryption beats the count (Section 3 and Appendix A)

The bound is put together from four steps.

* `eventually_sound`: since decoding is hard, the error vectors are heavy enough to resist Prange's algorithm.
* `eventually_correctable`: since decoding is hard for the recipient too, it corrects the noise only as a channel decoder would.
* `few_vectors`: with few vectors, the noise is that of the channel in the count, and sphere packing gives the constant.
* `many_vectors`: with many vectors, the recipient of a small KEM would solve low-noise LPN.
-/

noncomputable section
namespace AlekhnovichSize
open Filter Real

private theorem pkLength_eq {P : Exchange} (K : AlekhnovichKEM P) : (K.pkLength : ℝ) = P.ℓA * P.kA := Nat.cast_mul ..

private theorem le_ctLength {P : Exchange} (K : AlekhnovichKEM P) : (P.ℓB * P.kB : ℝ) ≤ K.ctLength := by
  exact_mod_cast Nat.le_add_right ..

/-- **Theorem A.2(a).** -/
theorem product_bound : ProductBound := by
  intro φ ε c _ hε
  filter_upwards [eventually_sound c, eventually_correctable c, few_vectors φ c hε]
    with lam sound correctable bound P K h works few
  obtain ⟨S, small, typical⟩ := correctable P K h
  calc _ ≤ (P.ℓA * P.kA * (P.ℓB * P.kB) : ℝ) := bound P (sound P K h) few ⟨S, small, typical.trans (by linarith)⟩
    _ ≤ _ := by rw [pkLength_eq]; exact mul_le_mul_of_nonneg_left (le_ctLength K) (by positivity)

/-- **Theorem A.2(b).** -/
theorem sum_bound : SumBound := by
  intro φ ε c hφ hε
  obtain negative | positive := le_or_gt (sizeConstant φ - ε) 0
  · exact .of_forall fun _ _ _ _ _ _ => (mul_nonpos_of_nonpos_of_nonneg negative (by positivity)).trans (by positivity)
  filter_upwards [product_bound φ ((sizeConstant φ ^ 2 - (sizeConstant φ - ε) ^ 2) / 4) c hφ (by nlinarith),
    eventually_imp_distrib_left.2 fun lpnHard => many_vectors lpnHard c positive] with lam product many P K h works either
  by_cases few : P.ℓA ≤ lam / logb 2 lam ^ 2
  · -- A sum is at least twice the geometric mean.
    have square : ((lam : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (lam : ℝ) ^ 5 := by
      rw [← rpow_natCast, ← rpow_mul lam.cast_nonneg, ← rpow_natCast]
      norm_num
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, square]
    linarith [product P K h works few, sq_nonneg (K.pkLength - K.ctLength : ℝ)]
  · linarith [many (either.resolve_left few) P K h (works.trans (min_le_left ..)) (not_le.1 few), pkLength_eq K, le_ctLength K]

/-- **Theorem 3.1.** -/
theorem size_bound : SizeBound := by
  intro lpnHard c
  obtain ⟨⟨zero, -⟩, -, one, -⟩ := constants
  filter_upwards [sum_bound 0 _ c le_rfl (sub_pos.2 zero), sum_bound 1 _ c zero_le_one (sub_pos.2 one), eventually_ge_atTop 1]
    with lam often almostAlways pos k ℓA ℓB t K h
  rw [sub_sub_cancel] at often almostAlways
  refine ⟨fun works => often _ K h (le_min works (works.trans (by norm_num))) (.inr lpnHard),
    fun works => almostAlways _ K h (le_min (works.trans ?_) (works.trans ?_)) (.inr lpnHard)⟩
  · exact one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
  · rw [neg_one_mul, rpow_neg zero_le_two, rpow_natCast, one_div]

end AlekhnovichSize
