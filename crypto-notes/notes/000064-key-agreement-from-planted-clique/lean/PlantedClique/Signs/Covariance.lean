import PlantedClique.Signs.Lindeberg
import CliqueToHypergraph.Signs.Uncorrelated

/-!
# Only the covariance matters

Two linear images of a standard Gaussian vector have the same law if they have the same covariance. This file proves the
same for sums of signs, up to a small error and as long as only a noisy copy of the image is seen. It is the one form in
which we use Lemma 13.2: the summands are the images of the columns of an array of signs.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I J J' R : Type} [Fintype R] {K B : ℕ}

/-! ## Arrays of slightly biased signs -/

/-- Signs with the means `μ` are only slightly biased, and the sums of their rows have the means `u`. The bias of a row
need not be spread evenly over it. -/
structure SpreadsOut (μ : J × R → ℝ) (u : J → ℝ) : Prop where
  le_one : ∀ q, |μ q| ≤ 1
  light : ∀ j, ∑ r, |μ (j, r)| ≤ √(Fintype.card R)
  sum : ∀ j, u j = (∑ r, μ (j, r)) / √(Fintype.card R)

namespace SpreadsOut

variable {μ : J × R → ℝ} {u : J → ℝ}

/-- The means of Sg_K(u) are an example. -/
theorem evenly (hK : 0 < K) (hu : ∀ j, |u j| ≤ 1) : SpreadsOut (fun q : J × Fin K => u q.1 / √K) u := by
  have root : 1 ≤ √K := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hK)
  have total (x : ℝ) : ∑ _r : Fin K, x / √K = x * √K := by
    rw [sum_const, card_fin, nsmul_eq_mul, mul_div_left_comm, Real.div_sqrt]
  refine ⟨fun q => abs_div_sqrt_le ((hu q.1).trans root), fun j => ?_, fun j => ?_⟩
  · simp only [Fintype.card_fin, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), total]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hu j)
  · simp only [Fintype.card_fin, total]
    exact (mul_div_cancel_right₀ _ (one_pos.trans_le root).ne').symm

/-- Rows of uniform signs may be added. -/
theorem append_zero (h : SpreadsOut μ u) (I : Type) :
    SpreadsOut (fun q => Sum.elim μ (0 : I × R → ℝ) (Equiv.sumProdDistrib J I R q)) (Sum.elim u 0) where
  le_one := by rintro ⟨j | i, r⟩ <;> simp [h.le_one]
  light := by rintro (j | i) <;> simp [h.light]
  sum := by rintro (j | i) <;> simp [h.sum]

theorem abs_le_one (h : SpreadsOut μ u) (j : J) : |u j| ≤ 1 :=
  h.sum j ▸ abs_div_sqrt_le ((abs_sum_le_sum_abs _ _).trans (h.light j))

/-- The biases take little away from the variances of the signs. -/
theorem sum_sq_le [Fintype J] (h : SpreadsOut μ u) : ∑ r, ∑ j, μ (j, r) ^ 2 ≤ Fintype.card J * √(Fintype.card R) :=
  calc _ = ∑ j, ∑ r, |μ (j, r)| ^ 2 := by simp only [sq_abs]; exact sum_comm
    _ ≤ ∑ j, ∑ r, |μ (j, r)| := by gcongr; exact pow_le_of_le_one (abs_nonneg _) (h.le_one _) two_ne_zero
    _ ≤ _ := by grw [h.light]; simp

end SpreadsOut

/-! ## One column -/

variable [Fintype J] [Fintype J'] {m : J → ℝ}

/-- The law of b + P y, for independent signs `y` with the means `m`. -/
private def affineImage (b : I → ℝ) (P : Matrix I J ℝ) (m : J → ℝ) : Law (I → ℝ) :=
  (signs m).map fun y => b + P *ᵥ fun j => sgn (y j)

private theorem ex_affineImage (b : I → ℝ) (P : Matrix I J ℝ) (hm : ∀ j, |m j| ≤ 1) (i : I) :
    ((affineImage b P m).ex fun e => e i) = (b + P *ᵥ m) i := by
  simp only [affineImage, Law.ex_map, Pi.add_apply, Law.ex_add, Law.ex_const]
  exact congrArg _ ((around_signs hm).ex_dotProduct (P i))

/-- Its covariance is P Pᵀ, except that a sign of mean `m` has only the variance 1 - m². -/
private theorem ex_affineImage_mul (b : I → ℝ) (P : Matrix I J ℝ) (hm : ∀ j, |m j| ≤ 1) (i i' : I) :
    ((affineImage b P m).ex fun e => e i * e i')
      = (b + P *ᵥ m) i * (b + P *ᵥ m) i' + (P * Pᵀ) i i' - ∑ j, P i j * P i' j * m j ^ 2 := by
  classical
  have mean (i : I) : ((signs m).ex fun y => (P *ᵥ fun j => sgn (y j)) i) = (P *ᵥ m) i :=
    (around_signs hm).ex_dotProduct (P i)
  have pair (j k : J) :
      ((signs m).ex fun y => sgn (y j) * sgn (y k)) = m j * m k + if j = k then 1 - m j ^ 2 else 0 := by
    obtain rfl | ne := eq_or_ne j k
    · simp [sq]
    · simp [signs_uncorrelated m ne, clip_of_abs_le (hm _), ne]
  have second : ((signs m).ex fun y => (P *ᵥ fun j => sgn (y j)) i * (P *ᵥ fun j => sgn (y j)) i')
      = (P *ᵥ m) i * (P *ᵥ m) i' + ((P * Pᵀ) i i' - ∑ j, P i j * P i' j * m j ^ 2) := by
    simp only [mulVec, dotProduct, sum_mul_sum, Law.ex_sum]
    simp only [mul_mul_mul_comm (P i _) _ (P i' _), Law.ex_const_mul, pair]
    simp [mul_add, sum_add_distrib, mul_sub, Matrix.mul_apply]
  simp only [affineImage, Law.ex_map, Pi.add_apply, mul_add, add_mul, Law.ex_add, Law.ex_const, Law.ex_const_mul,
    Law.ex_mul_const, mean, second]
  ring

variable [Fintype I] {P : Matrix I J ℝ} {P' : Matrix I J' ℝ}

private theorem opNorm_le_of_same_covariance (same : P * Pᵀ = P' * P'ᵀ) : P'.opNorm ≤ P.opNorm := by
  refine le_of_sq_le_sq ?_ (opNorm_nonneg P)
  simp only [← opNorm_self_mul_conjTranspose, conjTranspose_eq_transpose_of_trivial, same, le_rfl]

private theorem l2Norm_image_le {c : ℝ} (hP : P.opNorm ≤ c) (hJ : Fintype.card J ≤ B) (hm : ∀ j, |m j| ≤ 1) :
    l2Norm (P *ᵥ m) ≤ c * √B := by
  grw [l2Norm_mulVec_le, l2Norm_le_sqrt_card_mul zero_le_one hm, mul_one, hJ, hP]

/-- The image of biased signs is like the image of their means, plus any image of uniform signs with the same
covariance. -/
private theorem alike_column (same : P * Pᵀ = P' * P'ᵀ) {c : ℝ} (hP : P.opNorm ≤ c) (hJ : Fintype.card J ≤ B)
    (hJ' : Fintype.card J' ≤ B) (hm : ∀ j, |m j| ≤ 1) :
    Alike (2 * (c * √B)) (c ^ 2 * ∑ j, m j ^ 2) (affineImage 0 P m) (affineImage (P *ᵥ m) P' 0) where
  short e mem := by
    obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 mem
    have image := l2Norm_image_le hP hJ fun j => (abs_sgn (y j)).le
    rw [zero_add]
    linarith [(l2Norm_nonneg _).trans image]
  short' e mem := by
    obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 mem
    have image := l2Norm_image_le ((opNorm_le_of_same_covariance same).trans hP) hJ' fun j => (abs_sgn (y j)).le
    exact (l2Norm_add_le _ _).trans (by linarith [l2Norm_image_le hP hJ hm])
  nonneg := by positivity
  mean i := by rw [ex_affineImage _ _ hm, ex_affineImage _ _ (by simp), zero_add, mulVec_zero, add_zero]
  second i i' := by
    have entry (i j) : |P i j| ≤ c := (norm_apply_le_opNorm P i j).trans hP
    have := (opNorm_nonneg P).trans hP
    rw [ex_affineImage_mul _ _ hm, ex_affineImage_mul _ _ (by simp), same, mul_sum]
    calc _ = |∑ j, P i j * P i' j * m j ^ 2| := by simp
      _ ≤ _ := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => by
        rw [abs_mul, abs_sq, abs_mul, sq c]
        gcongr <;> exact entry _ j

/-! ## All the columns -/

/-- An array of signs, drawn column by column. -/
private theorem signs_eq_columns (μ : J × R → ℝ) :
    signs μ = (Law.pi fun r => signs fun j => μ (j, r)).map fun y q => y q.2 q.1 := by
  have swapped := signs_map_comp (fun q : R × J => μ q.swap) Prod.swap_injective
  rw [signs, Law.pi_uncurry] at swapped
  exact swapped.symm

/-- The sum of `N` summands of length 4 √B / √N fits into a noisy copy. -/
private theorem room_for_columns {N : ℕ} (pos : 0 < N) (long : 64 * B * N ≤ K) :
    N * (2 * (2 / √N * √B)) ≤ √K / 2 := by
  refine (le_div_iff₀ two_pos).2 (Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (Nat.cast_le.2 long)))
  simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  field

/-- The error of Lemma 13.2 for such summands. -/
private theorem error_for_columns {N : ℕ} (pos : 0 < N) (hB : 0 < B) :
    N * (8 * (2 * (2 / √N * √B)) ^ 3) + 2 * (B * ((2 / √N) ^ 2 * (B * √N))) ≤ 600 * (B : ℝ) ^ 2 / √N := by
  have cube : √B ^ 3 ≤ (B : ℝ) ^ 2 :=
    calc _ ≤ √B ^ (2 * 2) := pow_le_pow_right₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hB)) (by decide)
      _ = _ := by rw [pow_mul, Real.sq_sqrt B.cast_nonneg]
  have root : 0 < √N := by positivity
  nth_rewrite 1 [← Real.sq_sqrt N.cast_nonneg]
  generalize √N = w at root
  calc _ = (512 * √B ^ 3 + 8 * (B : ℝ) ^ 2) / w := by field_simp; ring
    _ ≤ _ := by gcongr; linarith [sq_nonneg (B : ℝ)]

/-- Let the sums of the rows of slightly biased signs have the means `u`. In a noisy copy, their image under `P` looks
like P u plus noise, and this noise may be made by any matrix with the same covariance. -/
theorem SpreadsOut.close_image [Nonempty R] {μ : J × R → ℝ} {u : J → ℝ} (h : SpreadsOut μ u)
    (same : P * Pᵀ = P' * P'ᵀ) (hP : P.opNorm ≤ 2) (hB : 0 < B) (hI : Fintype.card I ≤ B) (hJ : Fintype.card J ≤ B)
    (hJ' : Fintype.card J' ≤ B) (long : 64 * B * Fintype.card R ≤ K) :
    Close (600 * (B : ℝ) ^ 2 / √(Fintype.card R)) ((signs μ).bind fun y => spread K (P *ᵥ rowSum y))
      ((noise (Fintype.card R) J').bind fun g => spread K (P *ᵥ u + P' *ᵥ g)) := by
  have pos : 0 < Fintype.card R := Fintype.card_pos
  set w := √(Fintype.card R)
  have wide : 0 < w := by positivity
  -- Each side is a sum over the columns of their images under P / w or P' / w, and these are alike.
  have sums {J : Type} [Fintype J] (P : Matrix I J ℝ) (x : R → J → ℝ) :
      ∑ r, (w⁻¹ • P) *ᵥ x r = P *ᵥ fun j => (∑ r, x r j) / w := by
    rw [← mulVec_sum, smul_mulVec, ← mulVec_smul]
    exact congrArg _ (funext fun j => by simp [div_eq_inv_mul])
  have norm : (w⁻¹ • P).opNorm ≤ 2 / w := by rw [opNorm_real_smul, abs_of_pos (inv_pos.2 wide), inv_mul_eq_div]; gcongr
  have alike (r : R) := alike_column (P' := w⁻¹ • P') (by simp [same]) norm hJ hJ' fun j => h.le_one (j, r)
  have close := lindeberg alike (by positivity) (lt_of_lt_of_le (by positivity) long) (room_for_columns pos long)
  simp only [affineImage, Law.pi_map, Law.map_bind, zero_add, sum_add_distrib, sums] at close
  rw [noise_card, signs_eq_columns, signs_eq_columns, funext h.sum]
  refine close.mono (le_trans ?_ (error_for_columns pos hB))
  -- The second moments differ only by the squares of the biases.
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum]
  gcongr
  exact h.sum_sq_le.trans (by gcongr)

end PlantedClique
