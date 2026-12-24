import PlantedClique.Protocol.Reflection
import PlantedClique.Protocol.Estimates

/-!
# A round can be sampled backwards (Lemma 9.4)

Two jointly Gaussian vectors can be drawn in either order: each is a linear function of the other, plus independent
noise. For sums of signs this holds up to a small error, as long as only noisy copies of the two are seen. In a round
the two vectors are the speaker's old secret and the message.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I J J' S S' : Type} [Fintype I] [Fintype J] [Fintype J'] [Fintype S] [Fintype S'] [DecidableEq I]
  {A : Matrix J I ℝ}

/-! ## What the message leaves unknown -/

/-- The paper's Q, for a vector ω of squared length `r`. It scales the part of `x` that the message does not reveal. -/
def residual (A : Matrix J I ℝ) (r : ℝ) : Matrix I I ℝ := complement ((2 * √r / (1 + r)) • Aᵀ)

omit [DecidableEq I] in
/-- The number 2 √r / (1 + r) is α |ω|, which is at most 1. -/
private theorem opNorm_revealed_le (hA : A.opNorm ≤ 1) (r : ℝ) : ((2 * √r / (1 + r)) • Aᵀ).opNorm ≤ 1 := by
  rw [opNorm_real_smul, opNorm_transpose]
  refine mul_le_one₀ ?_ (opNorm_nonneg A) hA
  obtain negative | nonneg := le_total r 0
  · simp [Real.sqrt_eq_zero_of_nonpos negative]
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [sq_nonneg (√r - 1), Real.sq_sqrt nonneg]

theorem opNorm_residual_le (hA : A.opNorm ≤ 1) (r : ℝ) : (residual A r).opNorm ≤ 1 :=
  opNorm_complement_le (opNorm_revealed_le hA r)

/-- What the message reveals of `x` and what it leaves have variance 1 together. -/
theorem bias_add_residual (hA : A.opNorm ≤ 1) (ω : J' → ℝ) :
    (bias A ω)ᵀ * bias A ω + residual A (ω ⬝ᵥ ω) * (residual A (ω ⬝ᵥ ω))ᵀ = 1 := by
  rw [← mul_transpose_add_complement (opNorm_revealed_le hA (ω ⬝ᵥ ω))]
  -- The revealed part has the covariance α² |ω|² Aᵀ A, which is what `residual` completes.
  refine congrArg (· + _) (Matrix.ext fun i i' => ?_)
  have length := Real.mul_self_sqrt (x := ω ⬝ᵥ ω) (dotProduct_self_star_nonneg ω)
  calc _ = gain ω ^ 2 * (ω ⬝ᵥ ω * ∑ j, A j i * A j i') := by
        simp only [Matrix.mul_apply, transpose_apply, bias, of_apply, dotProduct, sum_mul_sum, Fintype.sum_prod_type]
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, gain]
        exact sum_congr rfl fun j _ => by linear_combination -(2 / (1 + ω ⬝ᵥ ω)) ^ 2 * A j i * A j i' * length

/-! ## Drawing two correlated vectors in the other order -/

private theorem opNorm_fromRows_le {P : Matrix J S ℝ} {P' : Matrix J' S ℝ} (hP : P.opNorm ≤ 1) (hP' : P'.opNorm ≤ 1) :
    (fromRows P P').opNorm ≤ 2 := by
  refine (opNorm_le_iff_sq zero_le_two).2 fun x => ?_
  grw [fromRows_mulVec, l2Norm_sq_sumElim, opNorm_le_one_iff.1 hP, opNorm_le_one_iff.1 hP']
  linarith [sq_nonneg (l2Norm x)]

/-- Rounds the first half of a vector to signs. -/
private def roundFirstHalf (ν : ℝ) (y : J ⊕ J' → ℝ) : Law ((J → Bool) × (J' → ℝ)) :=
  (signs fun j => y (.inl j) / ν).map fun Z => (Z, fun i => y (.inr i))

/-- This turns one noisy copy of a pair of vectors into a message for the first and a noisy copy of the second. -/
private theorem spread_bind_roundFirstHalf (K : ℕ) (ν : ℝ) (a : J → ℝ) (b : J' → ℝ) :
    ((spread K (Sum.elim a b)).bind fun y => roundFirstHalf ν (rowSum y)) = (message K ν a).prod (noisyCopy K b) := by
  rw [← Law.map_bind _ rowSum (roundFirstHalf ν), ← noisyCopy, noisyCopy_sumElim]
  simp only [message, Law.prod, Law.bind_bind, Law.map_bind]
  exact Law.bind_congr _ fun y => Law.bind_comm _ (signs fun j => y j / ν) fun c Z => .pure (Z, c)

namespace Params

variable (L : Params) {t : ℕ} [DecidableEq J]

/-- The pair (C x + N g, x) looks like the pair (y, Cᵀ y + Q g). In both, each half has variance 1, and the covariance
of the two halves is `C`. -/
theorem close_reversed {C : Matrix J I ℝ} {N : Matrix J S ℝ} {Q : Matrix I S' ℝ} (forward : C * Cᵀ + N * Nᵀ = 1)
    (backward : Cᵀ * C + Q * Qᵀ = 1)
    (few : (Fintype.card (J ⊕ I) + Fintype.card (I ⊕ S) + Fintype.card (J ⊕ S') : ℝ) ≤ (L.m : ℝ) ^ 5) :
    Close (1 / (L.m : ℝ) ^ 70)
      ((noise L.K I).bind fun x => (noise L.K S).bind fun g =>
        (message L.K' L.ν (C *ᵥ x + N *ᵥ g)).prod (noisyCopy L.K' x))
      ((noise L.K J).bind fun y => (noise L.K S').bind fun g =>
        (message L.K' L.ν y).prod (noisyCopy L.K' (Cᵀ *ᵥ y + Q *ᵥ g))) := by
  -- The two pairs are the images of (x, g) and of (y, g) under these matrices.
  let P : Matrix (J ⊕ I) (I ⊕ S) ℝ := fromBlocks C N 1 0
  let P' : Matrix (J ⊕ I) (J ⊕ S') ℝ := fromBlocks 1 0 Cᵀ Q
  have same : P * Pᵀ = P' * P'ᵀ := by simp [P, P', fromBlocks_transpose, fromBlocks_multiply, forward, backward]
  have norm : P.opNorm ≤ 2 := by
    simp only [P, ← fromRows_fromCols_eq_fromBlocks]
    refine opNorm_fromRows_le (opNorm_le_one_of_orthonormal ?_) (opNorm_le_one_of_orthonormal ?_) <;>
      simp [transpose_fromCols, fromCols_mul_fromRows, forward]
  have close := (L.close_of_same_covariance same norm few (u := 0) (by simp)).bind_left
    fun y => roundFirstHalf L.ν (rowSum y)
  simpa [P, P', noisyCopy_zero, noise_sum, Law.bind_bind, Law.map_bind, fromBlocks_mulVec, spread_bind_roundFirstHalf]
    using close

/-! ## One round -/

/-- **Lemma 9.4(a),** with the message already rounded to signs. Consider the message of a round together with a noisy
copy of the speaker's old vector. We may draw the message first, from pure noise `G`, and then the old vector to fit
it. -/
theorem round_reverses (hI : Fintype.card I ≤ L.m ^ 2) (hJ : Fintype.card J ≤ L.m ^ 2)
    (hJ' : Fintype.card J' ≤ L.m ^ 2) (hA : A.opNorm ≤ 1) (ω : J' → ℝ) :
    Close (1 / (L.m : ℝ) ^ 60)
      ((noise L.K I).bind fun x => (L.tell A x ω).prod (noisyCopy L.K' x))
      ((noise L.K (J' × J)).bind fun G => (noise L.K I).bind fun g => (message L.K' L.ν G).prod
        (noisyCopy L.K' (Aᵀ *ᵥ (mat G)ᵀ *ᵥ (gain ω • ω) + residual A (ω ⬝ᵥ ω) *ᵥ g))) := by
  classical
  obtain ⟨N, forward, linear⟩ := L.tell_eq hA ω
  have revealed (G : J' × J → ℝ) : Aᵀ *ᵥ (mat G)ᵀ *ᵥ (gain ω • ω) = (bias A ω)ᵀ *ᵥ G := funext fun i => by
    simp only [mulVec, dotProduct, transpose_apply, bias, mat, of_apply, Fintype.sum_prod_type_right, mul_sum,
      Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have reversed := L.close_reversed forward (bias_add_residual hA ω) (by crude)
  simp only [revealed, linear, ← Law.bind_prod_left] at reversed ⊢
  exact reversed.mono (by crude)

/-- **Lemma 9.4(b).** So if the speaker's old vector is unknown, the message is nearly uniform. -/
theorem tell_nearly_uniform (ht : t < L.R) {A : Matrix (L.Dim (t + 1)) (L.Dim (t + 2)) ℝ} (hA : A.opNorm ≤ 1)
    (ω : L.Dim t → ℝ) : Close (1 / (L.m : ℝ) ^ 60) ((noise L.K _).bind fun x => L.tell A x ω) (unif (L.Message t)) := by
  have few {t} (ht : t ≤ L.R + 1) : Fintype.card (L.Dim t) ≤ L.m ^ 2 := (Fintype.card_fin _).trans_le (L.n_pow_le ht)
  have reversed := (L.round_reverses (few (by omega)) (few (by omega)) (few (by omega)) hA ω).map Prod.fst
  simpa only [Law.bind_map, Law.prod_map_fst, Law.bind_const, noise_bind_message] using reversed

/-- This holds for every ω, so the message is also nearly independent of the speaker's new secret. -/
theorem speak_nearly_uniform (ht : t < L.R) (B : L.Message (t + 1)) :
    Close (1 / (L.m : ℝ) ^ 60) ((unif (L.Secret (t + 2))).bind (L.speak t B))
      ((unif (L.Message t)).prod (unif (L.Secret t))) := by
  have norm : (shrink (L.scaled B)).opNorm ≤ 1 := (opNorm_shrink_le _).trans (by norm_num)
  have close := Close.bind (L.fresh t) fun new => (L.tell_nearly_uniform ht norm (L.direction new.2)).map (·, new.1)
  -- On both sides, draw the new secret first.
  rw [← L.fresh_map_fst t]
  convert close using 1
  exacts [Law.bind_comm _ _ _, Law.bind_comm _ (L.fresh t) fun Z new => .pure (Z, new.1)]

end Params

end PlantedClique
