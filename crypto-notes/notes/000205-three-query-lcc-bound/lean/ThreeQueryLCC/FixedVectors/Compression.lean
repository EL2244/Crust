import ThreeQueryLCC.FixedVectors.ClosedLoops
import ThreeQueryLCC.FixedVectors.Perturbation

/-!
# Projecting away a nearly invariant subspace (Lemma 10.3)

Let `Q` project onto the complement of a subspace that `R` very nearly preserves. If `R` fixes `f`, then `Q R Q` very
nearly fixes `Q f`. A small change of rank one makes it fix `Q f` exactly, so it still has a power with a large trace.
-/

namespace ThreeQueryLCC.FixedVectors

open Matrix

variable {m : Type} [Fintype m] [DecidableEq m] {R S Q : Matrix m m ℝ} {s J : ℕ} {Λ : ℝ} {f g : m → ℝ}

/-- Lemma 10.2 for a vector that is only nearly fixed. -/
theorem exists_large_trace_of_nearly_fixed (hs : 1 ≤ s) (hJ : J = 44 * s) (hΛ : 1 ≤ Λ) (hS : S.frobeniusNorm ^ 2 ≤ s)
    (bounded : ∀ j ≤ J, (S ^ j).opNorm ≤ Λ) (hg : g ≠ 0) (near : 2 * (J * Λ) ^ 2 * l2Norm (g - S *ᵥ g) ≤ l2Norm g) :
    ∃ a, 2 ≤ a ∧ 2 * a ≤ J ∧ 1 / J ≤ |(S ^ (2 * a)).trace| := by
  have one_le_s : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have one_le_J : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have one_le := one_le_mul_of_one_le_of_one_le one_le_J hΛ
  have length := l2Norm_pos.2 hg
  -- The change of rank one is `u vᵀ`.
  set u := g - S *ᵥ g
  obtain ⟨v, dual, length_v⟩ : ∃ v, v ⬝ᵥ g = 1 ∧ l2Norm v = (l2Norm g)⁻¹ := by
    refine ⟨(l2Norm g ^ 2)⁻¹ • g, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_self_eq_l2Norm_sq, smul_eq_mul]; field_simp
    · rw [l2Norm_real_smul, abs_of_pos (by positivity)]; field_simp
  have fixed : (S + vecMulVec u v) *ᵥ g = g := by simp [add_mulVec, vecMulVec_mulVec, dual, u]
  have size := frobeniusNorm_vecMulVec u v
  have nonneg : 0 ≤ l2Norm u * l2Norm v := by positivity
  have tiny : 2 * (J * Λ) ^ 2 * (l2Norm u * l2Norm v) ≤ 1 := by
    rwa [length_v, ← mul_assoc, ← div_eq_mul_inv, div_le_one length]
  have small : 2 * J * Λ * (l2Norm u * l2Norm v) ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) one_le).trans (by linarith)
  have bounded' := opNorm_add_pow_le (E := vecMulVec u v) bounded
    (small.trans' (by gcongr; exact size ▸ opNorm_le_frobeniusNorm _))
  have hS' : (S + vecMulVec u v).frobeniusNorm ^ 2 ≤ (2 * s : ℕ) := by
    have many : (44 : ℝ) ≤ J := by exact_mod_cast (by omega : 44 ≤ J)
    have : (S + vecMulVec u v).frobeniusNorm ≤ S.frobeniusNorm + 1 / 4 := by
      linarith [frobeniusNorm_add_le S (vecMulVec u v),
        mul_le_mul_of_nonneg_right (many.trans (le_mul_of_one_le_right J.cast_nonneg hΛ)) nonneg]
    push_cast
    linarith [pow_le_pow_left₀ (frobeniusNorm_nonneg _) this 2, sq_nonneg (S.frobeniusNorm - 1)]
  obtain ⟨a, lower, upper, large⟩ := exists_large_trace hS' hg fixed
  refine ⟨a, lower, by omega, ?_⟩
  have moved : |((S + vecMulVec u v) ^ (2 * a)).trace - (S ^ (2 * a)).trace| ≤ 1 / J :=
    (abs_trace_pow_sub_le bounded bounded' (by omega)).trans ((le_div_iff₀ (by linarith)).2 (by linarith))
  have twice : 1 / (11 * (2 * s : ℕ) : ℝ) = 2 * (1 / J) := by
    rw [hJ]
    push_cast
    field_simp
    norm_num
  linarith [(abs_sub_abs_le_abs_sub _ _).trans moved]

/-- The first claim of **Lemma 10.3**: the powers of `Q R Q` are bounded. -/
theorem opNorm_compression_pow_le (hQ : IsStarProjection Q) (hΛ : 1 ≤ Λ) (bounded : ∀ j ≤ J, (R ^ j).opNorm ≤ Λ)
    (leak : 2 * J * Λ * (Q * R * (1 - Q)).opNorm ≤ 1) : ∀ j ≤ J, ((Q * R * Q) ^ j).opNorm ≤ 2 * Λ := by
  have first : Q * (R + -(Q * R * (1 - Q))) = Q * R * Q := by
    simp only [mul_add, mul_neg, mul_sub, mul_one, ← mul_assoc, hQ.mul_self]
    abel
  have power (j) : (Q * R * Q) ^ (j + 1) = Q * (R + -(Q * R * (1 - Q))) ^ (j + 1) := by
    induction j with
    | zero => rw [pow_one, pow_one, first]
    | succ j ih =>
      rw [pow_succ', ih, pow_succ' _ (j + 1), ← mul_assoc Q, first, ← mul_assoc, mul_assoc _ Q Q, hQ.mul_self]
  rintro (_ | j) hj
  · rw [pow_zero]
    exact opNorm_one_le.trans (by linarith)
  · rw [power]
    exact (opNorm_mul_le_right hQ.opNorm_le_one _).trans (opNorm_add_pow_le bounded (by rwa [opNorm_neg]) _ hj)

omit [DecidableEq m] in
theorem frobeniusNorm_corner_le {P : Matrix m m ℝ} (hQ : IsStarProjection Q) (hP : IsStarProjection P)
    (R : Matrix m m ℝ) : (Q * R * P).frobeniusNorm ^ 2 ≤ R.frobeniusNorm ^ 2 := by
  gcongr
  calc _ ≤ (Q * R).frobeniusNorm :=
        (frobeniusNorm_mul_le_mul_opNorm _ _).trans (mul_le_of_le_one_right (by positivity) hP.opNorm_le_one)
    _ ≤ _ := (frobeniusNorm_mul_le_opNorm_mul _ _).trans (mul_le_of_le_one_left (by positivity) hQ.opNorm_le_one)

/-- **Lemma 10.3.** Suppose that much less leaks into the range of `Q` than the fixed vector `f` has there. Then `Q R Q`
has bounded powers, and one of them has a large trace. -/
theorem compression (hs : 1 ≤ s) (hJ : J = 44 * s) (hΛ : 1 ≤ Λ) (hR : R.frobeniusNorm ^ 2 ≤ s)
    (bounded : ∀ j ≤ J, (R ^ j).opNorm ≤ Λ) (fixed : R *ᵥ f = f) (hf : l2Norm f ≤ 1) (hQ : IsStarProjection Q)
    (leak : 8 * (J * Λ) ^ 2 * (Q * R * (1 - Q)).opNorm < l2Norm (Q *ᵥ f)) :
    (∀ j ≤ J, ((Q * R * Q) ^ j).opNorm ≤ 2 * Λ) ∧
      ∃ a, 2 ≤ a ∧ 2 * a ≤ J ∧ 1 / J ≤ |((Q * R * Q) ^ (2 * a)).trace| := by
  have one_le : 1 ≤ J * Λ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ J)) hΛ
  have powers := opNorm_compression_pow_le hQ hΛ bounded <|
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 4 * (J * Λ))).trans
      (by linarith [hQ.l2Norm_mulVec_le f])
  have moved : l2Norm (Q *ᵥ f - (Q * R * Q) *ᵥ Q *ᵥ f) ≤ (Q * R * (1 - Q)).opNorm := by
    refine le_trans (le_of_eq ?_) ((l2Norm_mulVec_le _ f).trans (mul_le_of_le_one_right (opNorm_nonneg _) hf))
    rw [mul_sub, mul_one, sub_mulVec, ← mulVec_mulVec f Q R, fixed, mulVec_mulVec, mul_assoc _ Q Q, hQ.mul_self]
  refine ⟨powers, exists_large_trace_of_nearly_fixed hs hJ (by linarith)
    ((frobeniusNorm_corner_le hQ hQ R).trans hR) powers
    (l2Norm_pos.1 (leak.trans_le' (by positivity))) ?_⟩
  linarith [mul_le_mul_of_nonneg_left moved (sq_nonneg (J * Λ))]

end ThreeQueryLCC.FixedVectors
