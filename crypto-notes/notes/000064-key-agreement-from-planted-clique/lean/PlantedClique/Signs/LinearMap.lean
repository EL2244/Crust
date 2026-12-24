import PlantedClique.Signs.Covariance
import PlantedClique.Signs.Message
import PlantedClique.Signs.Completion
import CliqueToHypergraph.Circuits.Tactic

/-!
# Applying a linear map to the means of signs (Lemma 13.7)

Given `u` plus Gaussian noise, a reduction can make A u plus Gaussian noise, for any matrix `A` of norm at most 1: it
applies `A`, and fills the noise up to variance 1 again. This file does the same with signs. At the end each entry is
rounded to one sign, which costs a factor ν.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Finset Matrix

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq I]

/-- The paper's Φ: apply `A` to the sums of the rows, fill the noise up to variance 1, and send the result as signs.
Its noisy copy has fewer signs than the paper's, but enough for Lemma 13.2. -/
def applyLinear (ν : ℝ) (A : Matrix I J ℝ) (z : J × R → Bool) : Law (I → Bool) :=
  (noise (Fintype.card R) I).bind fun g =>
    message (64 * (Fintype.card I + Fintype.card J) * Fintype.card R) ν (A *ᵥ rowSum z + complement A *ᵥ g)

/-- **Lemma 13.7.** A random circuit of polynomial size does this, whatever the matrix is. -/
theorem randomCirc_applyLinear : ∃ c : ℕ, ∀ (I J R : Type) [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] (Z : ℕ),
    2 ≤ Z → Fintype.card I ≤ Z → Fintype.card J ≤ Z → Fintype.card R ≤ Z → ∀ (ν : ℝ) (A : Matrix I J ℝ),
      RandomCirc (Z ^ c) (applyLinear (R := R) ν A) := by
  apply Exists.intro
  intro I J R _ _ _ _ Z hZ hI hJ hR ν A
  unfold applyLinear
  simp only [message, noisyCopy, Law.map_bind, spread, Pi.add_apply, mulVec, dotProduct, rowSum]
  easy

variable [Nonempty R] {A : Matrix I J ℝ} {μ : J × R → ℝ} {u : J → ℝ} {K : ℕ}

/-- Together with the fresh noise, the map has orthonormal rows. So in a noisy copy its image looks like A u plus
standard noise. -/
private theorem close_filled [Nonempty I] (h : SpreadsOut μ u) (hA : A.opNorm ≤ 1)
    (long : 64 * (Fintype.card I + Fintype.card J) * Fintype.card R ≤ K) :
    Close (600 * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) ^ 2 / √(Fintype.card R))
      ((signs μ).bind fun z => (noise (Fintype.card R) I).bind fun g => spread K (A *ᵥ rowSum z + complement A *ᵥ g))
      ((noise (Fintype.card R) I).bind fun g => spread K (A *ᵥ u + g)) := by
  have rows : 0 < Fintype.card I := Fintype.card_pos
  have orthonormal : fromCols A (complement A) * (fromCols A (complement A))ᵀ = 1 := by
    rw [transpose_fromCols, fromCols_mul_fromRows, mul_transpose_add_complement hA]
  -- The signs of the fresh noise are further rows of the array.
  have split : (signs fun q => Sum.elim μ (0 : I × R → ℝ) (Equiv.sumProdDistrib J I R q)).map rowSum
      = (signs μ).bind fun z => (noise (Fintype.card R) I).map (Sum.elim (rowSum z)) := by
    rw [← signs_map_comp _ (Equiv.sumProdDistrib J I R).injective, signs, Law.pi_sumElim, noise_card]
    simp only [Law.bind_map, Law.map_map]
    exact Law.bind_congr _ fun z => Law.map_congr _ fun g => funext fun q => by cases q <;> rfl
  have close := (h.append_zero I).close_image (P' := (1 : Matrix I I ℝ)) (orthonormal.trans (by simp))
    ((opNorm_le_one_of_orthonormal orthonormal).trans one_le_two) (by omega) (by omega) (by simp [add_comm])
    (by omega) long
  rw [← Law.map_bind _ rowSum fun x => spread _ (_ *ᵥ x), split] at close
  simpa only [Law.bind_bind, Law.map_bind, fromCols_mulVec_sumElim, mulVec_zero, add_zero, one_mulVec] using close

omit [DecidableEq I] in
/-- The noisy copy has enough signs for A u plus noise. -/
private theorem room_for_image (h : SpreadsOut μ u) (hA : A.opNorm ≤ 1)
    (long : 64 * (Fintype.card I + Fintype.card J) * Fintype.card R ≤ K) (i : I) :
    |(A *ᵥ u) i| + √(Fintype.card R) ≤ √K := by
  have rows : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨i⟩
  have entry : |(A *ᵥ u) i| ≤ √(Fintype.card J) :=
    calc _ ≤ l2Norm u := (abs_apply_le_l2Norm _ i).trans (opNorm_le_one_iff.1 hA u)
      _ ≤ _ := (l2Norm_le_sqrt_card_mul zero_le_one h.abs_le_one).trans_eq (mul_one _)
  have half (N : ℕ) (le : 4 * N ≤ K) : 2 * √N ≤ √K :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt N.cast_nonneg]; exact_mod_cast le)
  have image := half (Fintype.card J) ((le_trans (by omega) (Nat.le_mul_of_pos_right _ Fintype.card_pos)).trans long)
  have noise := half (Fintype.card R) ((Nat.mul_le_mul_right _ (by omega)).trans long)
  linarith

/-- **Lemma 13.7.** If the sums of the rows have the means `u`, the result is close to signs with the means A u / ν.
The hypothesis `light` follows from the paper's, that no row of `μ` changes sign and that no entry of `u` exceeds 1. -/
theorem applyLinear_close (hA : A.opNorm ≤ 1) {ν : ℝ} (hν : 2 ≤ ν) {B : ℕ} (hB : Fintype.card I + Fintype.card J ≤ B)
    (hμ : ∀ q, |μ q| ≤ 1) (light : ∀ j, ∑ r, |μ (j, r)| ≤ √(Fintype.card R))
    (hu : ∀ j, u j = (∑ r, μ (j, r)) / √(Fintype.card R)) (small : ∀ i, |(A *ᵥ u) i| ≤ ν / 4) :
    Close (1000 * (B : ℝ) ^ 2 / √(Fintype.card R) + B * Real.exp (-(ν ^ 2 / 100)))
      ((signs μ).bind (applyLinear ν A)) (signs fun i => (A *ᵥ u) i / ν) := by
  obtain empty | nonempty := isEmpty_or_nonempty I
  · exact .of_eq (Law.ext_pr fun Z => by simp [Subsingleton.elim _ Z]) (by positivity)
  have h : SpreadsOut μ u := ⟨hμ, light, hu⟩
  -- The result is close to the message for A u plus noise, whose signs are independent with nearly the right means.
  have filled := (close_filled h hA le_rfl).bind_left fun y => signs fun i => rowSum y i / ν
  have rounded := close_message hν (fun i => (small i).trans (by linarith)) (room_for_image h hA le_rfl)
  refine (filled.trans rounded).mono ?_
  gcongr
  exacts [by norm_num, by omega, by norm_num]

end PlantedClique
