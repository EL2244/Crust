import SearchToDecision.Counting.Terms
import SearchToDecision.Analysis.Resampling

/-!
# The terms vary with the auxiliary columns

A term averages an invariant `u` over many neighbors, but these are only a constant number of different codes. So the averaging
keeps a constant share of the variance of `u`. This is the first paragraph of part (a) in the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ] {u : Matrix ρ ι F → ℝ} {D : Matrix ρ E F}

/-- The mean over the neighbors depends only on the column space of `D`. -/
theorem neighborMean_mul_unit [DecidableEq E] [DecidableEq ρ] (hu : RowInvariant u) (full : D.rank = card E) (U : GL E F)
    (Y : Matrix ρ ι F) (V : Matrix E ι F) : neighborMean u Y (D * U.val) V = neighborMean u Y D V := by
  obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  have moves (U : Matrix E E F) : (1 + D * ((U - 1) * L)) * D = D * U := by
    simp [Matrix.add_mul, Matrix.mul_assoc, left, Matrix.mul_sub]
  have unit : IsUnit (1 + D * ((U.val - 1) * L)) := by
    simp [isUnit_iff_isUnit_det, det_one_add_mul_comm D, Matrix.mul_assoc, left, U.det_ne_zero]
  calc neighborMean u Y (D * U.val) V
      = 𝔼 Ξ : Matrix E ρ F, u (Y + D * (U.val * V + U.val * Ξ * Y)) := by
        simp only [neighborMean, Matrix.mul_add, Matrix.mul_assoc]
    _ = 𝔼 Ξ : Matrix E ρ F, u (Y + D * (U.val * V + ((U.val - 1) * L + U.val * Ξ) * Y)) := by
        rw [mean_unit_mul U.isUnit fun Ξ => u (Y + D * (U.val * V + Ξ * Y)),
          mean_unit_mul U.isUnit fun Ξ => u (Y + D * (U.val * V + ((U.val - 1) * L + Ξ) * Y)),
          mean_add_left _ fun Ξ => u (Y + D * (U.val * V + Ξ * Y))]
    _ = neighborMean u Y D V := Law.ex_congr _ fun Ξ => by
        rw [← hu _ (Y + D * (V + Ξ * Y)) unit, Matrix.mul_add (1 + _), ← Matrix.mul_assoc (1 + _), moves]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
        exact congrArg u (by abel)

variable [Fintype ι]

/-- Two of the neighbors differ by resampling the rows in the directions `D Δ D`. -/
theorem neighbor_correlation [DecidableEq ρ] (hu : RowInvariant u) (full : D.rank = card E) (Δ : Matrix E ρ F) :
    𝔼 Y, 𝔼 V : Matrix E ι F, u (Y + D * V) * u (Y + D * (V + Δ * Y)) = 𝔼 Y, along (D * (Δ * D)) u Y ^ 2 := by
  classical
  obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  obtain ⟨W, hW⟩ : ∃ W, Δ * D = W := ⟨_, rfl⟩
  obtain ⟨R, kills, rfl⟩ : ∃ R : Matrix E ρ F, R * D = 0 ∧ Δ = R + W * L :=
    ⟨Δ - W * L, by simp [Matrix.sub_mul, Matrix.mul_assoc, left, hW], by simp⟩
  have kills' {κ : Type} (Z : Matrix E κ F) : R * (D * Z) = 0 := by rw [← Matrix.mul_assoc, kills, Matrix.zero_mul]
  have left' (Z : Matrix E ι F) : L * (D * Z) = Z := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]
  have unit : IsUnit (1 + D * R) := by simp [isUnit_iff_isUnit_det, det_one_add_mul_comm D, kills]
  have second (Y : Matrix ρ ι F) (V : Matrix E ι F) :
      u (Y + D * (V + (R + W * L) * Y)) = u (Y + D * V + D * W * (L * (Y + D * V) - V)) := by
    refine Eq.trans (congrArg u ?_) (hu _ _ unit)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, kills', left', add_sub_cancel_right,
      Matrix.mul_zero]
    abel
  simp only [second]
  rw [hW, Law.ex_comm, Law.ex_congr _ fun V => mean_add_right (D * V) fun Y => u Y * u (Y + D * W * (L * Y - V)), Law.ex_comm,
    ← mean_mul_along]
  refine Law.ex_congr _ fun Y => (Law.ex_const_mul ..).trans (congrArg _ ?_)
  exact mean_of_leftInverse (L * Y - ·) (L * Y - ·) (sub_sub_cancel _) fun V => u (Y + D * W * V)

/-- With probability `c = q^(-e²)`, two of the neighbors are the same code. -/
theorem le_mean_sq_neighborMean [DecidableEq ρ] (hu : RowInvariant u) (full : D.rank = card E) :
    1 / Nat.card (Matrix E E F) * (𝔼 Y, u Y ^ 2) + (1 - 1 / Nat.card (Matrix E E F)) * 𝔼 Y, along D u Y ^ 2 ≤
      𝔼 Y, 𝔼 V, neighborMean u Y D V ^ 2 := by
  classical
  have square (Y : Matrix ρ ι F) : 𝔼 V, neighborMean u Y D V ^ 2 =
      𝔼 Δ : Matrix E ρ F, 𝔼 V : Matrix E ι F, u (Y + D * V) * u (Y + D * (V + Δ * Y)) :=
    mean_sq_shift (fun Δ : Matrix E ρ F => Δ * Y) (fun _ _ => Matrix.add_mul ..) fun V => u (Y + D * V)
  simp only [square]
  rw [Law.ex_comm, ← pr_mul_independent full (0 : Matrix E E F), ← Law.ex_ite]
  refine Law.ex_mono _ fun Δ => ?_
  rw [neighbor_correlation hu full]
  split
  · next same => simp [same, along]
  · exact mean_sq_along_anti D u _

/-- Averaging over `D` as well leaves no more than `e` steps do. -/
theorem mean_sq_mean_neighborMean_le (u : Matrix ρ ι F → ℝ) :
    𝔼 Y, 𝔼 V : Matrix E ι F, (𝔼 D, neighborMean u Y D V) ^ 2 ≤ 𝔼 Y, u Y * T (card E) u Y :=
  calc 𝔼 Y, 𝔼 V : Matrix E ι F, (𝔼 D, neighborMean u Y D V) ^ 2
      ≤ 𝔼 Y, 𝔼 V : Matrix E ι F, 𝔼 Ξ : Matrix E ρ F, (𝔼 D : Matrix ρ E F, u (Y + D * (V + Ξ * Y))) ^ 2 :=
        Law.ex_mono _ fun Y => Law.ex_mono _ fun V => (congrArg (· ^ 2) (Law.ex_comm ..)).trans_le (Law.ex_sq_le _ _)
    _ = 𝔼 V : Matrix E ι F, 𝔼 Y, (𝔼 D : Matrix ρ E F, u (Y + D * V)) ^ 2 := by
        refine Eq.trans (Law.ex_congr _ fun Y => ?_) (Law.ex_comm ..)
        rw [Law.ex_comm]
        simp only [mean_add_right _ fun V : Matrix E ι F => (𝔼 D : Matrix ρ E F, u (Y + D * V)) ^ 2, Law.ex_const]
    _ = 𝔼 V : Matrix E ι F, 𝔼 D : Matrix ρ E F, 𝔼 Y, u Y * u (Y + D * V) :=
        Law.ex_congr _ fun V => mean_sq_shift (fun D : Matrix ρ E F => D * V) (fun _ _ => Matrix.add_mul ..) u
    _ = 𝔼 Y, u Y * T (card E) u Y := by
        rw [Law.ex_comm]
        simp only [Law.ex_comm _ (unif (Matrix ρ ι F)), Law.ex_const_mul, T_card]

/-- The variance of the terms over the auxiliary columns `D` is a constant share of what `e` steps remove from `u`. -/
theorem le_variance_neighborMean [DecidableEq ρ] (hu : RowInvariant u) (bound : ∀ Y, |u Y| ≤ 1) :
    1 / Nat.card (Matrix E E F) * (𝔼 Y, u Y ^ 2 - 𝔼 Y, u Y * T (card E) u Y) - ℙ[D : Matrix ρ E F, D.rank ≠ card E] ≤
      𝔼 Y, 𝔼 V : Matrix E ι F, Var fun D => neighborMean u Y D V := by
  have c_le : (1 : ℝ) / Nat.card (Matrix E E F) ≤ 1 := (one_div _).trans_le (Nat.cast_inv_le_one _)
  have each (D : Matrix ρ E F) :
      1 / Nat.card (Matrix E E F) * (𝔼 Y, u Y ^ 2) + (1 - 1 / Nat.card (Matrix E E F)) * 𝔼 Y, along D u Y ^ 2 ≤
        𝔼 Y, 𝔼 V, neighborMean u Y D V ^ 2 + if D.rank ≠ card E then 1 else 0 := by
    split
    · have small := ex_sq_le_one (unif _) bound
      have nonneg : 0 ≤ 𝔼 Y, 𝔼 V, neighborMean u Y D V ^ 2 := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _
      linarith [mul_le_mul_of_nonneg_left (mean_sq_along_le D u) (sub_nonneg.2 c_le)]
    · next full => exact (le_mean_sq_neighborMean hu (not_not.1 full)).trans_eq (add_zero _).symm
  have total := Law.ex_mono (unif _) each
  rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← mean_mul_T_eq, ← Law.pr_eq] at total
  simp only [Law.ex_comm (unif (Matrix ρ E F))] at total
  simp only [Law.variance_eq, Law.ex_sub]
  linarith [mean_sq_mean_neighborMean_le (E := E) u]

end SearchToDecision
