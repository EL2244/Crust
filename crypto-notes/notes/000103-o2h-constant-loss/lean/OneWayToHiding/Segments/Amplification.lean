import OneWayToHiding.Segments.Passes
import Shared.Quantum.Operators
import Shared.LinearAlgebra.SingularValues

/-! # Passing back and forth through a segment (Steps 1 and 3 of Theorem 13.2)

`Y` is what the measured run does to a state that gets through the segment. In its singular basis, each coordinate is
amplified on its own. -/

noncomputable section
namespace OneWayToHiding.Segments
open Matrix Shared.Quantum Real
variable {ι : Type} [Fintype ι]

/-- The part of the state with no raised flag after `j` more passes, given its present and its previous value.
This is the recurrence of the Chebyshev polynomials, with `Y` and `Yᴴ` in turn. -/
def unflagged (Y : Op ι) : ℕ → (now before : Ket ι) → Ket ι
  | 0, now, _ => now
  | j + 1, now, before => unflagged Yᴴ j (Y *ᵥ now + Y *ᵥ now - before) now

/-- The probability that a flag is raised after a random number of passes, if `Φ` enters the segment. -/
def amplified (s : ℕ) (Y : Op ι) (Φ : Ket ι) : ℝ := (passes s).ex fun j => normSq Φ - normSq (unflagged Y j Φ (Y *ᵥ Φ))

/-- The vector whose coordinates in the basis `V` are `r m * ω m`. -/
def scaled (V : Op ι) (ω : Ket ι) (r : ι → ℝ) : Ket ι := V *ᵥ fun m => r m * ω m

theorem scaled_add (V : Op ι) (ω : Ket ι) (r r' : ι → ℝ) : scaled V ω r + scaled V ω r' = scaled V ω fun m => r m + r' m := by
  simp only [scaled, ← mulVec_add, Complex.ofReal_add, add_mul]; rfl

theorem scaled_sub (V : Op ι) (ω : Ket ι) (r r' : ι → ℝ) : scaled V ω r - scaled V ω r' = scaled V ω fun m => r m - r' m := by
  simp only [scaled, ← mulVec_sub, Complex.ofReal_sub, sub_mul]; rfl

variable [DecidableEq ι]

/-- `Y` takes the orthonormal basis `V` to the orthonormal basis `U`, and shrinks vector `m` by `cos (θ m)`. -/
structure HasAngles (Y V U : Op ι) (θ : ι → ℝ) : Prop where
  source : IsUnitary V
  target : IsUnitary U
  eq : Y = U * diagonal (fun m => ((cos (θ m) : ℝ) : ℂ)) * Vᴴ

variable {Y V U : Op ι} {θ : ι → ℝ}

theorem exists_angles (contraction : ∀ ψ, normSq (Y *ᵥ ψ) ≤ normSq ψ) : ∃ V U θ, HasAngles Y V U θ := by
  obtain ⟨U, hU, V, hV, svd⟩ := Y.exists_svd_unitary
  rw [← isUnitary_iff_mem] at hU hV
  have small : Y.opNorm ≤ 1 := opNorm_le_bound zero_le_one fun ψ => by rw [one_mul]; exact norm₂_le_norm₂.2 (contraction ψ)
  have cosine (m) : cos (arccos (Y.singularValues m)) = Y.singularValues m :=
    cos_arccos (by linarith [Y.singularValues_nonneg m]) ((Y.singularValues_le_opNorm m).trans small)
  exact ⟨V, U, fun m => arccos (Y.singularValues m), hV, hU, by simp only [cosine]; exact svd⟩

theorem normSq_scaled (hV : IsUnitary V) (ω : Ket ι) (r : ι → ℝ) : normSq (scaled V ω r) = ∑ m, r m ^ 2 * ‖ω m‖ ^ 2 := by
  rw [scaled, IsIsometry.normSq_mulVec hV]
  simp only [normSq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem exists_scaled (hV : IsUnitary V) (Φ : Ket ι) : ∃ ω, Φ = scaled V ω fun _ => 1 :=
  ⟨Vᴴ *ᵥ Φ, by
    simp only [scaled, Complex.ofReal_one, one_mul]
    exact (one_mulVec Φ).symm.trans (IsIsometry.mul_conjTranspose hV ▸ (mulVec_mulVec ..).symm)⟩

namespace HasAngles
variable (h : HasAngles Y V U θ) (ω : Ket ι)
include h

theorem adjoint : HasAngles Yᴴ U V θ := ⟨h.target, h.source, by
  rw [h.eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc,
    show star (fun m => ((cos (θ m) : ℝ) : ℂ)) = _ from funext fun _ => Complex.conj_ofReal _]⟩

theorem mulVec_scaled (r : ι → ℝ) : Y *ᵥ scaled V ω r = scaled U ω fun m => cos (θ m) * r m := by
  rw [h.eq, scaled, mulVec_mulVec, Matrix.mul_assoc, IsIsometry.conjTranspose_mul h.source, Matrix.mul_one, ← mulVec_mulVec]
  exact congrArg (U *ᵥ ·) (funext fun m => by rw [mulVec_diagonal, Complex.ofReal_mul, mul_assoc])

theorem normSq_unflagged (j : ℕ) (x : ι → ℝ) :
    normSq (unflagged Y j (scaled V ω fun m => cos (x m)) (scaled U ω fun m => cos (x m - θ m))) =
      ∑ m, cos (x m + j * θ m) ^ 2 * ‖ω m‖ ^ 2 := by
  induction j generalizing Y V U x with
  | zero => rw [unflagged, normSq_scaled h.source]; simp only [Nat.cast_zero, zero_mul, add_zero]
  | succ j ih =>
    have next (m) : cos (θ m) * cos (x m) + cos (θ m) * cos (x m) - cos (x m - θ m) = cos (x m + θ m) := by
      rw [cos_add, cos_sub]; ring
    have := ih h.adjoint fun m => x m + θ m
    simp only [add_sub_cancel_right] at this
    rw [unflagged, h.mulVec_scaled, scaled_add, scaled_sub, funext next, this]
    exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_succ, add_one_mul, add_right_comm, add_assoc]

/-- One pass catches coordinate `m` with probability sin² θ. -/
theorem loss_eq (r : ι → ℝ) :
    normSq (scaled V ω r) - normSq (Y *ᵥ scaled V ω r) = ∑ m, sin (θ m) ^ 2 * r m ^ 2 * ‖ω m‖ ^ 2 := by
  rw [h.mulVec_scaled, normSq_scaled h.source, normSq_scaled h.target, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [sin_sq]; ring

/-- **Step 1.** And `j` passes catch it with probability sin² (jθ). -/
theorem amplified_eq (s : ℕ) :
    amplified s Y (scaled V ω fun _ => 1) = ∑ m, (passes s).ex (fun j => sin (j * θ m) ^ 2) * ‖ω m‖ ^ 2 := by
  simp only [← Law.ex_mul_const, ← Law.ex_sum]
  refine (passes s).ex_congr fun j => ?_
  have := h.normSq_unflagged ω j fun _ => 0
  simp only [cos_zero, zero_sub, cos_neg, zero_add] at this
  simp only [h.mulVec_scaled, mul_one, this, normSq_scaled h.source, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [sin_sq]; ring

end HasAngles

variable (contraction : ∀ ψ, normSq (Y *ᵥ ψ) ≤ normSq ψ) (s : ℕ) (Φ : Ket ι)
include contraction

/-- Amplification gains at most the factor κ/2. -/
theorem amplified_le : 2 * amplified s Y Φ ≤ gain s * (normSq Φ - normSq (Y *ᵥ Φ)) := by
  obtain ⟨V, U, θ, h⟩ := exists_angles contraction
  obtain ⟨ω, rfl⟩ := exists_scaled h.source Φ
  simp only [h.amplified_eq, h.loss_eq, Finset.mul_sum, ← mul_assoc, one_pow, mul_one]
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (ex_sin_sq_le s _) (sq_nonneg _)

/-- **Step 3.** The state splits into a part `L` on which the gain is achieved, and a rest that is caught half of the time. -/
theorem exists_light_part : ∃ L, normSq (Φ - L) + gain s * (normSq L - normSq (Y *ᵥ L)) ≤ 2 * amplified s Y Φ := by
  obtain ⟨V, U, θ, h⟩ := exists_angles contraction
  obtain ⟨ω, rfl⟩ := exists_scaled h.source Φ
  refine ⟨scaled V ω fun m => 1 / (1 + gain s * sin (θ m) ^ 2), ?_⟩
  rw [h.amplified_eq, h.loss_eq, scaled_sub, normSq_scaled h.source]
  simp only [Finset.mul_sum, ← mul_assoc, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ (le_ex_sin_sq s _)) (sq_nonneg _)
  have : 0 ≤ gain s * sin (θ m) ^ 2 := by unfold gain; positivity
  generalize gain s * sin (θ m) ^ 2 = u at this
  field_simp; ring

end OneWayToHiding.Segments
