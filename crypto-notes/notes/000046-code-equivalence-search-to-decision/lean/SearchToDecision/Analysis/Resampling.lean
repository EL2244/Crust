import SearchToDecision.Analysis.Noise
import SearchToDecision.Codes.FullRank

/-!
# Resampling rows

The operator `along D` averages a function over adding a uniform matrix whose columns lie in the column space of `D`. When `D`
consists of unit vectors, it resamples some rows, and is the operator `𝒬ₑ` of Section 6.2. It is an orthogonal projection, and its
mean over `D` is `T`.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E E' ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype E'] [Fintype ι]

/-- The mean of `f (Y + D V)` over `V`. -/
def along (D : Matrix ρ E F) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 V : Matrix E ι F, f (Y + D * V)

variable (D : Matrix ρ E F) (f : Matrix ρ ι F → ℝ)

theorem along_add_mul (Y : Matrix ρ ι F) (V : Matrix E ι F) : along D f (Y + D * V) = along D f Y := by
  simp only [along, add_assoc, ← Matrix.mul_add]
  exact mean_add_left V fun V => f (Y + D * V)

theorem along_along_mul (W : Matrix E E' F) : along D (along (D * W) f) = along D f := funext fun Y =>
  calc 𝔼 V : Matrix E ι F, 𝔼 V' : Matrix E' ι F, f (Y + D * V + D * W * V')
      = 𝔼 V' : Matrix E' ι F, along D f (Y + D * (W * V')) := by
        rw [Law.ex_comm]
        exact Law.ex_congr _ fun V' => Law.ex_congr _ fun V => by rw [Matrix.mul_assoc, add_right_comm]
    _ = along D f Y := by simp only [along_add_mul, Law.ex_const]

variable [Fintype ρ]

theorem mean_along : 𝔼 Y, along D f Y = 𝔼 Y, f Y := by
  simp only [along]
  rw [Law.ex_comm]
  simp only [mean_add_right _ f, Law.ex_const]

theorem mean_mul_along : 𝔼 Y, f Y * along D f Y = 𝔼 Y, along D f Y ^ 2 := by
  rw [← mean_along D fun Y => f Y * along D f Y]
  refine Law.ex_congr _ fun Y => ?_
  rw [along, sq]
  simp only [along_add_mul]
  exact Law.ex_mul_const ..

theorem mean_sq_along_le : 𝔼 Y, along D f Y ^ 2 ≤ 𝔼 Y, f Y ^ 2 :=
  (Law.ex_mono _ fun _ => Law.ex_sq_le _ _).trans_eq (mean_along D fun Y => f Y ^ 2)

/-- Resampling more leaves less. -/
theorem mean_sq_along_anti (W : Matrix E E' F) : 𝔼 Y, along D f Y ^ 2 ≤ 𝔼 Y, along (D * W) f Y ^ 2 := by
  simpa only [along_along_mul] using mean_sq_along_le D (along (D * W) f)

variable (E) in
theorem mean_mul_T_eq : 𝔼 Y, f Y * T (card E) f Y = 𝔼 D : Matrix ρ E F, 𝔼 Y, along D f Y ^ 2 := by
  simp only [← mean_mul_along]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun Y => by rw [Law.ex_const_mul, T_card]; rfl

theorem mean_mul_T_nonneg (m : ℕ) : 0 ≤ 𝔼 Y, f Y * T m f Y := by
  rw [← Fintype.card_fin m, mean_mul_T_eq]
  exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _

variable [DecidableEq ρ] {f}

theorem RowInvariant.mean_sq_along_unit_mul (hf : RowInvariant f) {S : Matrix ρ ρ F} (hS : IsUnit S) :
    𝔼 Y, along (S * D) f Y ^ 2 = 𝔼 Y, along D f Y ^ 2 := by
  rw [← mean_unit_mul hS fun Y => along (S * D) f Y ^ 2]
  simp only [along, Matrix.mul_assoc, ← Matrix.mul_add, hf S _ hS]

variable {D}

/-- For a function of codes, resampling `d` rows does at least as much as `d` steps. -/
theorem RowInvariant.mean_sq_along_le_T (hf : RowInvariant f) {d : ℕ} (rank : d ≤ D.rank) :
    𝔼 Y, along D f Y ^ 2 ≤ 𝔼 Y, f Y * SearchToDecision.T d f Y := by
  rw [← Fintype.card_fin d, mean_mul_T_eq]
  refine Law.const_le_ex _ fun D' => ?_
  obtain ⟨S, W, hS, moves⟩ := exists_unit_mul_eq_mul (D'.rank_le_card_width.trans ((Fintype.card_fin d).trans_le rank))
  rw [← hf.mean_sq_along_unit_mul D' hS, moves]
  exact mean_sq_along_anti D f W

end SearchToDecision
