import SearchToDecision.Codes.Shortening
import SearchToDecision.Analysis.Resampling

/-!
# Codes that are shortened at different columns are weakly correlated

This is the fact behind parts (b) and (c) of Lemma 8.1. A code is shortened at some columns `P`, and we evaluate `y` on the
result. Suppose that `d` of these columns can be resampled without changing some other function `z`. Resampling them replaces
`d` rows of the shortened code by new ones, just as `d` steps of the operator `T` do. So only the part of `y` that survives `d`
steps can be correlated with `z`.

The resampling adds `w Λ` to `P`, for a uniform matrix `w` with `d` columns and a fixed matrix `Λ` of rank `d`. It may also add
some `w C` to the other columns.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F D E ρ ι : Type} [Field F] [Fintype F] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype ρ]
  [DecidableEq ρ] [Fintype ι] {y : Matrix ρ ι F → ℝ} {Λ : Matrix D E F} {R : Matrix E D F}

/-- For a generator matrix `(I B; 0 A)`, the resampling adds random rows to `A` in the directions of the lower part `w₂` of
`w`. -/
theorem mean_shortened_resampled (hy : RowInvariant y) (onto : Λ * R = 1) (w₁ : Matrix E D F) {w₂ : Matrix ρ D F}
    (full : w₂.rank = card D) (A : Matrix ρ ι F) :
    𝔼 B : Matrix E ι F, shortened y (fromRows 1 0 + fromRows w₁ w₂ * Λ) (fromRows B A) = along w₂ y A := by
  obtain ⟨N, hN⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  let S : Matrix (E ⊕ ρ) (E ⊕ ρ) F := fromBlocks 1 (w₁ * N) 0 1
  have unit : IsUnit S := isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, isUnit_one⟩
  have front : fromRows (1 : Matrix E E F) 0 + fromRows w₁ w₂ * Λ = S * fromRows (1 : Matrix E E F) (w₂ * Λ) := by
    have : w₁ * N * (w₂ * Λ) = w₁ * Λ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul]
    simp [S, fromBlocks_mul_fromRows, fromRows_mul, fromRows_add, this]
  have back (B : Matrix E ι F) : fromRows (B + w₁ * N * A) A = S * fromRows B A := by simp [S, fromBlocks_mul_fromRows]
  rw [← mean_add_right (w₁ * N * A), along, ← mean_surjective (fun B : Matrix E ι F => -Λ * B) (Matrix.mul_add _)
    fun V => ⟨-R * V, by simp [← Matrix.mul_assoc, onto]⟩]
  refine Law.ex_congr _ fun B => ?_
  rw [front, back, shortened_unit_mul hy unit, shortened_fromRows_one hy]
  simp [sub_eq_add_neg, Matrix.mul_assoc]

/-- The correlation of the values before and after the resampling, for a generator matrix `(I B; 0 A)`. -/
theorem resampled_correlation_standard (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1) (onto : Λ * R = 1) :
    𝔼 w : Matrix (E ⊕ ρ) D F, 𝔼 Z : Matrix (E ⊕ ρ) ι F, shortened y (fromRows 1 0) Z * shortened y (fromRows 1 0 + w * Λ) Z ≤
      (𝔼 Y, y Y * T (card D) y Y) + (card F : ℝ) ^ card D / (card F : ℝ) ^ card ρ := by
  classical
  grw [← pr_rank_ne_card_width_le]
  rw [mean_fromRows, mean_mul_T_eq, Law.pr_eq, ← Law.ex_add]
  refine Law.ex_le_const _ fun w₁ => Law.ex_mono _ fun w₂ => ?_
  by_cases full : w₂.rank = card D
  · rw [ite_eq_right (not_not.2 full), add_zero, ← mean_mul_along, mean_fromRows, Law.ex_comm]
    simp only [shortened_fromRows_one hy, Matrix.zero_mul, sub_zero, Law.ex_const_mul,
      mean_shortened_resampled hy onto w₁ full, le_refl]
  · rw [ite_eq_left full]
    refine le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (Law.ex_le_const _ fun Z => ?_)
    exact (le_abs_self _).trans (abs_mul_le_one (abs_shortened_le bound _ _) (abs_shortened_le bound _ _))

/-- Row operations reduce every `P` to that case, and the term `w C` is absorbed by subtracting a multiple of `P` from `Z`. -/
theorem resampled_correlation (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1) (onto : Λ * R = 1) (C : Matrix D ι F)
    (P : Matrix (E ⊕ ρ) E F) :
    𝔼 w : Matrix (E ⊕ ρ) D F, 𝔼 Z : Matrix (E ⊕ ρ) ι F, shortened y P Z * shortened y (P + w * Λ) (Z + w * C) ≤
      (𝔼 Y, y Y * T (card D) y Y) + (card F : ℝ) ^ card D / (card F : ℝ) ^ card ρ := by
  by_cases full : P.rank = card E
  · obtain ⟨S, unit, reduces⟩ := exists_rowReduces_iff.2 full
    refine le_trans (ge_of_eq ?_) (resampled_correlation_standard hy bound onto)
    refine (mean_unit_mul unit _).symm.trans (Law.ex_congr _ fun w => ?_)
    refine (mean_unit_mul unit _).symm.trans (Eq.symm ?_)
    refine (mean_add_right (P * (R * C)) _).symm.trans (Law.ex_congr _ fun Z => ?_)
    have absorb : Z + P * (R * C) + w * C = Z + (P + w * Λ) * (R * C) := by
      rw [Matrix.add_mul, Matrix.mul_assoc w, ← Matrix.mul_assoc Λ, onto, Matrix.one_mul, add_assoc]
    rw [absorb, shortened_add_mul, shortened_add_mul, ← reduces, Matrix.mul_assoc, ← Matrix.mul_add,
      shortened_unit_mul hy unit, shortened_unit_mul hy unit]
  · have zero (Z : Matrix (E ⊕ ρ) ι F) : shortened y P Z = 0 := reduced_of_rank_ne _ full Z
    simp only [zero, zero_mul, Law.ex_const]
    exact add_nonneg (mean_mul_T_nonneg y _) (by positivity)

/-- If `z` is unchanged by a group of shifts, then `u` may be replaced by its mean over these shifts. -/
theorem sq_mean_mul_le_of_shifts {Ω G : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup G] [Finite G] (u z : Ω → ℝ)
    (shift : G → Ω) (additive : ∀ w w', shift (w + w') = shift w + shift w') (unchanged : ∀ ω w, z (ω + shift w) = z ω) :
    (𝔼 ω, u ω * z ω) ^ 2 ≤ (𝔼 ω, 𝔼 w, u ω * u (ω + shift w)) * 𝔼 ω, z ω ^ 2 := by
  have smoothed : 𝔼 ω, (𝔼 w, u (ω + shift w)) * z ω = 𝔼 ω, u ω * z ω := by
    simp only [← Law.ex_mul_const]
    refine (Law.ex_comm ..).trans ((Law.ex_congr _ fun w => ?_).trans (Law.ex_const _ _))
    simpa only [unchanged] using mean_add_right (shift w) fun ω => u ω * z ω
  rw [← smoothed, Law.ex_comm (unif Ω) (unif G), ← mean_sq_shift shift additive]
  exact Law.ex_mul_sq_le ..

/-- **The correlation of a shortened code with another function.** The generator matrix `(P ω, Z ω)` is uniform, and the shifts
resample `d` of the columns `P` without changing `z`. -/
theorem sq_mean_shortened_mul_le {Ω : Type} [AddCommGroup Ω] [Finite Ω] (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1)
    (P : Ω → Matrix (E ⊕ ρ) E F) (Z : Ω → Matrix (E ⊕ ρ) ι F) (z : Ω → ℝ)
    (uniform : ∀ f : Matrix (E ⊕ ρ) E F → Matrix (E ⊕ ρ) ι F → ℝ, 𝔼 ω, f (P ω) (Z ω) = 𝔼 P, 𝔼 Z, f P Z)
    (shift : Matrix (E ⊕ ρ) D F → Ω) (additive : ∀ w w', shift (w + w') = shift w + shift w') (onto : Λ * R = 1)
    (C : Matrix D ι F) (shift_P : ∀ ω w, P (ω + shift w) = P ω + w * Λ) (shift_Z : ∀ ω w, Z (ω + shift w) = Z ω + w * C)
    (shift_z : ∀ ω w, z (ω + shift w) = z ω) :
    (𝔼 ω, shortened y (P ω) (Z ω) * z ω) ^ 2 ≤
      ((𝔼 Y, y Y * T (card D) y Y) + (card F : ℝ) ^ card D / (card F : ℝ) ^ card ρ) * 𝔼 ω, z ω ^ 2 := by
  refine (sq_mean_mul_le_of_shifts _ z shift additive shift_z).trans
    (mul_le_mul_of_nonneg_right ?_ (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
  simp only [shift_P, shift_Z]
  rw [uniform fun P Z => 𝔼 w : Matrix (E ⊕ ρ) D F, shortened y P Z * shortened y (P + w * Λ) (Z + w * C)]
  exact Law.ex_le_const _ fun P => (Law.ex_comm ..).trans_le (resampled_correlation hy bound onto C P)

end SearchToDecision
