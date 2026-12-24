import SearchToDecision.Analysis.Fourier
import SearchToDecision.Codes.FullRank
import SearchToDecision.Codes.LowWeight
import SearchToDecision.RareSets.Mass
import Shared.Algebra.Counting.RandomMatrix

/-!
# A function of a code depends on a constant fraction of the columns

A few columns of a random generator matrix are independent, so they say nothing about the code. Hence a function of the code
has almost no Fourier weight on matrices with few nonzero columns, and resampling one random column destroys a constant share
of its variance. This is the second half of the proof of Lemma 7.3.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

namespace ColumnGap
open RareSets
variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [DecidableEq ι]

variable (F) in
/-- Multiplication by this matrix keeps the columns in `S` and clears the others. -/
def keep (S : Finset ι) : Matrix ι ι F := diagonal fun j => if j ∈ S then 1 else 0

/-- The covariance of the values of `f` before and after the columns in `S` are resampled. -/
def resampledCov (f : Matrix ρ ι F → ℝ) (S : Finset ι) : ℝ :=
  (𝔼 Z : Matrix ρ ι F, 𝔼 Y, f Y * f (Y + Z * keep F S)) - (𝔼 Y, f Y) ^ 2

variable [DecidableEq ρ] {f : Matrix ρ ι F → ℝ}

/-- If only a few columns `S` are left as they are, the two values are almost uncorrelated. -/
theorem resampledCov_compl_le (rows : RowInvariant f) (bounded : ∀ Y, |f Y| ≤ 1) (S : Finset ι) :
    resampledCov f Sᶜ ≤ 4 * ((card F : ℝ) ^ S.card / (card F : ℝ) ^ card ρ) := by
  let given (Y : Matrix ρ ι F) : ℝ := 𝔼 Z : Matrix ρ ι F, f (Y + Z * keep F Sᶜ)
  let Dependent (Y : Matrix ρ ι F) : Prop := (Y.submatrix id (Subtype.val : S → ι)).rank ≠ card S
  have given_le (Y) : |given Y| ≤ 1 := Law.abs_ex_le_const _ fun _ => bounded _
  -- The mean of `f` given the columns in `S` is the same whenever these are independent.
  have same {Y Y'} (hY : ¬Dependent Y) (hY' : ¬Dependent Y') : given Y' = given Y := by
    obtain ⟨U, unit, maps⟩ := exists_unit_mul_eq (not_not.1 hY) (not_not.1 hY')
    have agree : Y' + (U * Y - Y') * keep F Sᶜ = U * Y := by
      ext r j
      by_cases hj : j ∈ S
      · have entry : (U * Y) r j = Y' r j := congrFun (congrFun maps r) ⟨j, hj⟩
        simp [keep, hj, entry]
      · simp [keep, hj]
    refine ((mean_add_left (U * Y - Y') _).symm.trans (mean_unit_mul unit _).symm).trans (Law.ex_congr _ fun Z => ?_)
    rw [Matrix.add_mul, ← add_assoc, agree, Matrix.mul_assoc, ← Matrix.mul_add, rows U _ unit]
  obtain ⟨c, c_le, constant⟩ : ∃ c, |c| ≤ 1 ∧ ∀ Y, ¬Dependent Y → given Y = c := by
    by_cases some : ∃ Y, ¬Dependent Y
    · exact ⟨given some.choose, given_le _, fun _ => same some.choose_spec⟩
    · exact ⟨0, by simp, fun Y hY => (some ⟨Y, hY⟩).elim⟩
  have rare : ℙ[Y, Dependent Y] ≤ (card F : ℝ) ^ S.card / (card F : ℝ) ^ card ρ := by
    refine le_of_eq_of_le ?_ ((pr_rank_ne_card_width_le (m := ρ) (n := S) (K := F)).trans_eq (by rw [Fintype.card_coe]))
    exact mean_surjective (fun Y : Matrix ρ ι F => Y.submatrix id (Subtype.val : S → ι)) (fun _ _ => rfl)
      (fun P => ⟨.of fun r j => if hj : j ∈ S then P r ⟨j, hj⟩ else 0, by ext r j; simp⟩) fun P => ind (P.rank ≠ card S)
  have gap (Y) : |given Y - c| ≤ 2 := abs_sub_le_two (given_le Y) c_le
  have centered (Y) : |f Y - 𝔼 Y, f Y| ≤ 2 := abs_sub_le_two (bounded Y) (Law.abs_ex_le_const _ bounded)
  have mean_given : 𝔼 Y, given Y = 𝔼 Y, f Y := (Law.ex_comm ..).trans (by simp only [mean_add_right, Law.ex_const])
  have close := abs_ex_sub_le_of_eq_off (unif _) (f := fun Y => (f Y - 𝔼 Y, f Y) * (given Y - c)) (g := fun _ => 0)
    (bad := fun Y => Dependent Y) (C := 2 * 2) (fun Y => by grw [sub_zero, abs_mul, centered, gap])
    fun Y hY => by rw [constant Y hY, sub_self, mul_zero]
  have expand : resampledCov f Sᶜ = 𝔼 Y, (f Y - 𝔼 Y, f Y) * (given Y - c) := by
    have : 𝔼 Z : Matrix ρ ι F, 𝔼 Y, f Y * f (Y + Z * keep F Sᶜ) = 𝔼 Y, f Y * given Y :=
      (Law.ex_comm ..).trans (Law.ex_congr _ fun _ => Law.ex_const_mul ..)
    simp only [resampledCov, this, sub_mul, mul_sub, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const, mean_given]
    ring
  rw [Law.ex_const, sub_zero, ← expand] at close
  linarith only [le_abs_self (resampledCov f Sᶜ), close, rare]

variable [DecidableEq F]

/-- Resampling keeps the Fourier weight of the frequencies that vanish on the resampled columns. -/
theorem resampledCov_eq (f : Matrix ρ ι F → ℝ) (S : Finset ι) :
    resampledCov f S = ∑ Ξ ∈ Finset.univ.erase 0, fourierWeight f Ξ * ind (∀ j ∈ S, ∀ r, Ξ r j = 0) := by
  have vanishes (Ξ : Matrix ρ ι F) : Ξ * (keep F S)ᵀ = 0 ↔ ∀ j ∈ S, ∀ r, Ξ r j = 0 := by
    rw [keep, diagonal_transpose, ← Matrix.ext_iff, forall_comm]
    exact forall_congr' fun j => by by_cases hj : j ∈ S <;> simp [hj]
  rw [resampledCov, mean_autocorrelation f (fun Z : Matrix ρ ι F => Z * keep F S) (· * (keep F S)ᵀ) fun Ξ Z => pair_mul_right ..,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), ite_eq_left (Matrix.zero_mul _), fourierWeight_zero, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun Ξ _ => ?_
  rw [← vanishes]
  by_cases h : Ξ * (keep F S)ᵀ = 0 <;> simp [ind, h]

variable [Nonempty ι] {g : ℕ}

omit [Fintype F] [DecidableEq ι] in
theorem pr_entry_eq_zero_le (hg : 0 < g) {v : ι → F} (heavy : ¬LowWeight g v) : ℙ[j, v j = 0] ≤ 1 - 1 / g := by
  have nonzero : 1 / g ≤ ℙ[j, ¬v j = 0] := by
    rw [pr_unif, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast (not_le.1 heavy).le
  rw [Law.pr_not] at nonzero
  linarith

/-- Resampling one random column destroys the share `1/g` of the variance, up to a negligible error. -/
theorem mean_resampledCov_le (hg : 0 < g) (rows : RowInvariant f) (bounded : ∀ Y, |f Y| ≤ 1) : 𝔼 j : ι, resampledCov f {j} ≤
    Var f * (1 - 1 / g) + lowWeightCount F ι g * (4 * ((card F : ℝ) ^ (card ι / g) / (card F : ℝ) ^ card ρ)) := by
  have := Fintype.ofFinite {v : ι → F // LowWeight g v}
  let support (v : {v : ι → F // LowWeight g v}) : Finset ι := {j | v.1 j ≠ 0}
  -- A frequency has many nonzero columns, or it is supported where some vector of low weight is.
  have dichotomy (Ξ : Matrix ρ ι F) :
      ℙ[j : ι, ∀ r, Ξ r j = 0] ≤ 1 - 1 / g + ∑ v, ind (∀ j ∈ (support v)ᶜ, ∀ r, Ξ r j = 0) := by
    obtain ⟨v, hv⟩ : ∃ v : ι → F, ∀ j, (∀ r, Ξ r j = 0) ↔ v j = 0 :=
      ⟨fun j => if ∀ r, Ξ r j = 0 then 0 else 1, fun j => by simp⟩
    simp only [hv]
    by_cases low : LowWeight g v
    · have term := Finset.single_le_sum (f := fun w => ind (∀ j ∈ (support w)ᶜ, v j = 0)) (fun _ _ => ind_nonneg _)
        (Finset.mem_univ ⟨v, low⟩)
      rw [ind_true (by simp [support])] at term
      linarith [Law.pr_le_one (unif ι) fun j => v j = 0, div_le_self (zero_le_one' ℝ) (Nat.one_le_cast.2 hg)]
    · exact (pr_entry_eq_zero_le hg low).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ind_nonneg _))
  have small (v) : resampledCov f (support v)ᶜ ≤ 4 * ((card F : ℝ) ^ (card ι / g) / (card F : ℝ) ^ card ρ) := by
    have weight : (support v).card ≤ card ι / g := (Nat.le_div_iff_mul_le hg).2 ((mul_comm ..).trans_le v.2)
    grw [resampledCov_compl_le rows bounded, weight]
    exact Nat.one_le_cast.2 Fintype.card_pos
  calc _ = ∑ Ξ ∈ Finset.univ.erase 0, fourierWeight f Ξ * ℙ[j : ι, ∀ r, Ξ r j = 0] := by
        simp only [resampledCov_eq, Finset.mem_singleton, forall_eq, Law.ex_sum, Law.ex_const_mul, pr_eq_ex_ind]
    _ ≤ _ := Finset.sum_le_sum fun Ξ _ => mul_le_mul_of_nonneg_left (dichotomy Ξ) (fourierWeight_nonneg f Ξ)
    _ = Var f * (1 - 1 / g) + ∑ v, resampledCov f (support v)ᶜ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, resampledCov_eq]
        rw [variance_eq_sum_fourierWeight, Finset.sum_comm]
    _ ≤ _ := by
        grw [Finset.sum_le_card_nsmul _ _ _ fun v _ => small v]
        rw [nsmul_eq_mul, Finset.card_univ, lowWeightCount, Nat.card_eq_fintype_card]

end ColumnGap

end SearchToDecision
