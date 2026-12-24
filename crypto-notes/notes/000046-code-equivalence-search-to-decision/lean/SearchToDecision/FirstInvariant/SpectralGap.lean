import SearchToDecision.FirstInvariant.Influence
import SearchToDecision.FirstInvariant.ColumnMean

/-!
# Column operations reduce the variance (Lemma 7.3)

If a code has no word of low weight, the multiples of the columns of its generator matrix generate an expanding Cayley graph.
So adding one of them to column `j` has a constant share of the effect of resampling column `j`, and that destroys a constant
share of the variance.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

namespace ColumnGap
open RareSets
variable {F ρ ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [Nonempty ι] {δ : ℝ}

/-- If no hyperplane contains more than the share `1 - δ` of the vectors `c i`, then the walk that adds a random multiple of
one of them has the spectral gap `δ`. -/
theorem cayley_gap (c : ι → ρ → F) (spread : ∀ u ≠ 0, ℙ[i, u ⬝ᵥ c i = 0] ≤ 1 - δ) (φ : (ρ → F) → ℝ) :
    𝔼 i, 𝔼 t : F, 𝔼 x, φ x * φ (x + t • c i) ≤ (1 - δ) * (𝔼 x, φ x ^ 2) + δ * (𝔼 x, φ x) ^ 2 := by
  have eigenvalue (u : ρ → F) (i) : 𝔼 t : F, (χ (pair u (t • c i))).re = ind (u ⬝ᵥ c i = 0) := by
    simp only [pair_vector, dotProduct_smul, smul_eq_mul]
    refine (congrArg Complex.re (cex_χ_mul (u ⬝ᵥ c i))).trans ?_
    by_cases h : u ⬝ᵥ c i = 0 <;> simp [ind, h]
  calc _ = ∑ u, fourierWeight φ u * ℙ[i, u ⬝ᵥ c i = 0] := by
        simp only [autocorrelation_eq, Law.ex_sum, Law.ex_const_mul, eigenvalue, pr_eq_ex_ind]
    _ ≤ (∑ u ∈ Finset.univ.erase 0, fourierWeight φ u * (1 - δ)) + fourierWeight φ 0 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
        unfold fourierWeight
        gcongr with u hu
        · exact spread u (Finset.ne_of_mem_erase hu)
        · grw [Law.pr_le_one, mul_one]
    _ = _ := by rw [← Finset.sum_mul, ← variance_eq_sum_fourierWeight, fourierWeight_zero, Law.variance_eq]; ring

variable [DecidableEq ι] {g : ℕ} {f : Matrix ρ ι F → ℝ}

/-- An operation on column `j` does the share `δ` of what resampling that column does. -/
theorem operate_on_column_le (hg : 0 < g) (δ_nonneg : 0 ≤ δ) (δ_le_one : δ ≤ 1) (δ_le : δ ≤ 1 / g - 1 / card ι)
    (bounded : ∀ Y, |f Y| ≤ 1) (j : ι) : 𝔼 i : ι, 𝔼 t : F, 𝔼 Y, f Y * f (Y * columnOp (i, j, t)) ≤
      (1 - δ) * (𝔼 Y, f Y ^ 2) + δ * (resampledCov f {j} + (𝔼 Y, f Y) ^ 2) +
        ℙ[Y : Matrix ρ ι F, ∃ u ≠ 0, LowWeight g (u ᵥ* Y)] := by
  let column (x : ρ → F) : Matrix ρ ι F := .of fun r l => if l = j then x r else 0
  let generator (Y : Matrix ρ ι F) (i : ι) (r : ρ) : F := if i = j then 0 else -Y r i
  have operate (Y x i t) : (Y + column x) * columnOp (i, j, t) = Y + column (x + t • generator Y i) := by
    ext r l
    rw [mul_columnOp_apply]
    by_cases hl : l = j <;> by_cases hi : i = j <;> simp [column, generator, hl, hi, sub_eq_add_neg, add_assoc, mul_comm]
  have at_code (Y : Matrix ρ ι F) : 𝔼 i : ι, 𝔼 t : F, 𝔼 x, f (Y + column x) * f (Y + column (x + t • generator Y i)) ≤
      (1 - δ) * (𝔼 x, f (Y + column x) ^ 2) + δ * (𝔼 x, f (Y + column x)) ^ 2 + ind (∃ u ≠ 0, LowWeight g (u ᵥ* Y)) := by
    by_cases light : ∃ u ≠ 0, LowWeight g (u ᵥ* Y)
    · rw [ind_true light]
      refine (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
        (abs_le.1 (abs_mul_le_one (bounded _) (bounded _))).2).trans (le_add_of_nonneg_left ?_)
      exact add_nonneg (mul_nonneg (sub_nonneg.2 δ_le_one) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)) (by positivity)
    rw [ind_false light, add_zero]
    refine cayley_gap (generator Y) (fun u hu => ?_) fun x => f (Y + column x)
    have cover (i) (zero : u ⬝ᵥ generator Y i = 0) : i = j ∨ (u ᵥ* Y) i = 0 :=
      (Classical.em _).imp_right fun hi => by simpa [generator, hi, vecMul, dotProduct] using zero
    linarith only [Law.pr_le_add (unif ι) cover, pr_unif_eq j, pr_entry_eq_zero_le hg fun low => light ⟨u, hu, low⟩, δ_le]
  have shift (φ : Matrix ρ ι F → ℝ) : 𝔼 Y : Matrix ρ ι F, 𝔼 x, φ (Y + column x) = 𝔼 Y, φ Y :=
    (Law.ex_comm ..).trans (by simp only [mean_add_right, Law.ex_const])
  have resampled : 𝔼 Y : Matrix ρ ι F, (𝔼 x, f (Y + column x)) ^ 2 = resampledCov f {j} + (𝔼 Y, f Y) ^ 2 := by
    have keep_eq (Z : Matrix ρ ι F) : Z * keep F {j} = column fun r => Z r j := by
      ext r l
      by_cases hl : l = j <;> simp [keep, column, hl]
    rw [resampledCov, sub_add_cancel, mean_sq_orbit_mean (fun (Y : Matrix ρ ι F) x => Y + column x)
      (fun Y => by ext; simp [column]) fun Y x x' => by ext r l; by_cases hl : l = j <;> simp [column, hl, add_assoc]]
    simp only [keep_eq, ← Law.ex_const_mul]
    exact (Law.ex_comm ..).trans (mean_surjective (fun (Z : Matrix ρ ι F) r => Z r j) (fun _ _ => rfl)
      (fun x => ⟨.of fun r _ => x r, rfl⟩) fun x => 𝔼 Y, f Y * f (Y + column x)).symm
  calc _ = 𝔼 i : ι, 𝔼 t : F, 𝔼 Y : Matrix ρ ι F, 𝔼 x, f (Y + column x) * f (Y + column (x + t • generator Y i)) :=
        Law.ex_congr _ fun i => Law.ex_congr _ fun t => (shift _).symm.trans (by simp only [operate])
    _ = _ := (Law.ex_congr _ fun i => Law.ex_comm ..).trans (Law.ex_comm ..)
    _ ≤ _ := Law.ex_mono _ at_code
    _ = _ := by simp only [Law.ex_add, Law.ex_const_mul, resampled, shift fun Y => f Y ^ 2, pr_eq_ex_ind]

/-- **Lemma 7.3 (column operations reduce the variance).** The last term is the error `η`. -/
theorem variance_columnMean_le (hg : 0 < g) (long : 2 * g ≤ card ι) (rows : RowInvariant f) (bounded : ∀ Y, |f Y| ≤ 1) :
    Var (columnMean f) ≤ (1 - 1 / (2 * g ^ 2)) * Var f + lowWeightCount F ι g *
      (4 * ((card F : ℝ) ^ (card ι / g) / (card F : ℝ) ^ card ρ) + (card F : ℝ) ^ card ρ / (card F : ℝ) ^ card ι) := by
  have δ_nonneg : (0 : ℝ) ≤ 1 / g / 2 := by positivity
  have δ_le_one : (1 / g / 2 : ℝ) ≤ 1 := by linarith [div_le_self (zero_le_one' ℝ) (Nat.one_le_cast.2 hg)]
  have δ_le : (1 / card ι : ℝ) ≤ 1 / g / 2 := by grw [← long, Nat.cast_mul, Nat.cast_two, div_div, mul_comm]
  have operations := Law.ex_mono (unif ι) (operate_on_column_le hg δ_nonneg δ_le_one (by linarith) bounded)
  rw [Law.ex_comm, ← mean_mul_columnMean_eq] at operations
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at operations
  have resampling := mul_le_mul_of_nonneg_left (mean_resampledCov_le hg rows bounded) δ_nonneg
  have error := mul_le_of_le_one_left (show (0 : ℝ) ≤
    lowWeightCount F ι g * (4 * ((card F : ℝ) ^ (card ι / g) / (card F : ℝ) ^ card ρ)) by positivity) δ_le_one
  have gap : (1 / (2 * g ^ 2) : ℝ) = 1 / g / 2 * (1 / g) := by ring
  rw [gap, Law.variance_eq _ (columnMean f), mean_columnMean]
  rw [Law.variance_eq] at resampling ⊢
  linarith only [mean_sq_columnMean_le f, operations, resampling, error, pr_lowWeight_word_le (F := F) (ρ := ρ) (ι := ι) g]

end ColumnGap

end SearchToDecision
