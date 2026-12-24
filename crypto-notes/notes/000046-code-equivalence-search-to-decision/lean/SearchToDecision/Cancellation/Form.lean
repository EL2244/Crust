import SearchToDecision.Cancellation.Shear
import SearchToDecision.Counting.SignedShifts

/-!
# The quadratic form of the columns (Section 11.4)

Each column `c` of `Y`, taken with a scalar `l`, defines a step from `Y`. Shift a random step by it, evaluate `u`, and subtract
the same with the scalar `α l`. This gives one random variable for each column, and the *form* `Φ` is their Gram matrix. Before
the step we may add a random matrix `R`, whose distribution `ν` stands for the paper's `i` further steps.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [DecidableEq ι]

/-- The step that belongs to the column `c` and the scalar `l`. The paper's `τ` is its negative. -/
def columnStep (Y : Matrix ρ ι F) (c : ι) (l : Fˣ) : Step F ρ ι := (fun r => Y r c * l, Pi.single c (l : F)⁻¹)

/-- The random variable of the column `c` and the scalar `l`, at the sample `ω = (R, s)`. -/
def columnDiff (α : Fˣ) (u : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) (ω : Matrix ρ ι F × Step F ρ ι) (c : ι) (l : Fˣ) : ℝ :=
  (u (Y + ω.1 + rankOne (ω.2 - columnStep Y c l)) - u (Y + ω.1 + rankOne (ω.2 - columnStep Y c (α * l)))) / 2

theorem abs_columnDiff_le {u : Matrix ρ ι F → ℝ} (bounded : ∀ Y, |u Y| ≤ 1) (α Y ω c l) : |columnDiff α u Y ω c l| ≤ 1 := by
  rw [columnDiff, abs_div, abs_two, div_le_one two_pos]
  exact abs_sub_le_two (bounded _) (bounded _)

variable [Fintype F]

/-- It has mean zero over the scalar. -/
theorem mean_columnDiff (α : Fˣ) (u : Matrix ρ ι F → ℝ) (Y ω c) : 𝔼 l : Fˣ, columnDiff α u Y ω c l = 0 := by
  simp only [columnDiff]
  rw [Law.ex_div_const, Law.ex_sub, mean_mul_left α fun l => u (Y + ω.1 + rankOne (ω.2 - columnStep Y c l)), sub_self, zero_div]

variable [Fintype ρ] [Fintype ι] (α : Fˣ) (ν : Law (Matrix ρ ι F)) (u : Matrix ρ ι F → ℝ) (l : Fˣ)

/-- The entry `Φ(c, c')` of the form at `Y`. -/
def entry (c c' : ι) (Y : Matrix ρ ι F) : ℝ := (ν.prod (unif _)).ex fun ω => columnDiff α u Y ω c l * columnDiff α u Y ω c' l

/-- The value of the form at the indicator of the columns `B`. -/
def form (B : Finset ι) (Y : Matrix ρ ι F) : ℝ := (ν.prod (unif _)).ex fun ω => (∑ c ∈ B, columnDiff α u Y ω c l) ^ 2

theorem form_eq_sum (B : Finset ι) (Y : Matrix ρ ι F) : form α ν u l B Y = ∑ c ∈ B, ∑ c' ∈ B, entry α ν u l c c' Y :=
  Law.ex_sum_sq _ B fun c ω => columnDiff α u Y ω c l

/-! ## The Fourier expansion

The vector `φ_b` of the frequency `b = (m, w)` has the entry `signedFactor α l ((m Y) c) (w c)` at the column `c`. -/

theorem signedFactor_zero : signedFactor α l 0 0 = 0 := by simp [signedFactor]

theorem norm_signedFactor_le (x y : F) : ‖signedFactor α l x y‖ ≤ 1 := by
  grw [signedFactor, norm_div, norm_sub_le]
  simp

variable [DecidableEq ρ]

theorem fourier_columnDiff (Y R : Matrix ρ ι F) (c : ι) (b : Step F ρ ι) :
    fourier (fun s => columnDiff α u Y (R, s) c l) b = signedFactor α l ((b.1 ᵥ* Y) c) (b.2 c) * derivative u (Y + R) b := by
  have shift (l : Fˣ) : fourier (fun s => u (Y + R + rankOne (s - columnStep Y c l))) b =
      χ (-((b.1 ᵥ* Y) c * l + b.2 c * (l : F)⁻¹)) * derivative u (Y + R) b := by
    have paired : pair b (columnStep Y c l) = (b.1 ᵥ* Y) c * l + b.2 c * (l : F)⁻¹ := by
      simp only [pair_prod, pair_vector, columnStep, dotProduct_single]
      simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc]
    simp only [sub_eq_add_neg, ← paired, ← map_neg]
    exact fourier_translate (fun s => u (Y + R + rankOne s)) b _
  simp only [columnDiff, div_eq_inv_mul]
  rw [fourier_const_mul, fourier_sub, shift, shift, signedFactor, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

theorem mean_sq_sum_columnDiff (Y R : Matrix ρ ι F) (B : Finset ι) (x : ι → ℝ) :
    𝔼 s : Step F ρ ι, (∑ c ∈ B, x c * columnDiff α u Y (R, s) c l) ^ 2 =
      ∑ b : Step F ρ ι, ‖derivative u (Y + R) b‖ ^ 2 * ‖∑ c ∈ B, x c * signedFactor α l ((b.1 ᵥ* Y) c) (b.2 c)‖ ^ 2 := by
  rw [← sum_fourierWeight]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [fourierWeight, fourier_sum, fourier_const_mul, fourier_columnDiff, ← mul_assoc, ← Finset.sum_mul]
  rw [norm_mul, mul_pow, mul_comm]

/-- **Lemma 11.8, last part.** The form of `T u` is at most the mean of the form of `u` on the neighbors, because the steps that
contribute to a frequency do not change its vector. -/
theorem form_T_le (B : Finset ι) (Y : Matrix ρ ι F) : form α ν (T 1 u) l B Y ≤ T 1 (form α ν u l B) Y := by
  classical
  have expand (u : Matrix ρ ι F → ℝ) (Y R) := mean_sq_sum_columnDiff α u l Y R B fun _ => 1
  simp only [one_mul, Complex.ofReal_one] at expand
  rw [T_one_eq (form α ν u l B)]
  simp only [form, Law.ex_prod, expand]
  rw [Law.ex_comm]
  refine ν.ex_mono fun R => ?_
  rw [Law.ex_sum]
  gcongr with b
  grw [sq_derivative_T_le, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun s => ?_
  split_ifs with orthogonal
  · simp only [vecMul_add, Pi.add_apply, vecMul_rankOne, orthogonal, zero_mul, add_zero, add_right_comm Y R, le_refl]
  · rw [zero_mul]
    positivity

/-! ## Symmetry -/

/-- Invertible row operations and monomial maps preserve the distribution `ν`. -/
def Isotropic : Prop := ∀ (S : Matrix ρ ρ F) (g : MonomialMap F ι), IsUnit S → ∀ f, (ν.ex fun R => f (S * R * g.matrix)) = ν.ex f

omit [Fintype F] [DecidableEq ρ] in
theorem rankOne_sub_columnStep (S : Matrix ρ ρ F) (g : MonomialMap F ι) (Y : Matrix ρ ι F) (s : Step F ρ ι) (c : ι) :
    rankOne ((S *ᵥ s.1, s.2 ᵥ* g.matrix) - columnStep (S * Y * g.matrix) c l) =
      S * rankOne (s - columnStep Y (g.perm c) (g.scalar c * l)) * g.matrix := by
  rw [rankOne, rankOne, mul_vecMulVec, vecMulVec_mul]
  congr 1
  · rw [Prod.fst_sub, Prod.fst_sub, mulVec_sub]
    refine congrArg _ (funext fun r => ?_)
    simp only [columnStep, MonomialMap.mul_matrix_apply]
    simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, Units.val_mul]
  · funext j
    by_cases same : j = c <;> simp [columnStep, same, sub_mul]

variable {ν u}

/-- Passing to an equivalent code relabels the columns and their scalars, and otherwise keeps the joint distribution. -/
theorem ex_columnDiff_equivalent (isotropic : Isotropic ν) {S : Matrix ρ ρ F} (hS : IsUnit S) {g : MonomialMap F ι}
    (invariant : ∀ Z, u (S * Z * g.matrix) = u Z) (Y : Matrix ρ ι F) (φ : (ι → Fˣ → ℝ) → ℝ) :
    ((ν.prod (unif _)).ex fun ω => φ (columnDiff α u (S * Y * g.matrix) ω)) =
      (ν.prod (unif _)).ex fun ω => φ fun c l => columnDiff α u Y ω (g.perm c) (g.scalar c * l) := by
  rw [Law.ex_prod, Law.ex_prod, ← isotropic S g hS]
  refine ν.ex_congr fun R => ?_
  obtain ⟨S', inverse⟩ := hS.exists_left_inv
  rw [← mean_of_leftInverse (fun s : Step F ρ ι => (S *ᵥ s.1, s.2 ᵥ* g.matrix)) (fun s => (S' *ᵥ s.1, s.2 ᵥ* g⁻¹.matrix))
    (by simp [inverse])]
  refine Law.ex_congr _ fun s => congrArg φ (funext fun c => funext fun l => ?_)
  simp only [columnDiff, rankOne_sub_columnStep, ← Matrix.add_mul, ← Matrix.mul_add, invariant, mul_left_comm α]

end SearchToDecision.Cancellation
