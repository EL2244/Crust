import SearchToDecision.Uniformity.HeavyFrequency
import SearchToDecision.Uniformity.GowersNorm
import SearchToDecision.Labels.Guessing
import SearchToDecision.Invariants.Basic

/-!
# One function that sees the heavy frequencies of a whole family

Near a matrix `Y`, an invariant is a function of the step `x = (d, v)`. The Fourier coefficients of its autocorrelation are
nonnegative, so they cannot cancel in an average. We average over all the invariants of a family, over earlier steps, and over
*all* monomial maps. The result `Φ Y x` has no marked columns, and has a large variance in `x` wherever some member of the
family is not uniform. This is the paragraph "Averaging" in the proof of Lemma 11.2.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)
open Cancellation (Step rankOne rankOne_apply derivative)

variable {F ρ ι J : Type} [Field F] [Fintype F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-! ## One function -/

section
variable (m : ℕ) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F)

/-- The autocorrelation of `f` as a function of one step, averaged over `m` earlier steps. The paper writes `Kₘ f (Y, x)`. -/
def stepCorrelation (x : Step F ρ ι) : ℝ := T m (fun Z => 𝔼 z : Step F ρ ι, f (Z + rankOne z) * f (Z + rankOne (z + x))) Y

/-- The weight of the frequency `b`, averaged over `m` earlier steps. -/
def stepWeight (b : Step F ρ ι) : ℝ := T m (fun Z => ‖derivative f Z b‖ ^ 2) Y

theorem stepWeight_nonneg (b : Step F ρ ι) : 0 ≤ stepWeight m f Y b := const_le_T m (fun _ => sq_nonneg _) Y

theorem fourier_stepCorrelation (b : Step F ρ ι) : fourier (stepCorrelation m f Y) b = stepWeight m f Y b := by
  have one (Z : Matrix ρ ι F) := fourier_autocorrelation (fun z : Step F ρ ι => f (Z + rankOne z)) b
  unfold stepCorrelation stepWeight T
  rw [fourier_ex, ← Law.cex_ofReal]
  refine congrArg _ (funext fun D => ?_)
  rw [fourier_ex, ← Law.cex_ofReal]
  exact congrArg _ (funext fun B => one _)

theorem sum_stepWeight_le (bound : ∀ Y, |f Y| ≤ 1) : ∑ b, stepWeight m f Y b ≤ 1 := by
  simp only [stepWeight, T, ← Law.ex_sum]
  exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (sum_fourierWeight _).trans_le (ex_sq_le_one _ fun _ => bound _)

omit [DecidableEq ι] in
theorem stepCorrelation_unit_mul {S : Matrix ρ ρ F} (unit : IsUnit S) (x : Step F ρ ι) :
    stepCorrelation m f (S * Y) (S *ᵥ x.1, x.2) = stepCorrelation m (fun Z => f (S * Z)) Y x := by
  obtain ⟨U, undo⟩ := unit.exists_left_inv
  refine (T_unit_mul m _ Y unit).symm.trans (congrArg (T m · Y) (funext fun Z => ?_))
  refine (mean_of_leftInverse (fun z : Step F ρ ι => (S *ᵥ z.1, z.2)) (fun z => (U *ᵥ z.1, z.2))
    (fun z => by simp [undo]) _).symm.trans ?_
  simp only [rankOne, Prod.fst_add, Prod.snd_add, Matrix.mul_add, mul_vecMulVec, mulVec_add]

omit [DecidableEq ρ] in
theorem stepCorrelation_mul_unit {S : Matrix ι ι F} (unit : IsUnit S) (x : Step F ρ ι) :
    stepCorrelation m f (Y * S) (x.1, x.2 ᵥ* S) = stepCorrelation m (fun Z => f (Z * S)) Y x := by
  obtain ⟨U, undo⟩ := unit.exists_right_inv
  refine (T_mul_unit m _ Y unit).symm.trans (congrArg (T m · Y) (funext fun Z => ?_))
  refine (mean_of_leftInverse (fun z : Step F ρ ι => (z.1, z.2 ᵥ* S)) (fun z => (z.1, z.2 ᵥ* U))
    (fun z => by simp [undo]) _).symm.trans ?_
  simp only [rankOne, Prod.fst_add, Prod.snd_add, Matrix.add_mul, vecMulVec_mul, add_vecMul]

end

/-! ## A family -/

variable [Fintype J] [Nonempty J] (m : J → ℕ) (f : J → Matrix ρ ι F → ℝ)

/-- The mean of these autocorrelations over a family and over all monomial maps. The paper writes `Φ_Y(x)`. -/
def familyCorrelation (Y : Matrix ρ ι F) (x : Step F ρ ι) : ℝ :=
  𝔼 j, 𝔼 g : MonomialMap F ι, stepCorrelation (m j - 1) (fun Z => f j (Z * g.matrix)) Y x

theorem norm_fourier_familyCorrelation (Y : Matrix ρ ι F) (b : Step F ρ ι) : ‖fourier (familyCorrelation m f Y) b‖ =
    𝔼 j, 𝔼 g : MonomialMap F ι, stepWeight (m j - 1) (fun Z => f j (Z * g.matrix)) Y b := by
  unfold familyCorrelation
  simp only [fourier_ex, fourier_stepCorrelation, Law.cex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => stepWeight_nonneg ..)

variable {m f}

/-- A failure of uniformity anywhere in the class of `Y` shows in the variance of `Φ Y`. -/
theorem le_variance_familyCorrelation [Nonempty ι] {j : J} {B : Finset ι} (bound : ∀ Y, |f j Y| ≤ 1) (marked : Marked (f j) B)
    {θ : ℝ} {Y : Matrix ρ ι F} {g : MonomialMap F ι} (fails : ¬UniformAt θ (m j) (f j) (Y * g.matrix)) :
    (1 / card J * (θ ^ 4 / (card F * card ι : ℝ) ^ B.card)) ^ 2 ≤ Var (familyCorrelation m f Y) := by
  classical
  rw [UniformAt, ← localGowers_mul_unit _ _ _ g.isUnit_matrix] at fails
  obtain ⟨b, nonzero, heavy⟩ := exists_heavy_of_not_uniform (f := fun Z => f j (Z * g.matrix)) (fun _ => bound _) fails
  have coefficient : 1 / card J * (θ ^ 4 / (card F * card ι : ℝ) ^ B.card) ≤ ‖fourier (familyCorrelation m f Y) b‖ := by
    rw [norm_fourier_familyCorrelation, ← mass_unif j]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Law.mass_nonneg _ _))
      (Law.mass_mul_le_ex _ (fun _ => Law.ex_nonneg _ _ fun _ => stepWeight_nonneg ..) j)
    refine le_mean_of_guess B g (by positivity) (fun _ => stepWeight_nonneg ..) fun h fixes => ?_
    simpa only [stepWeight, ← MonomialMap.mul_matrix_mul, marked h fixes] using heavy
  grw [coefficient, variance_eq_sum_fourierWeight]
  exact Finset.single_le_sum (f := fourierWeight _) (fun _ _ => fourierWeight_nonneg _ _) (by simpa using nonzero)

variable [Bits F] {M : Machine F} {s : ℝ}

/-- What the rest of the proof uses about `Φ`. A circuit estimates it at any point, also after a shift by a combination of the
columns. It moves along with row operations and monomial maps. Its Fourier coefficients have total modulus at most 1, and each
one at a frequency `(0, w)` is negligible. -/
structure Machine.Correlogram (M : Machine F) (Φ : Matrix ρ ι F → Step F ρ ι → ℝ) (s : ℝ) : Prop where
  estimates : ∀ (x : Step F ρ ι) (c : ι → F), M.Estimates (fun Y => Φ Y (x + (Y *ᵥ c, 0))) s
  rows : ∀ (S : Matrix ρ ρ F) Y (x : Step F ρ ι), IsUnit S → Φ (S * Y) (S *ᵥ x.1, x.2) = Φ Y x
  columns : ∀ (g : MonomialMap F ι) Y (x : Step F ρ ι), Φ (Y * g.matrix) (x.1, x.2 ᵥ* g.matrix) = Φ Y x
  total : ∀ Y, ∑ b, ‖fourier (Φ Y) b‖ ≤ 1
  negligible : ∀ w ≠ 0, 𝔼 Y, ‖fourier (Φ Y) (0, w)‖ ≤ card F / (card F : ℝ) ^ card ρ

theorem correlogram_familyCorrelation [M.Fits ρ] [M.Fits ι] (m : J → ℕ) (estimates : ∀ j, M.Estimates (f j) s)
    (rows : ∀ j, RowInvariant (f j)) : M.Correlogram (familyCorrelation m f) (2 * s + 5) := by
  have rows' (j) (g : MonomialMap F ι) : RowInvariant fun Z => f j (Z * g.matrix) := fun S Z unit => by
    simp only [Matrix.mul_assoc, rows j S _ unit]
  refine ⟨fun x c => .ex _ fun j => .ex _ fun g => .ex _ fun D => .ex _ fun B => .ex _ fun z => ?_, fun S Y x unit => ?_,
    fun g Y x => Law.ex_congr _ fun j => ?_, fun Y => ?_, fun w nonzero => ?_⟩
  · have moved := (estimates j).mul_right g.matrix
    refine (((moved.translate (D * B + rankOne z)).mul (moved.comp
      (.affine (1 : Matrix ρ ρ F) (1 + vecMulVec c (z + x).2) (D * B + rankOne (z + x))))).mono (by linarith)).congr fun Y => ?_
    have shift : rankOne (z + (x + (Y *ᵥ c, 0))) = Y * vecMulVec c (z + x).2 + rankOne (z + x) := by
      ext r i
      simp only [mul_vecMulVec, rankOne_apply, Matrix.add_apply, vecMulVec_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.zero_apply]
      ring
    simp only [shift, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, add_assoc, add_left_comm (D * B)]
  · simp only [familyCorrelation, stepCorrelation_unit_mul _ _ Y unit, Matrix.mul_assoc, rows _ S _ unit]
  · simp only [stepCorrelation_mul_unit _ _ Y g.isUnit_matrix, MonomialMap.mul_matrix_mul]
    exact mean_mul_left g fun h => stepCorrelation (m j - 1) (fun Z => f j (Z * h.matrix)) Y x
  · simp only [norm_fourier_familyCorrelation, ← Law.ex_sum]
    exact Law.ex_le_const _ fun j => Law.ex_le_const _ fun _ => sum_stepWeight_le _ _ _ fun _ => (estimates j).abs_le _
  · simp only [norm_fourier_familyCorrelation]
    refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun j => (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun g => ?_))
    exact (mean_T _ _).trans_le ((rows' j g).mean_sq_derivative_le (fun _ => (estimates j).abs_le _) nonzero)

end SearchToDecision
