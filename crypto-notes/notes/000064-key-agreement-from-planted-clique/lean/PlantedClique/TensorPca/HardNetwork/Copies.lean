import PlantedClique.Signs.LikelihoodRatio
import PlantedClique.TensorPca.HardNetwork.AffineSigns
import PlantedClique.TensorPca.HardNetwork.Secrets
import PlantedClique.TensorPca.LowDegrees.Tossing
import Shared.Probability.Gaussian.CentralLimit

/-!
# Splitting an instance into independent copies

With some fresh noise, one instance of tensor PCA becomes `k` instances that have the same secret, independent noise,
and a ratio that is smaller by `√k`. The paper does this at the start of Step 2. We go on to keep only the signs of
their entries. These have means that are proportional to the spike, up to a cubic error that cannot be detected.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Filter Finset Matrix MeasureTheory

variable {I κ Y : Type} [Fintype I] [Fintype κ] {m : ℕ}

/-! ## The sign of a shifted Gaussian -/

/-- The mean of the sign of `a` plus a standard Gaussian. -/
def signMean (a : ℝ) : ℝ := 2 * normalCDF a - 1

/-- The slope of `signMean` at zero, which is `√(2 / π)`. -/
def signSlope : ℝ := 2 * normalPDF 0

theorem signSlope_pos : 0 < signSlope := mul_pos two_pos (normalPDF_pos 0)

theorem signSlope_le_one : signSlope ≤ 1 := by unfold signSlope; linarith [normalPDF_le_half 0]

/-- The mean is linear in the shift, up to a cubic error. -/
theorem abs_signMean_sub_le (a : ℝ) : |signMean a - signSlope * a| ≤ 2 * |a| ^ 3 := by
  have taylor := abs_normalCDF_sub_taylor_le 0 a
  rw [zero_add, normalCDF_zero, abs_le] at taylor
  rw [signMean, signSlope, abs_le]
  constructor <;> linarith

theorem integral_sgn_eq_signMean (a : ℝ) : ∫ z, sgn (0 ≤ a + z) ∂stdNormal = signMean a := by
  have pieces (z : ℝ) : sgn (0 ≤ a + z) = (Set.Ici (-a)).piecewise (fun _ => (1 : ℝ)) (fun _ => -1) z := by
    simp [sgn, Set.piecewise, neg_le_iff_add_nonneg']
  rw [integral_congr pieces, integral_piecewise measurableSet_Ici (by simp) (by simp)]
  simp only [setIntegral_const, Set.compl_Ici, stdNormal_real_Ici, stdNormal_real_Iio, normalCDF_neg, signMean]
  ring

/-- The signs of `a` plus Gaussian noise are independent, with the means `signMean (a i)`. -/
theorem ex_signs_of_gaussian (a : I → ℝ) (φ : (I → Bool) → ℝ) :
    ((gaussian I).ex fun G => φ fun i => 0 ≤ a i + G i) = (signs fun i => signMean (a i)).ex φ := by
  simpa only [signs_sgn, Law.ex_pure, clip_of_abs_le (abs_sgn _).le, integral_sgn_eq_signMean] using
    ex_gaussian_signs (fun i z => sgn (0 ≤ a i + z)) (fun _ => .fun_comp .of_discrete (by fun_prop)) φ

/-- By Lemma 13.1(b), the cubic error is invisible when the shifts are small. -/
theorem close_signMean {a : I → ℝ} {δ : ℝ} (nonneg : 0 ≤ δ) (half : δ ≤ 1 / 2) (small : ∀ i, |a i| ≤ δ) :
    Close (√(Fintype.card I) * (2 * δ ^ 3)) (signs fun i => signMean (a i)) (signs fun i => signSlope * a i) := by
  refine (close_signs_l2Norm (fun i => ?_) _).mono
    (l2Norm_le_sqrt_card_mul (by positivity) fun i => (abs_signMean_sub_le (a i)).trans (by grw [small]))
  grw [abs_mul, abs_of_pos signSlope_pos, signSlope_le_one, small, half, one_mul]

/-! ## The copies -/

/-- The isometry that writes down its input, divided by `√k`, once for each of the `k` elements of `κ`. -/
def copying (κ I : Type) [Fintype κ] [DecidableEq I] : Matrix (κ × I) I ℝ :=
  .of fun q => Pi.single q.2 (1 / √(Fintype.card κ))

theorem copying_mulVec [DecidableEq I] (T : I → ℝ) (q : κ × I) : (copying κ I *ᵥ T) q = T q.2 / √(Fintype.card κ) :=
  (single_dotProduct T _ q.2).trans (one_div_mul_eq_div _ _)

theorem opNorm_copying_le [DecidableEq I] [Nonempty κ] : (copying κ I).opNorm ≤ 1 := by
  refine opNorm_le_one_iff.2 fun T => le_of_sq_le_sq (le_of_eq ?_) (l2Norm_nonneg T)
  simp [l2Norm_sq_real, copying_mulVec, div_pow, Fintype.sum_prod_type, ← sum_div, field]

/-- Copy `w` plus noise, add the fresh noise that makes the noise standard again, and keep the signs. They are all
independent. -/
theorem ex_signs_of_copies [DecidableEq I] [DecidableEq κ] [Nonempty κ] (w : I → ℝ) (φ : (κ × I → Bool) → ℝ)
    (bounded : ∀ z, |φ z| ≤ 1) :
    ((gaussian I).ex fun G => (gaussian (κ × I)).ex fun g =>
      φ (affineSigns (copying κ I) (complement (copying κ I) *ᵥ g) (w + G)))
      = (signs fun q : κ × I => signMean (w q.2 / √(Fintype.card κ))).ex φ :=
  calc _ = (gaussian (κ × I)).ex fun G => φ fun q => 0 ≤ (copying κ I *ᵥ w) q + G q :=
        ex_completion opNorm_copying_le (fun y => φ fun q => 0 ≤ y q) (.fun_comp .of_discrete (by fun_prop))
          (fun _ => bounded _) w
    _ = _ := by simp only [ex_signs_of_gaussian, copying_mulVec]

/-! ## Solvers that read the copies -/

/-- The probability that the answer to signs with the means `μ` is not well aligned with `v`. -/
def missChance (Z : ℕ) (guess : (I → Bool) → Law Y) (out : Y → Fin m → ℝ) (v : Fin m → ℝ) (μ : I → ℝ) : ℝ :=
  ((signs μ).bind guess).pr fun y => ¬WellAligned Z v (out y)

theorem abs_missChance_le (Z : ℕ) (guess : (I → Bool) → Law Y) (out : Y → Fin m → ℝ) (v : Fin m → ℝ) (μ : I → ℝ) :
    |missChance Z guess out v μ| ≤ 1 :=
  (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _)

theorem measurable_missChance (Z : ℕ) (guess : (I → Bool) → Law Y) (out : Y → Fin m → ℝ) {μ : (Fin m → ℝ) → I → ℝ}
    (measurable : Measurable μ) : Measurable fun v => missChance Z guess out v (μ v) := by
  classical
  simp only [missChance, Law.pr_bind, Law.ex_eq_sum_mass]
  exact Finset.measurable_fun_sum _ fun z _ => (measurable_ex_signs measurable _).mul
    (Random.measurable_law_ex _ fun y => by fun_prop)

/-- For a flat secret the cubic error is invisible, so it hardly changes a solver's chance. -/
theorem le_ex_one_sub_missChance (κ : Type) [Fintype κ] : ∀ᶠ m : ℕ in atTop, ∀ (Z : ℕ) (τ : ℝ) (Y : Type)
    (guess : (κ × Triple m → Bool) → Law Y) (out : Y → Fin m → ℝ), |τ| ≤ threshold m →
    (FlatMeanLE 0.03 fun v => missChance Z guess out v fun q => spike (signSlope * τ) v q.2) →
      0.96 ≤ (sphere (Fin m)).ex fun v => 1 - missChance Z guess out v fun q => signMean (spike τ v q.2) := by
  have small (k : ℕ) : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (m : ℝ) ^ (-0.6 : ℝ) ≤ 1 / 2 ∧
      √(k * (m : ℝ) ^ 3) * (2 * ((m : ℝ) ^ (-0.6 : ℝ)) ^ 3) ≤ 1 / 1000 ∧ 1 / (m : ℝ) ^ 1 ≤ 1 / 1000 := by growth
  filter_upwards [small (Fintype.card κ), pr_not_flat_le 1]
    with m ⟨pos, half, few, tiny⟩ flat Z τ Y guess out weak rarely
  have : NeZero m := ⟨pos.ne'⟩
  -- The cubic error costs 0.001, and the secrets that are not flat cost another 0.001.
  have still : FlatMeanLE 0.031 fun v => missChance Z guess out v fun q => signMean (spike τ v q.2) := by
    refine (rarely.add_const (b := 0.001) (by norm_num)).mono (fun v flat => ?_) (by norm_num)
    have close := (close_signMean (by positivity) half fun q : κ × Triple m => flat.abs_spike_le weak q.2).mono
      (show _ ≤ 0.001 from le_of_eq_of_le (by simp) (few.trans (by norm_num)))
    simpa only [missChance, spike, mul_assoc] using (close.bind_left guess).pr_le fun y => ¬WellAligned Z v (out y)
  have measurable :=
    measurable_missChance Z guess out (μ := fun v q => signMean (spike τ v q.2)) (by unfold signMean; fun_prop)
  rw [Random.ex, integral_sub (integrable_const 1) (.of_bounded measurable fun _ => abs_missChance_le ..),
    integral_const, probReal_univ, one_smul, ← Random.ex]
  linarith [still.ex_le measurable fun _ => abs_missChance_le ..]

/-- **A solver may read independent tensors of signs,** one for each of the `k` elements of `κ`, in place of its
instance. Their means are the spike, times `√(2 / π) / √k`. -/
theorem pcaSolvable_of_copies : ∃ K : ℕ, ∀ (κ : Type) [Fintype κ] [Nonempty κ], ∀ᶠ m : ℕ in atTop,
    ∀ (Z : ℕ) (σ : ℝ) (Y : Type) [Bits Y] (guess : (κ × Triple m → Bool) → Law Y) (out : Y → Fin m → ℝ),
    m ^ 4 ≤ Z → |σ| ≤ threshold m → RandomCirc Z guess → (∀ i, EasyReal Z (out · i)) →
    (FlatMeanLE 0.03 fun v => missChance Z guess out v fun q => spike (signSlope * (σ / √(Fintype.card κ))) v q.2) →
    PcaSolvable 3 m σ (Z ^ K) := by
  obtain ⟨K, solvable⟩ := pcaSolvable_of_affineSigns
  refine ⟨K, fun κ _ _ => ?_⟩
  have sizes (k : ℕ) : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ m ≤ m ^ 4 ∧ m ^ 3 ≤ m ^ 4 ∧ k * m ^ 3 ≤ m ^ 4 := by growth
  filter_upwards [sizes (Fintype.card κ), le_ex_one_sub_missChance κ]
    with m ⟨two, side, entries, inputs⟩ cubic Z σ Y _ guess out size weak random easy rarely
  have : NeZero m := ⟨Nat.ne_zero_of_lt two⟩
  have weaker : |σ / √(Fintype.card κ)| ≤ threshold m := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos))).trans weak
  -- The entries of the copies are affine forms in the instance, and the fresh noise is the solver's coins.
  classical
  refine solvable 3 m Z σ (κ × Triple m) Y _ (gaussian _) (copying κ (Triple m))
    (complement (copying κ (Triple m)) *ᵥ ·) guess out (by omega) (by omega) (by omega)
    (by simpa using inputs.trans size) (by grw [weak, threshold_le, side, size]) (by fun_prop) random easy ?_
  -- Their signs have the means that we want, up to the cubic error.
  refine (cubic Z _ Y guess out weaker rarely).trans_eq (Random.ex_congr _ fun v => ?_)
  refine Eq.trans ?_ (ex_signs_of_copies (spike σ v) (fun z => (guess z).pr fun y => WellAligned Z v (out y))
    fun _ => (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _)).symm
  rw [missChance, Law.pr_not, sub_sub_cancel, Law.pr_bind]
  simp only [spike, div_mul_eq_mul_div]

end PlantedClique.Pca.HardNetwork
