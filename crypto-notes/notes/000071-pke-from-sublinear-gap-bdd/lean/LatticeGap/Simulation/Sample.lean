import LatticeGap.Simulation.Spread
import LatticeGap.Simulation.Square
import LatticeGap.Simulation.Fourier
import LatticeGap.Gaussian.Floor
/-!
# A Gaussian sample is spread (Section 9.3)

Given its error, the vector of a sample is still a Gaussian, by completing the square, and so its Fourier coefficients
are still small, by Poisson summation.
-/
noncomputable section
namespace LatticeGap
open Matrix MeasureTheory ProbabilityTheory Real

section
variable {w : ℝ}

theorem realDensity_nonneg (w z : ℝ) : 0 ≤ realDensity w z := gaussianPDFReal_nonneg ..

theorem integral_realDensity_mul (hw : 0 < w) (m : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z, realDensity w (z - m) * g z = ∫ z, g (m + w / √(2 * π) * z) ∂stdNormal := by
  simp only [realDensity, gaussianPDFReal_sub, zero_add]
  refine (integral_gaussianReal_eq_integral_smul (f := g) (toNNReal_pos.2 (by positivity)).ne').symm.trans ?_
  rw [gaussianReal_toNNReal, integral_map (by fun_prop) hg.aestronglyMeasurable, sqrt_div (sq_nonneg w), sqrt_sq hw.le]

theorem integrable_realDensity_mul (w m : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (bounded : ∀ z, |g z| ≤ 1) :
    Integrable fun z => realDensity w (z - m) * g z :=
  ((integrable_gaussianPDFReal _ _).comp_sub_right m).mul_bounded hg bounded

end

variable {n q N : ℕ} [NeZero q] [NeZero N] {S : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {w : ℝ}

/-- The Fourier coefficients of the vector, on the event that the error is `r`. -/
theorem tsum_density_mul_mass_le (hS : S.PosDef) (hw : 0 < w) (short : quad S x ≤ w ^ 2) (c : Fin n → ℝ) (a : ℝ)
    (r : ZMod N) (y : Fin n → ZMod q) (φ : ℝ) :
    ∑' u, density S (ofInt u + c) * cosWave y φ u * (floorGaussian N (a + (ofInt u + c) ⬝ᵥ x) w).mass r ≤
      (floorGaussian N a √(w ^ 2 + quad S x)).mass r * classMass (((q : ℝ) ^ 2)⁻¹ • narrowed S x w) y := by
  have wide : 0 < √(w ^ 2 + quad S x) := sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hw 2) (quad_nonneg hS x))
  have narrow := posDef_narrowed hS hw short
  -- The event, as a function of the real error.
  obtain ⟨g, hg, nonneg, bounded, mass⟩ : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧ (∀ z, |g z| ≤ 1) ∧
      ∀ m w, 0 < w → (floorGaussian N (a + m) w).mass r = ∫ z, realDensity w (z - m) * g z := by
    have hg : Measurable fun z : ℝ => if ((⌊a + z⌋ : ℤ) : ZMod N) = r then (1 : ℝ) else 0 :=
      (Measurable.of_discrete (f := fun k : ℤ => if (k : ZMod N) = r then (1 : ℝ) else 0)).comp
        (show Measurable fun z : ℝ => ⌊a + z⌋ by fun_prop)
    refine ⟨_, hg, fun z => by split_ifs <;> simp, fun z => by split_ifs <;> simp, fun m w hw => ?_⟩
    rw [integral_realDensity_mul hw m hg, Law.mass, Law.pr_eq, ex_floorGaussian _ hw.le]
    simp only [add_assoc]
  let shift (z : ℝ) := c - (z / (w ^ 2 + quad S x)) • S *ᵥ x
  let F (u : Fin n → ℤ) (z : ℝ) :=
    density S (ofInt u + c) * cosWave y φ u * (realDensity w (z - (ofInt u + c) ⬝ᵥ x) * g z)
  have sum (z) : HasSum (F · z) (realDensity √(w ^ 2 + quad S x) (z - 0) * g z *
      ∑' u, density (narrowed S x w) (ofInt u + shift z) * cosWave y φ u) := by
    refine (((summable_density_shift narrow (shift z)).mul_of_abs_le (g := cosWave y φ)
      fun _ => abs_cos_le_one _).hasSum.mul_left _).congr_fun fun u => ?_
    simp only [F, shift, sub_zero, ← add_sub_assoc]
    rw [mul_mul_mul_comm, complete_square hS hw short]
    ring
  have total : Summable fun u => ∫ z, |F u z| := by
    have eq (u) : ∫ z, |F u z| =
        |density S (ofInt u + c) * cosWave y φ u| * (floorGaussian N (a + (ofInt u + c) ⬝ᵥ x) w).mass r := by
      rw [mass _ w hw, ← integral_const_mul]
      exact integral_congr fun z => (abs_mul _ _).trans
        (congrArg _ (abs_of_nonneg (mul_nonneg (realDensity_nonneg w _) (nonneg z))))
    rw [funext eq]
    exact ((summable_density_shift hS c).mul_of_abs_le (g := cosWave y φ) fun _ => abs_cos_le_one _).abs.mul_of_abs_le
      fun _ => (abs_of_nonneg (Law.mass_nonneg _ _)).trans_le (Law.mass_le_one _ _)
  have swap := hasSum_integral_of_summable_integral_norm (F := F)
    (fun u => (integrable_realDensity_mul w ((ofInt u + c) ⬝ᵥ x) hg bounded).const_mul _) total
  rw [integral_congr fun z => (sum z).tsum_eq] at swap
  simp only [F, integral_const_mul, ← mass _ w hw] at swap
  have centred := mass 0 _ wide
  rw [add_zero] at centred
  rw [swap.tsum_eq, centred, ← integral_mul_const]
  refine (le_abs_self _).trans
    (abs_integral_le_of_abs_le ((integrable_realDensity_mul _ 0 hg bounded).mul_const _) fun z => ?_)
  have factor := mul_nonneg (realDensity_nonneg √(w ^ 2 + quad S x) (z - 0)) (nonneg z)
  rw [abs_mul, abs_of_nonneg factor]
  exact mul_le_mul_of_nonneg_left (abs_tsum_density_mul_cosWave_le narrow _ y φ) factor

/-- A sample (Definition 9.5) as the analysis sees it: the vector `v = u + c`, where `u` is drawn from `μ` and recorded
modulo `q`, and the error `⟨v, x⟩ + e`, which is shifted by `a`, rounded down and recorded modulo `N`. -/
def noisySample (q N : ℕ) (μ : Law (Fin n → ℤ)) (c x : Fin n → ℝ) (a w : ℝ) : Law ((Fin n → ZMod q) × ZMod N) :=
  μ.bind fun u => (floorGaussian N (a + (ofInt u + c) ⬝ᵥ x) w).map fun r => (ofInt u, r)

/-- If no vector is more than `κ` times as likely as under the Gaussian, then the sample is spread, and its error is a
rounded Gaussian. -/
theorem isSpread_noisySample (hS : S.PosDef) (hw : 0 < w) (short : quad S x ≤ w ^ 2) {μ : Law (Fin n → ℤ)}
    {c : Fin n → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (below : ∀ u, μ.mass u ≤ κ * density S (ofInt u + c)) (a : ℝ) :
    IsSpread (noisySample q N μ c x a w) (fun y => κ * classMass ((2 * (q : ℝ) ^ 2)⁻¹ • S) y)
      (floorGaussian N a √(w ^ 2 + quad S x)) := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  let error (u : Fin n → ℤ) := floorGaussian N (a + (ofInt u + c) ⬝ᵥ x) w
  have summable (r) : Summable fun u => κ * density S (ofInt u + c) * (error u).mass r :=
    ((summable_density_shift hS c).mul_left κ).mul_of_abs_le fun _ =>
      (abs_of_nonneg (Law.mass_nonneg _ _)).trans_le (Law.mass_le_one _ _)
  refine ⟨fun v r => fold (fun u => κ * density S (ofInt u + c) * (error u).mass r) v, fun v r => ?_,
    fun y r => norm_sum_fold_le (summable r) fun φ => ?_⟩
  · have term (u) : μ.mass u * ((error u).map fun r => (ofInt u, r)).mass (v, r) ≤
        if ofInt u = v then κ * density S (ofInt u + c) * (error u).mass r else 0 := by
      split_ifs with h
      · rw [h, Law.mass_map_of_injective (f := fun r => (v, r)) _ fun _ _ h => congrArg Prod.snd h]
        exact mul_le_mul_of_nonneg_right (below u) (Law.mass_nonneg _ _)
      · simp [Law.mass_map, h]
    rw [noisySample, Law.mass_bind, Law.ex_eq_sum_support]
    exact (Finset.sum_le_sum fun u _ => term u).trans (((summable r).ite (ofInt · = v)).sum_le_tsum _ fun u _ =>
      (mul_nonneg (Law.mass_nonneg _ _) (Law.mass_nonneg _ _)).trans (term u))
  · have halved : classMass (((q : ℝ) ^ 2)⁻¹ • narrowed S x w) y ≤ classMass ((2 * (q : ℝ) ^ 2)⁻¹ • S) y := by
      refine classMass_le_classMass ((posDef_narrowed hS hw short).smul (by positivity)) (hS.smul (by positivity))
        (fun v => ?_) y
      rw [quad_smul_left, quad_smul_left]
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (le_quad_narrowed hS hw short v) (by positivity))
    rw [mul_left_comm]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((tsum_density_mul_mass_le hS hw short c a r y φ).trans
      (mul_le_mul_of_nonneg_left halved (Law.mass_nonneg _ _))) hκ)
    rw [← tsum_mul_left]
    exact tsum_congr fun u => by simp only [error]; ring

end LatticeGap
