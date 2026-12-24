import PolynomialFactoring.Zeta.Poisson

/-!
# The theta series of a lattice

For a lattice with no short vectors, the sum of a Gaussian is close to the density of the lattice. By Poisson summation
the error is a sum over the dual lattice. The dual has no short vectors either, and a packing of balls bounds the sum.
All constants are crude.
-/

noncomputable section

namespace PolynomialFactoring

open Module MeasureTheory Metric Real ZLattice
open scoped FourierTransform

variable {E : Type} [NormedAddCommGroup E] {t δ : ℝ}

/-- The Gaussian of width `1 / t`. -/
def bell (t : ℝ) (x : E) : ℝ := exp (-(π * t ^ 2) * ‖x‖ ^ 2)

theorem bell_pos (t : ℝ) (x : E) : 0 < bell t x := exp_pos _

@[fun_prop] theorem continuous_bell : Continuous (bell (E := E) t) := by
  unfold bell
  fun_prop

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}

local notation "n" => finrank ℝ E

theorem integral_bell (ht : 0 < t) : ∫ x : E, bell t x = t⁻¹ ^ n := by
  refine (GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)).trans ?_
  rw [div_mul_cancel_left₀ pi_ne_zero, ← inv_pow, rpow_div_two_eq_sqrt _ (sq_nonneg _), sqrt_sq (by positivity),
    rpow_natCast]

theorem integrable_bell (ht : 0 < t) : Integrable (bell (E := E) t) :=
  .of_integral_ne_zero ((integral_bell ht).trans_ne (by positivity))

theorem fourier_bell (ht : 0 < t) (w : E) : 𝓕 (fun x : E => (bell t x : ℂ)) w = (t⁻¹ ^ n * bell t⁻¹ w : ℝ) := by
  have pos : 0 < ((π * t ^ 2 : ℝ) : ℂ).re := show 0 < π * t ^ 2 by positivity
  have := fourier_gaussian_innerProductSpace pos w
  rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm pos] at this
  rw [← integral_bell ht, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast [bell] at this ⊢
  rw [this]
  congr 2
  field_simp

/-! ## Packing -/

/-- A ball of radius `n` contains a unit cube. -/
theorem one_le_volume_ball : 1 ≤ (n : ℝ) ^ n * volume.real (ball (0 : E) 1) := by
  let b := stdOrthonormalBasis ℝ E
  rw [← Measure.addHaar_real_closedBall volume 0 (Nat.cast_nonneg _), ← ENNReal.toReal_one, ← b.volume_parallelepiped]
  refine measureReal_mono ?_ measure_closedBall_lt_top.ne
  rintro _ ⟨c, ⟨low, high⟩, rfl⟩
  refine mem_closedBall_zero_iff.2 ((norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans
    (by simp)))
  rw [norm_smul, b.norm_eq_one, mul_one, norm_of_nonneg (low i)]
  exact high i

variable [Nontrivial E]

/-- The balls of radius `δ / 2` about the vectors are disjoint, and on each the Gaussian of twice the width is larger
than the term of the sum. -/
theorem sum_bell_le (hδ : 0 < δ) (apart : ∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖) (ht : 0 < t) (s : Finset L) :
    ∑ v ∈ s, bell t (v : E) ≤ 1 + (4 * n / (t * δ)) ^ n := by
  classical
  have wide := integrable_bell (E := E) (half_pos ht)
  have term (v : L) (hv : v ≠ 0) :
      bell t (v : E) * ((δ / 2) ^ n * volume.real (ball (0 : E) 1)) ≤ ∫ x in ball (v : E) (δ / 2), bell (t / 2) x := by
    rw [← Measure.addHaar_real_closedBall volume (v : E) (half_pos hδ).le,
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne (fun x hx => ?_) wide.integrableOn
    have : ‖x‖ ≤ 2 * ‖(v : E)‖ := by linarith [norm_lt_of_mem_ball hx, apart v v.2 (by simpa)]
    have : π * t ^ 2 * ‖x‖ ^ 2 ≤ π * t ^ 2 * (2 * ‖(v : E)‖) ^ 2 := by gcongr
    exact exp_le_exp.2 (by linarith)
  have total := Finset.sum_le_sum fun v (hv : v ∈ s.erase 0) => term v (Finset.ne_of_mem_erase hv)
  rw [← Finset.sum_mul, ← integral_biUnion_finset _ (fun _ _ => measurableSet_ball)
    (fun (u : L) _ v _ ne => ball_disjoint_ball (by
      rw [add_halves, dist_eq_norm]
      exact apart _ (u - v).2 (sub_ne_zero.2 (Subtype.coe_injective.ne ne)))) fun _ _ => wide.integrableOn] at total
  replace total := (total.trans (setIntegral_le_integral wide (.of_forall fun _ => (bell_pos ..).le))).trans_eq
    (integral_bell (half_pos ht))
  set S := ∑ v ∈ s.erase 0, bell t (v : E)
  have nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => (bell_pos ..).le
  calc ∑ v ∈ s, bell t (v : E) ≤ ∑ v ∈ insert 0 (s.erase 0), bell t (v : E) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset ..) fun _ _ _ => (bell_pos ..).le
    _ = 1 + S * 1 := by rw [Finset.sum_insert (s.notMem_erase 0)]; simp [bell, S]
    _ ≤ 1 + S * ((n : ℝ) ^ n * volume.real (ball (0 : E) 1)) := by gcongr; exact one_le_volume_ball
    _ = 1 + (n / (δ / 2)) ^ n * (S * ((δ / 2) ^ n * volume.real (ball (0 : E) 1))) := by
        rw [div_pow _ (δ / 2)]
        field_simp
    _ ≤ 1 + (n / (δ / 2)) ^ n * (t / 2)⁻¹ ^ n := by gcongr
    _ = 1 + (4 * n / (t * δ)) ^ n := by rw [← mul_pow]; congr 2; field

variable [DiscreteTopology L]

variable (L) in
theorem summable_bell (ht : 0 < t) : Summable fun v : L => bell t (v : E) := by
  obtain ⟨δ, hδ, alone⟩ := Metric.isOpen_singleton_iff.1 (isOpen_discrete {(0 : L)})
  refine summable_of_sum_le (fun _ => (bell_pos ..).le) (sum_bell_le hδ (fun v hv ne => ?_) ht)
  exact not_lt.1 fun lt => ne (congrArg Subtype.val (alone ⟨v, hv⟩ (by simpa using lt)))

/-- The multiples of one vector already contribute the inverse of its length. -/
theorem inv_le_tsum_bell (ht : 0 < t) {u : L} (hu : u ≠ 0) : (t * ‖(u : E)‖)⁻¹ ≤ ∑' v : L, bell t (v : E) := by
  have pos : 0 < t * ‖(u : E)‖ := mul_pos ht (by simpa)
  have line := tsum_comp_le_tsum_of_inj (summable_bell L ht) (fun _ => (bell_pos ..).le) (i := fun k : ℤ => k • u)
    fun k l eq => Int.cast_injective (α := ℝ) <| smul_left_injective ℝ (m := (u : E)) (by simpa) <| by
      simpa [Int.cast_smul_eq_zsmul] using congrArg Subtype.val eq
  have term (k : ℤ) : bell t ((k • u : L) : E) = exp (-π * (t * ‖(u : E)‖) ^ 2 * k ^ 2) := by
    rw [bell, Submodule.coe_smul, norm_zsmul ℝ, norm_eq_abs, mul_pow, sq_abs]
    ring_nf
  generalize t * ‖(u : E)‖ = a at *
  simp only [Function.comp_def, term] at line
  rw [Real.tsum_exp_neg_mul_int_sq (by positivity), ← sqrt_eq_rpow, sqrt_sq pos.le, one_div] at line
  have summable : Summable fun k : ℤ => exp (-π / a ^ 2 * k ^ 2) :=
    (HurwitzZeta.hasSum_int_evenKernel 0 (t := (a ^ 2)⁻¹) (by positivity)).summable.congr fun k => by ring_nf
  refine (le_mul_of_one_le_right (by positivity) ?_).trans line
  simpa using summable.le_tsum 0 fun _ _ => (exp_pos _).le

/-! ## Duality -/

variable [IsZLattice ℝ L]

variable (L) in
/-- The functional equation of the theta series. -/
theorem tsum_bell_dualLattice (ht : 0 < t) :
    ∑' w : dualLattice L, bell t⁻¹ (w : E) = t ^ n * covolume L * ∑' v : L, bell t (v : E) := by
  have translates : Continuous fun x => ∑' v : L, bell t ((v : E) + x) := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨R, hR⟩ := exists_gt ‖y‖
    refine (continuousOn_tsum (fun _ => by fun_prop)
      ((summable_bell L (half_pos ht)).mul_left (exp (π * t ^ 2 * R ^ 2)))
      fun v x hx => ?_).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR))
    have : ‖(v : E)‖ ≤ ‖v + x‖ + R := by linarith [norm_le_add_norm_add (v : E) x, mem_ball_zero_iff.1 hx]
    have : ‖(v : E)‖ ^ 2 ≤ 4 * (‖v + x‖ ^ 2 + R ^ 2) := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) this 2, sq_nonneg (‖v + x‖ - R), sq_nonneg ‖(v : E)‖]
    rw [norm_of_nonneg (bell_pos ..).le, bell, bell, ← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ π * t ^ 2 by positivity)]
  have poisson := tsum_fourier_dualLattice L (f := fun x => (bell t x : ℂ)) (by fun_prop) (integrable_bell ht).ofReal
    ((Complex.continuous_ofReal.comp translates).congr fun _ => Complex.ofReal_tsum _)
    ((Complex.summable_ofReal.2 ((summable_bell (dualLattice L) (inv_pos.2 ht)).mul_left _)).congr
      fun _ => (fourier_bell ht _).symm)
  simp only [fourier_bell ht, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_inj, tsum_mul_left] at poisson
  rw [mul_assoc, ← poisson, inv_pow, mul_inv_cancel_left₀ (by positivity)]

/-- **The theta series is close to the density,** if the shortest vector is not much shorter than the covolume
allows. -/
theorem tsum_bell_sub_inv_covolume (hδ : 0 < δ) (apart : ∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖) {ρ : ℝ}
    (hρ : covolume L = ρ * δ ^ n) :
    ∑' v : L, bell 1 (v : E) - (covolume L)⁻¹ ∈ Set.Icc 0 (ρ⁻¹ * (2 * (4 * n) ^ n * ρ) ^ n) := by
  have dimension : 0 < n := finrank_pos
  have pos := covolume_pos L volume
  have : 0 < ρ := pos_of_mul_pos_left (hρ ▸ pos) (by positivity)
  set A : ℝ := 2 * (4 * n) ^ n * ρ with hA
  set t : ℝ := 4 * n / δ with ht
  have tpos : 0 < t := by positivity
  have Apos : 0 < A := by positivity
  -- At width `1 / t` the sum over the lattice is at most `2`, so at width `t` the sum over the dual is at most `A`.
  have narrow := (summable_bell L tpos).tsum_le_of_sum_le (sum_bell_le hδ apart tpos)
  rw [show 4 * n / (t * δ) = 1 by rw [ht]; field_simp, one_pow] at narrow
  have wide : ∑' w : dualLattice L, bell t⁻¹ (w : E) ≤ A := by
    grw [tsum_bell_dualLattice L tpos, narrow]
    exact le_of_eq (by rw [hA, ht, hρ, div_pow]; field)
  -- So the dual has no short vector,
  have long (w : E) (hw : w ∈ dualLattice L) (ne : w ≠ 0) : t / A ≤ ‖w‖ := by
    have := (inv_le_tsum_bell (inv_pos.2 tpos) (u := ⟨w, hw⟩) (by simpa)).trans wide
    rwa [mul_inv, inv_inv, ← div_eq_mul_inv, div_le_comm₀ (norm_pos_iff.2 ne) Apos] at this
  -- and its sum at width one is not much more than the term of the origin.
  have summable := summable_bell (dualLattice L) one_pos
  have upper := summable.tsum_le_of_sum_le (sum_bell_le (div_pos tpos Apos) long one_pos)
  have lower : 1 ≤ ∑' w : dualLattice L, bell 1 (w : E) :=
    le_trans (by simp [bell]) (summable.le_tsum 0 fun _ _ => (bell_pos ..).le)
  have dual := tsum_bell_dualLattice L one_pos
  rw [inv_one, one_pow, one_mul, ← inv_mul_eq_iff_eq_mul₀ pos.ne'] at dual
  rw [show 4 * n / (1 * (t / A)) = A * δ by rw [ht]; field_simp] at upper
  rw [← dual, ← mul_sub_one]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.2 lower), ?_⟩
  grw [upper]
  exact le_of_eq (by rw [hρ, mul_pow]; field)

end PolynomialFactoring
