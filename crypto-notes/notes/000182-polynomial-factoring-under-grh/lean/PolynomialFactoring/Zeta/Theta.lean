import PolynomialFactoring.Zeta.Size
import PolynomialFactoring.Zeta.Lattices

/-!
# The theta series of an ideal

An ideal `I`, multiplied by a point `x` of Minkowski space, is a lattice. Its nonzero vectors have norm at least
`N(I) N(x)`, so they are not short, and its covolume is at most `√|d|` times as much. So its theta series is close to
its density, with an error that depends on neither `I` nor `x`.
-/

noncomputable section

namespace PolynomialFactoring

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Real
open euclidean (toMixed)

variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} {x : mixedSpace K}

/-- The Gaussian on Minkowski space. -/
def gaussian (x : mixedSpace K) : ℝ := exp (-π * ∑ w, normAtPlace w x ^ 2)

/-- The sum of the Gaussian over the lattice `I · x`. -/
def theta (I : Ideal (𝓞 K)) (x : mixedSpace K) : ℝ := ∑' a : I, gaussian (mixedEmbedding K (a : 𝓞 K) * x)

open scoped Classical

/-- Multiplication by a point scales volumes by its norm. -/
theorem abs_det_mulRight (x : mixedSpace K) : |LinearMap.det (LinearMap.mulRight ℝ x)| = mixedEmbedding.norm x := by
  have : LinearMap.mulRight ℝ x = .prodMap (.pi fun w => Algebra.lmul ℝ ℝ (x.1 w) ∘ₗ .proj w)
      (.pi fun w => Algebra.lmul ℝ ℂ (x.2 w) ∘ₗ .proj w) := LinearMap.ext fun y => mul_comm y x
  rw [this, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod,
    abs_mul, Finset.abs_prod, Finset.abs_prod]
  simp only [← Algebra.norm_apply]
  refine congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)
  · simp [normAtPlace_apply_of_isReal w.2]
  · simp [normAtPlace_apply_of_isComplex w.2, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

theorem sum_normAtPlace_sq (v : euclidean.mixedSpace K) : ∑ w, normAtPlace w (toMixed K v) ^ 2 = ‖v‖ ^ 2 := by
  rw [sum_eq_sum_add_sum, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact congrArg₂ _ (Finset.sum_congr rfl fun w _ => congrArg (· ^ 2) (normAtPlace_apply_of_isReal w.2 _))
    (Finset.sum_congr rfl fun w _ => congrArg (· ^ 2) (normAtPlace_apply_of_isComplex w.2 _))

theorem gaussian_toMixed (v : euclidean.mixedSpace K) : gaussian (toMixed K v) = bell 1 v := by
  rw [gaussian, sum_normAtPlace_sq, bell, one_pow, mul_one]

/-- A short vector has a small norm. -/
theorem norm_toMixed_le (v : euclidean.mixedSpace K) : mixedEmbedding.norm (toMixed K v) ≤ ‖v‖ ^ finrank ℚ K := by
  rw [mixedEmbedding.norm_apply, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg ..) _) fun w hw =>
    pow_le_pow_left₀ (normAtPlace_nonneg ..) (le_of_sq_le_sq ?_ (norm_nonneg v)) _
  rw [← sum_normAtPlace_sq]
  exact Finset.single_le_sum (f := fun w => normAtPlace w (toMixed K v) ^ 2) (fun _ _ => sq_nonneg _) hw

theorem absNorm_le_norm {a : 𝓞 K} (mem : a ∈ I) (ne : a ≠ 0) :
    I.absNorm ≤ mixedEmbedding.norm (mixedEmbedding K a) := by
  rw [norm_eq_norm, ← Algebra.coe_norm_int]
  exact_mod_cast Int.le_abs_of_dvd (Algebra.norm_ne_zero_iff.2 ne) (Ideal.absNorm_dvd_norm_of_mem mem)

/-- The products `a x`, for `a` in the ideal, form a lattice in Euclidean space. -/
theorem exists_lattice (hI : I ≠ ⊥) (hx : mixedEmbedding.norm x ≠ 0) :
    ∃ (L : Submodule ℤ (euclidean.mixedSpace K)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (e : I ≃ L),
      (∀ a : I, mixedEmbedding K (a : 𝓞 K) * x = toMixed K (e a)) ∧
        ZLattice.covolume L = √|(discr K : ℝ)| / 2 ^ nrComplexPlaces K * (I.absNorm * mixedEmbedding.norm x) := by
  let J := FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let b := fractionalIdealLatticeBasis K J
  let scale := (LinearMap.mulRight ℝ x).equivOfDetNeZero (abs_ne_zero.1 ((abs_det_mulRight x).trans_ne hx))
  let T := scale.trans (toMixed K).symm.toLinearEquiv
  let point (a : I) := T (mixedEmbedding K (a : 𝓞 K))
  have injective : point.Injective := T.injective.comp <|
    (mixedEmbedding_injective K).comp (RingOfIntegers.coe_injective.comp Subtype.val_injective)
  have range : Set.range point = Submodule.span ℤ (Set.range (b.map T)) := by
    rw [← ZSpan.map, span_idealLatticeBasis]
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a => ⟨_, ⟨⟨_, a, a.2, rfl⟩, rfl⟩, rfl⟩) ?_
    rintro _ ⟨_, ⟨⟨_, a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  refine ⟨.span ℤ (Set.range (b.map T)), inferInstance, inferInstance,
    (Equiv.ofInjective point injective).trans (Set.equivOfEq range), fun _ => rfl, ?_⟩
  have ideal := covolume_idealLattice K J
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J)] at ideal
  have image (s : Set (mixedSpace K)) : T '' s = toMixed K ⁻¹' (LinearMap.mulRight ℝ x '' s) := by
    rw [← (toMixed K).image_symm_eq_preimage, Set.image_image]
    rfl
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ _),
    ← ZSpan.map_fundamentalDomain, image, measureReal_def,
    (euclidean.volumePreserving_toMixed K).measure_preimage_emb (toMixed K).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap, ENNReal.toReal_ofReal_mul _ _ (abs_nonneg _), abs_det_mulRight, ← measureReal_def,
    ideal, inv_pow]
  push_cast
  ring

theorem hasSum_theta (hI : I ≠ ⊥) (hx : mixedEmbedding.norm x ≠ 0) :
    HasSum (fun a : I => gaussian (mixedEmbedding K (a : 𝓞 K) * x)) (theta I x) := by
  obtain ⟨L, _, _, e, he, -⟩ := exists_lattice hI hx
  refine ((e.summable_iff.2 (summable_bell L one_pos)).congr fun a => ?_).hasSum
  rw [he, gaussian_toMixed, Function.comp_apply]

/-- Each factor of the error is at most the exponential of the size of the field. -/
theorem theta_error_le : (√|(discr K : ℝ)| / 2 ^ nrComplexPlaces K)⁻¹ *
    (2 * (4 * finrank ℚ K) ^ finrank ℚ K * (√|(discr K : ℝ)| / 2 ^ nrComplexPlaces K)) ^ finrank ℚ K ≤
      exp (fieldSize K ^ 4) := by
  have large := two_le_fieldSize K
  have degree : finrank ℚ K ≤ fieldSize K - 1 := by unfold fieldSize; linarith [log_discr_nonneg K]
  have places : nrComplexPlaces K ≤ finrank ℚ K := by linarith [card_add_two_mul_card_eq_rank K]
  have one : 1 ≤ |(discr K : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero K)
  have small : √|(discr K : ℝ)| / 2 ^ nrComplexPlaces K ≤ exp (fieldSize K) :=
    (div_le_self (sqrt_nonneg _) (one_le_pow₀ one_le_two)).trans <|
      (sqrt_le_iff.2 ⟨abs_nonneg _, le_self_pow₀ one two_ne_zero⟩).trans <|
        le_exp_of_log_le (by unfold fieldSize; linarith [(finrank ℚ K).cast_nonneg (α := ℝ)])
  generalize fieldSize K = s at *
  generalize finrank ℚ K = n at *
  have two : 2 ≤ exp s := by linarith [add_one_le_exp s]
  have four : 4 * n ≤ exp s * exp s := by nlinarith [two_mul_le_exp (x := s)]
  have inverse : (√|(discr K : ℝ)| / 2 ^ nrComplexPlaces K)⁻¹ ≤ exp s ^ n := by
    rw [inv_div]
    exact (div_le_self (by positivity) (one_le_sqrt.2 one)).trans
      ((pow_le_pow_right₀ one_le_two places).trans (pow_le_pow_left₀ zero_le_two two n))
  calc _ ≤ exp s ^ n * (exp s * (exp s * exp s) ^ n * exp s) ^ n := by gcongr
    _ = exp (n * s * (2 * n + 3)) := by simp only [← exp_add, ← exp_nat_mul]; ring_nf
    _ ≤ exp ((s - 1) * s * (2 * (s - 1) + 3)) := by gcongr; nlinarith
    _ ≤ exp (s ^ 4) := exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left large (show 0 ≤ s ^ 3 by positivity)])

/-- The theta series is the density of the lattice, up to an error that depends only on the field. -/
theorem theta_sub_density (hI : I ≠ ⊥) (hx : mixedEmbedding.norm x ≠ 0) :
    theta I x - 2 ^ nrComplexPlaces K / √|(discr K : ℝ)| / (I.absNorm * mixedEmbedding.norm x) ∈
      Set.Icc 0 (exp (fieldSize K ^ 4)) := by
  obtain ⟨L, _, _, e, he, covolume⟩ := exists_lattice hI hx
  have degree : finrank ℚ K ≠ 0 := finrank_pos.ne'
  have nonneg := mixedEmbedding.norm_nonneg x
  have : I.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hI
  obtain ⟨δ, hδ, root⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ finrank ℚ K = I.absNorm * mixedEmbedding.norm x :=
    ⟨_, by positivity, rpow_inv_natCast_pow (by positivity) degree⟩
  have apart (v) (hv : v ∈ L) (ne : v ≠ 0) : δ ≤ ‖v‖ := by
    obtain ⟨a, ha⟩ := e.surjective ⟨v, hv⟩
    have eq : toMixed K v = mixedEmbedding K (a : 𝓞 K) * x := by rw [he, ha]
    refine le_of_pow_le_pow_left₀ degree (norm_nonneg v) (le_trans ?_ (norm_toMixed_le v))
    rw [root, eq, map_mul]
    exact mul_le_mul_of_nonneg_right (absNorm_le_norm a.2 fun zero => ne (by simpa [zero] using eq)) nonneg
  have close := tsum_bell_sub_inv_covolume hδ apart (covolume.trans (by rw [euclidean.finrank, root]))
  rw [euclidean.finrank, covolume, mul_inv, ← div_eq_mul_inv] at close
  simp only [theta, he, gaussian_toMixed]
  rw [e.tsum_eq fun v => bell 1 v.1, ← inv_div √_]
  exact ⟨close.1, close.2.trans theta_error_le⟩

end PolynomialFactoring
