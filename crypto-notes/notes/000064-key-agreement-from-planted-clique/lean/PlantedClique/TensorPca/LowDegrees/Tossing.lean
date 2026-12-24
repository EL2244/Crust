import PlantedClique.Gaussians.Spheres
import PlantedClique.Gaussians.Substitution
import PlantedClique.Signs.Completion
import PlantedClique.TensorPca.Tests

/-!
# From Gaussians to signs

A reduction applies a linear map `A` of norm at most 1 to its input, and adds fresh noise to make the noise standard
again. It then divides each entry by some large `ν`, clips it to `[-1, 1]`, and tosses a sign with this mean. If the
input was `w` plus Gaussian noise, then the signs are independent, and their means are very nearly the entries of
`A w / ν`, as long as these are small.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Finset Matrix MeasureTheory

variable {I J α : Type} [Fintype I] [Fintype J] [MeasurableSpace α] {ν t : ℝ} {f : (I → Bool) → ℝ}

/-! ## One entry -/

/-- The mean of the sign that is tossed for `t` plus a Gaussian. -/
def tossMean (ν t : ℝ) : ℝ := ∫ z, clip ((t + z) / ν) ∂stdNormal

@[fun_prop] theorem measurable_tossMean (ν : ℝ) {u : α → ℝ} (hu : Measurable u) :
    Measurable fun a => tossMean ν (u a) := by
  unfold tossMean; fun_prop

theorem abs_tossMean_le (ν t : ℝ) : |tossMean ν t| ≤ 1 := abs_integral_le_const fun _ => abs_clip_le _

@[simp] theorem tossMean_zero (ν : ℝ) : tossMean ν 0 = 0 := by
  have odd := measurableEmbedding_neg.integral_map (μ := stdNormal) fun z => clip (z / ν)
  simp only [stdNormal_map_neg, neg_div, clip_neg, integral_neg] at odd
  simp only [tossMean, zero_add]
  linarith

theorem abs_div_sub_div_le (hν : 1 ≤ ν) (t t' : ℝ) : |t / ν - t' / ν| ≤ |t - t'| := by
  rw [← sub_div, abs_div]
  exact div_le_self (abs_nonneg _) (hν.trans (le_abs_self ν))

theorem abs_tossMean_sub_le (hν : 1 ≤ ν) (t t' : ℝ) : |tossMean ν t - tossMean ν t'| ≤ |t - t'| := by
  rw [tossMean, tossMean, ← integral_sub integrable_clip integrable_clip]
  exact abs_integral_le_const fun z => (abs_clip_sub_clip_le _ _).trans ((abs_div_sub_div_le hν _ _).trans (by simp))

private theorem abs_clip_sub_le_pow (y : ℝ) {q : ℕ} (pos : q ≠ 0) : |clip y - y| ≤ |y| ^ q := by
  obtain small | large := le_total |y| 1
  · rw [clip_of_abs_le small, sub_self, abs_zero]; positivity
  refine le_trans ?_ (le_self_pow₀ large pos)
  grind [clip_cases y]

/-- The mean is `t / ν`, up to an error that decreases faster than every power of `1 / ν`. -/
theorem tossMean_nearly_linear {q : ℕ} (pos : q ≠ 0) : ∃ c : ℕ, ∀ ν t : ℝ, 0 < ν →
    |tossMean ν t - t / ν| ≤ (2 / ν) ^ q * (|t| ^ q + c) := by
  obtain ⟨c, moment⟩ := exists_nat_ge (∫ z, |z| ^ q ∂stdNormal)
  refine ⟨c, fun ν t hν => ?_⟩
  have mean : t / ν = ∫ z, (t + z) / ν ∂stdNormal := by
    rw [integral_div, integral_add (integrable_const t) (by integrable_by_growth)]
    simp
  have each (z : ℝ) : |(t + z) / ν| ^ q ≤ (2 / ν) ^ q * (|t| ^ q + |z| ^ q) :=
    calc _ = |t + z| ^ q / ν ^ q := by rw [abs_div, abs_of_pos hν, div_pow]
      _ ≤ 2 ^ q * (|t| ^ q + |z| ^ q) / ν ^ q := by
          grw [abs_add_le, add_pow_le (abs_nonneg t) (abs_nonneg z), pow_le_pow_right₀ one_le_two (q.sub_le 1)]
      _ = _ := by ring
  -- The error is due to clipping, which changes a number by at most its `q`-th power.
  rw [mean, tossMean, ← integral_sub integrable_clip (by integrable_by_growth)]
  refine (abs_integral_le_of_abs_le (by integrable_by_growth) fun z =>
    (abs_clip_sub_le_pow _ pos).trans (each z)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (by integrable_by_growth)]
  grw [moment]
  simp

/-! ## All entries -/

/-- The mean of a test changes little if the means of the signs move by at most the entries of a short vector `d`. -/
theorem abs_ex_signs_sub_le_card (bounded : ∀ y, |f y| ≤ 1) {m m' d : I → ℝ} (h : ∀ i, |m i - m' i| ≤ |d i|) :
    |(signs m).ex f - (signs m').ex f| ≤ Fintype.card I * l2Norm d :=
  (abs_ex_signs_sub_le m m' bounded).trans <|
    (sum_le_sum fun i _ => (h i).trans (abs_apply_le_l2Norm d i)).trans (by simp)

variable [DecidableEq I] {A : Matrix I J ℝ}

/-- Fresh noise makes up for what the map `A` takes from the noise of its input. So together they turn `w` plus noise
into `A w` plus noise. -/
theorem ex_completion (hA : A.opNorm ≤ 1) (φ : (I → ℝ) → ℝ) (measurable : Measurable φ) (bounded : ∀ y, |φ y| ≤ 1)
    (w : J → ℝ) : ((gaussian J).ex fun G => (gaussian I).ex fun g => φ (A *ᵥ (w + G) + complement A *ᵥ g))
      = (gaussian I).ex fun G => φ (A *ᵥ w + G) := by
  conv_rhs => rw [← gaussian_top_up (mul_transpose_add_complement hA)]
  rw [Random.ex_bind_of_bounded _ fun _ => bounded _]
  simp (disch := fun_prop) only [Random.ex_map, mulVec_add, add_assoc]

/-- The mean of `f` on the signs that the reduction makes from the input `T`, with the linear map `A`. -/
def afterMap (ν : ℝ) (A : Matrix I J ℝ) (f : (I → Bool) → ℝ) (T : J → ℝ) : ℝ :=
  (gaussian I).ex fun g => (signs fun i => (A *ᵥ T + complement A *ᵥ g) i / ν).ex f

@[fun_prop] theorem measurable_afterMap (ν : ℝ) (A : Matrix I J ℝ) (f : (I → Bool) → ℝ) {T : α → J → ℝ}
    (hT : Measurable T) : Measurable fun a => afterMap ν A f (T a) := by
  unfold afterMap; fun_prop

/-- For a fixed input, this is a mean over a law with finitely many outcomes. -/
theorem afterMap_eq (T : J → ℝ) :
    afterMap ν A f T = ((gaussian I).mixture fun g => signs fun i => (A *ᵥ T + complement A *ᵥ g) i / ν).ex f :=
  ((gaussian I).ex_mixture f).symm

/-- On `w` plus noise, the reduction makes independent signs whose means come from `A w`. -/
theorem ex_afterMap (hA : A.opNorm ≤ 1) (bounded : ∀ y, |f y| ≤ 1) (w : J → ℝ) :
    ((gaussian J).ex fun G => afterMap ν A f (w + G)) = (signs fun i => tossMean ν ((A *ᵥ w) i)).ex f :=
  calc _ = (gaussian I).ex fun G => (signs fun i => ((A *ᵥ w) i + G i) / ν).ex f :=
        ex_completion hA (fun y => (signs fun i => y i / ν).ex f) (by fun_prop)
          (fun _ => Law.abs_ex_le_const _ bounded) w
    _ = _ := ex_gaussian_signs (fun i z => ((A *ᵥ w) i + z) / ν) (by fun_prop) f

theorem meanLE_afterMap (hA : A.opNorm ≤ 1) (nonneg : ∀ y, 0 ≤ f y) (bounded : ∀ y, |f y| ≤ 1) (w : J → ℝ) :
    (gaussian J).MeanLE (fun G => afterMap ν A f (w + G)) ((signs fun i => tossMean ν ((A *ᵥ w) i)).ex f) :=
  .of_nonneg (.of_bounded (by fun_prop) fun _ => Random.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ bounded)
    (fun _ => Random.ex_nonneg _ fun _ => Law.ex_nonneg _ _ nonneg) (ex_afterMap hA bounded w).le

/-- The mean changes little when the input is rounded. -/
theorem afterMap_lipschitz (hν : 1 ≤ ν) (hA : A.opNorm ≤ 1) (bounded : ∀ y, |f y| ≤ 1) (T T' : J → ℝ) :
    |afterMap ν A f T - afterMap ν A f T'| ≤ Fintype.card I * l2Norm (T - T') := by
  refine (Random.MeanLE.of_bounded (ae_of_all _ fun g => ?_)).abs_ex_sub_le
  refine (abs_ex_signs_sub_le_card bounded (d := A *ᵥ (T - T')) fun i =>
    (abs_div_sub_div_le hν _ _).trans (by simp [mulVec_sub])).trans ?_
  gcongr
  exact opNorm_le_one_iff.1 hA _

end PlantedClique.Pca
