import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Isometries

/-!
# Random vectors that have no preferred direction

A random vector is *spherical* if its component along a unit vector has the same law for all unit vectors. Such a vector
keeps its law when its direction is drawn again. Since a law is determined by its one-dimensional marginals, this comes
down to the symmetry of the inner product, and no integration in polar coordinates is needed.
-/

noncomputable section

namespace PlantedClique

open Finset Matrix MeasureTheory

variable {Ω β I J : Type} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype I] [Fintype J] {μ ν : Random (I → ℝ)}

/-- The theorem of Cramér and Wold: the laws of its components determine the law of a vector. -/
theorem Random.ext_of_marginals (same : ∀ a, μ.map (a ⬝ᵥ ·) = ν.map (a ⬝ᵥ ·)) : μ = ν := by
  refine Random.ext (Measure.ext_of_integral_cos fun a c => ?_)
  have wave := congrArg (Random.ex · fun s => Real.cos (s + c)) (same a)
  rwa [μ.ex_map, ν.ex_map] at wave

/-! ## Spherical laws -/

/-- The law of `a ⬝ᵥ x` depends only on the length of `a`. -/
def Spherical (μ : Random (I → ℝ)) : Prop := ∀ a b : I → ℝ, l2Norm a = l2Norm b → μ.map (a ⬝ᵥ ·) = μ.map (b ⬝ᵥ ·)

theorem Random.marginal_mulVec (μ : Random (I → ℝ)) (F : Matrix J I ℝ) (a : J → ℝ) :
    (μ.map (F *ᵥ ·)).map (a ⬝ᵥ ·) = μ.map ((Fᵀ *ᵥ a) ⬝ᵥ ·) := by
  rw [μ.map_map]
  simp only [adjoint_dotProduct]

namespace Spherical

/-- A law that no rotation changes is spherical. -/
theorem of_invariant [DecidableEq I] (invariant : ∀ R : Matrix I I ℝ, Rᵀ * R = 1 → μ.map (R *ᵥ ·) = μ) :
    Spherical μ := by
  intro a b same
  obtain ⟨R, hR, rfl, -⟩ := exists_reflection same
  rw [← μ.marginal_mulVec, invariant R hR]

/-- All projections of a spherical vector to the same dimension have the same law. -/
theorem map_mulVec_congr [DecidableEq J] (h : Spherical μ) {F F' : Matrix J I ℝ} (hF : F * Fᵀ = 1)
    (hF' : F' * F'ᵀ = 1) : μ.map (F *ᵥ ·) = μ.map (F' *ᵥ ·) := by
  refine Random.ext_of_marginals fun a => ?_
  rw [μ.marginal_mulVec, μ.marginal_mulVec]
  exact h _ _ ((l2Norm_isometry_mulVec (V := Fᵀ) hF a).trans (l2Norm_isometry_mulVec (V := F'ᵀ) hF' a).symm)

/-- A spherical vector has mean zero. -/
theorem ex_dotProduct (h : Spherical μ) (a : I → ℝ) : μ.ex (a ⬝ᵥ ·) = 0 := by
  have mirrored := congrArg (Random.ex · fun s => s) (h _ _ (l2Norm_neg a))
  rw [μ.ex_map, μ.ex_map] at mirrored
  simp only [neg_dotProduct, Random.ex, integral_neg] at mirrored ⊢
  linarith

/-- A random step leaves every spherical law unchanged, if it keeps lengths and is its own adjoint. The latter means
that `⟨a, x⟩` gets the same law whether the step is applied to `x` or to `a`. -/
theorem bind_eq (h : Spherical μ) {step : (I → ℝ) → Random (I → ℝ)}
    (length : ∀ x, ∀ᵐ x' ∂(step x).toMeasure, l2Norm x' = l2Norm x)
    (adjoint : ∀ a x, (step x).map (a ⬝ᵥ ·) = (step a).map (x ⬝ᵥ ·)) (measurable : Measurable step := by fun_prop) :
    μ.bind step = μ := by
  refine Random.ext_of_marginals fun a => ?_
  calc (μ.bind step).map (a ⬝ᵥ ·) = μ.bind fun x => (step a).map (· ⬝ᵥ x) := by
        rw [μ.bind_map]
        exact μ.bind_congr fun x => by simp only [adjoint a x, dotProduct_comm x]
    _ = (step a).bind fun a' => μ.map (a' ⬝ᵥ ·) := μ.bind_comm (step a) (f := fun x a' => .pure (a' ⬝ᵥ x))
    _ = (step a).bind fun _ => μ.map (a ⬝ᵥ ·) := Random.bind_congr_ae ((length a).mono fun a' same => h a' a same)
    _ = _ := Random.bind_const _ _

end Spherical

/-! ## Gaussians and uniform unit vectors -/

/-- A uniform unit vector is the direction of a Gaussian vector. -/
theorem sphere_eq : sphere I = (gaussian I).map unit := by
  refine Random.ext ?_
  rw [Random.toMeasure_map _ (measurable_unit measurable_id')]
  exact congrArg (Measure.map · _) (funext₂ fun x i => by simp [unit, l2Norm_real, div_eq_inv_mul])

theorem ae_sphere [Nonempty I] : ∀ᵐ x ∂(sphere I).toMeasure, l2Norm x = 1 :=
  uniformSphere_ae_unit.mono fun x hx => by rw [l2Norm_real, hx, Real.sqrt_one]

/-- A projection of a Gaussian vector is a Gaussian vector. -/
theorem gaussian_map_orthonormal_rows [DecidableEq J] {F : Matrix J I ℝ} (hF : F * Fᵀ = 1) :
    (gaussian I).map (F *ᵥ ·) = gaussian J :=
  Random.ext ((gaussian I).toMeasure_map.trans (stdGaussian_map_mulVec hF))

theorem sphere_map_rotation [DecidableEq I] {R : Matrix I I ℝ} (hR : Rᵀ * R = 1) :
    (sphere I).map (R *ᵥ ·) = sphere I :=
  Random.ext ((sphere I).toMeasure_map.trans (uniformSphere_map_mulVec (mul_eq_one_comm.1 hR)))

theorem spherical_gaussian : Spherical (gaussian I) := by
  classical
  exact .of_invariant fun _ hR => gaussian_map_orthonormal_rows (mul_eq_one_comm.1 hR)

theorem spherical_sphere : Spherical (sphere I) := by
  classical
  exact .of_invariant fun _ => sphere_map_rotation

/-- A linear form in Gaussians is a Gaussian, whose standard deviation is the length of the form. -/
theorem gaussian_marginal (a : I → ℝ) : ((gaussian I).map (a ⬝ᵥ ·)).toMeasure = stdNormal.map (l2Norm a * ·) := by
  rw [Random.toMeasure_map, toMeasure_gaussian, stdGaussian_map_dotProduct, gaussianReal_toNNReal]
  simp only [dotProduct_self_eq_l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg a), zero_add]

theorem ex_gaussian_dotProduct (S : I → ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ := by fun_prop) :
    ((gaussian I).ex fun G => φ (S ⬝ᵥ G)) = ∫ z, φ (l2Norm S * z) ∂stdNormal := by
  rw [← (gaussian I).ex_map (f := (S ⬝ᵥ ·)) (hφ := hφ), Random.ex, gaussian_marginal,
    integral_map (by fun_prop) hφ.aestronglyMeasurable]

/-- A uniform unit vector almost never lies in a given hyperplane. -/
theorem ae_sphere_dotProduct_ne_zero {a : I → ℝ} (nonzero : a ≠ 0) : ∀ᵐ x ∂(sphere I).toMeasure, a ⬝ᵥ x ≠ 0 := by
  have marginal : ∀ᵐ s ∂((gaussian I).map (a ⬝ᵥ ·)).toMeasure, ¬s = 0 := by
    rw [gaussian_marginal, ae_iff, Measure.map_apply (by fun_prop) (by measurable_set)]
    simp [Set.preimage, nonzero]
  rw [Random.ae_map] at marginal
  simp only [ne_eq]
  rw [sphere_eq, Random.ae_map (measurable_unit measurable_id')]
  filter_upwards [marginal] with g hg
  rw [unit, dotProduct_smul]
  exact smul_ne_zero (inv_ne_zero (l2Norm_eq_zero.not.2 fun zero => hg (by simp [zero]))) hg

/-! ## A vector of given length in a uniform direction -/

variable (I) in
/-- A uniform vector of length `r`. -/
def shell (r : ℝ) : Random (I → ℝ) := (sphere I).map (r • ·)

@[fun_prop] theorem measurable_shell {r : Ω → ℝ} (hr : Measurable r) : Measurable fun ω => shell I (r ω) := by
  unfold shell; fun_prop

@[simp] theorem shell_one : shell I 1 = sphere I := by simp [shell]

theorem shell_marginal (r : ℝ) (a : I → ℝ) : (shell I r).map (a ⬝ᵥ ·) = (sphere I).map ((r • a) ⬝ᵥ ·) := by
  rw [shell, Random.map_map]
  simp only [dotProduct_smul, smul_dotProduct]

theorem spherical_shell (r : ℝ) : Spherical (shell I r) := fun a b same => by
  rw [shell_marginal, shell_marginal]
  exact spherical_sphere _ _ (by simp only [l2Norm_real_smul, same])

theorem ae_shell [Nonempty I] {r : ℝ} (nonneg : 0 ≤ r) : ∀ᵐ x ∂(shell I r).toMeasure, l2Norm x = r := by
  rw [shell, Random.ae_map]
  exact ae_sphere.mono fun x hx => by rw [l2Norm_smul_of_nonneg nonneg, hx, mul_one]

theorem ae_shell_l2Norm (x : I → ℝ) : ∀ᵐ x' ∂(shell I (l2Norm x)).toMeasure, l2Norm x' = l2Norm x := by
  cases isEmpty_or_nonempty I
  · exact ae_of_all _ fun _ => congrArg _ (Subsingleton.elim _ _)
  · exact ae_shell (l2Norm_nonneg x)

/-- Drawing the direction again is its own adjoint. -/
theorem shell_adjoint (a x : I → ℝ) : (shell I (l2Norm x)).map (a ⬝ᵥ ·) = (shell I (l2Norm a)).map (x ⬝ᵥ ·) := by
  rw [shell_marginal, shell_marginal]
  exact spherical_sphere _ _ (by simp only [l2Norm_smul_of_nonneg (l2Norm_nonneg _), mul_comm])

/-- The direction of a spherical vector is uniform and independent of its length. -/
theorem Spherical.bind_shell (h : Spherical μ) : (μ.bind fun x => shell I (l2Norm x)) = μ :=
  h.bind_eq ae_shell_l2Norm shell_adjoint

/-- A Gaussian vector is a uniform unit vector times an independent length. -/
theorem gaussian_eq_bind_sphere : gaussian I = (gaussian I).bind fun g => (sphere I).map (l2Norm g • ·) :=
  spherical_gaussian.bind_shell.symm

/-! ## Moments -/

/-- The mean of a homogeneous function on the sphere can be read off from its Gaussian mean. -/
theorem ex_gaussian_of_homogeneous {φ : (I → ℝ) → ℝ} {q : ℕ} (homogeneous : ∀ (r : ℝ) x, φ (r • x) = (r ^ 2) ^ q * φ x)
    (growth : ExpGrowth φ := by fun_prop) (measurable : Measurable φ := by fun_prop) :
    (gaussian I).ex φ = ((gaussian I).ex fun g => (g ⬝ᵥ g) ^ q) * (sphere I).ex φ := by
  have integrable : Integrable φ (gaussian I).toMeasure := integrable_of_expGrowth measurable growth
  rw [gaussian_eq_bind_sphere] at integrable
  conv_lhs => rw [gaussian_eq_bind_sphere]
  rw [Random.ex_bind _ integrable, ← Random.ex_mul_const]
  refine Random.ex_congr _ fun g => ?_
  rw [Random.ex_map]
  simp only [homogeneous, Random.ex_const_mul, dotProduct_self_eq_l2Norm_sq]

/-- A uniform unit vector has the covariance matrix `1 / dimension`. -/
theorem ex_sphere_dotProduct_mul (a b : I → ℝ) :
    ((sphere I).ex fun x => (a ⬝ᵥ x) * (b ⬝ᵥ x)) = a ⬝ᵥ b / Fintype.card I := by
  cases isEmpty_or_nonempty I
  · simp [dotProduct]
  have split := ex_gaussian_of_homogeneous (φ := fun x => (a ⬝ᵥ x) * (b ⬝ᵥ x)) (q := 1) fun r x => by
    simp only [dotProduct_smul, smul_eq_mul]; ring
  simp only [Random.ex, toMeasure_gaussian, pow_one, integral_dotProduct_mul_stdGaussian,
    integral_dotProduct_self_stdGaussian] at split
  rw [split, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Random.ex]

/-- The moment of order `2 q` of a standard Gaussian is `1 · 3 ⋯ (2 q - 1)`, which is at most `(2 q) ^ q`. -/
theorem ex_gaussian_dotProduct_pow_le (a : I → ℝ) (q : ℕ) :
    ((gaussian I).ex fun g => (a ⬝ᵥ g) ^ (2 * q)) ≤ (2 * q * l2Norm a ^ 2) ^ q := by
  have factor (i) (hi : i ∈ range q) : (2 * i + 1 : ℝ) ≤ 2 * q := by
    have := mem_range.1 hi
    exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * q)
  calc _ = l2Norm a ^ (2 * q) * ∏ i ∈ range q, (2 * i + 1 : ℝ) := by
        rw [ex_gaussian_dotProduct a (· ^ (2 * q))]
        simp only [mul_pow, integral_const_mul, integral_pow_even_stdNormal]
    _ ≤ l2Norm a ^ (2 * q) * ∏ _i ∈ range q, (2 * q : ℝ) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity) factor) (by positivity)
    _ = _ := by rw [prod_const, card_range]; ring

/-- Jensen's inequality for the squared length of a Gaussian vector. -/
theorem card_pow_le_ex_gaussian (q : ℕ) : (Fintype.card I : ℝ) ^ q ≤ (gaussian I).ex fun g => (g ⬝ᵥ g) ^ q := by
  rw [← integral_dotProduct_self_stdGaussian]
  exact (convexOn_pow q).map_integral_le (by fun_prop) isClosed_Ici (.of_forall dotProduct_self_star_nonneg)
    (by integrable_by_growth) (by integrable_by_growth)

/-- The even moments of a component of a uniform unit vector obey the same bound as those of a Gaussian of the same
variance. -/
theorem ex_sphere_dotProduct_pow_le (a : I → ℝ) (q : ℕ) :
    ((sphere I).ex fun x => (a ⬝ᵥ x) ^ (2 * q)) ≤ (2 * q * l2Norm a ^ 2 / Fintype.card I) ^ q := by
  cases isEmpty_or_nonempty I
  · simp [dotProduct, pow_mul]
  have pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  have nonneg := (sphere I).ex_nonneg fun x => (even_two_mul q).pow_nonneg (a ⬝ᵥ x)
  have homogeneous (r : ℝ) (x : I → ℝ) : (a ⬝ᵥ r • x) ^ (2 * q) = (r ^ 2) ^ q * (a ⬝ᵥ x) ^ (2 * q) := by
    rw [dotProduct_smul, smul_eq_mul]; ring
  rw [div_pow, le_div_iff₀' (pow_pos pos q)]
  calc _ ≤ ((gaussian I).ex fun g => (g ⬝ᵥ g) ^ q) * (sphere I).ex fun x => (a ⬝ᵥ x) ^ (2 * q) :=
        mul_le_mul_of_nonneg_right (card_pow_le_ex_gaussian q) nonneg
    _ = (gaussian I).ex fun g => (a ⬝ᵥ g) ^ (2 * q) := (ex_gaussian_of_homogeneous homogeneous).symm
    _ ≤ _ := ex_gaussian_dotProduct_pow_le a q

theorem integrable_sphere_dotProduct_pow {a : I → ℝ} (ha : l2Norm a = 1) (q : ℕ) :
    Integrable (fun x => (a ⬝ᵥ x) ^ q) (sphere I).toMeasure :=
  have := nonempty_of_unit ha
  .of_bound (by fun_prop) 1 <| ae_sphere.mono fun x hx => by
    grw [Real.norm_eq_abs, abs_pow, abs_dotProduct_le, ha, hx, one_mul, one_pow]

/-- The bound on the moments, in the form in which Markov's inequality and sums of error terms use it. -/
theorem meanLE_sphere_dotProduct_pow {a : I → ℝ} (ha : l2Norm a = 1) (q : ℕ) :
    (sphere I).MeanLE (fun x => (a ⬝ᵥ x) ^ (2 * q)) ((2 * q / Fintype.card I) ^ q) :=
  .of_nonneg (integrable_sphere_dotProduct_pow ha _) (fun _ => (even_two_mul q).pow_nonneg _)
    (by simpa [ha] using ex_sphere_dotProduct_pow_le a q)

end PlantedClique
