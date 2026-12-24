import PlantedClique.Gaussians.HermitePolynomials
import PlantedClique.Gaussians.Spheres

/-!
# The power series in the strength of a signal

The likelihood ratio of `r S + G` to the Gaussian vector `G` has a Taylor series in `r`. So the mean of any bounded
function of `r S + G` has one too, and its terms from the degree `D` on add up to `O(r |S|) ^ D`. This needs no
assumption, but it is useful only if `r |S|` is well below 1.

The paper expands the function itself in Hermite polynomials of many variables. As Section 14.5 notes, the mean of its
part of degree `j` at `S + G` is our Taylor coefficient, so polynomials of one variable are enough.
-/

noncomputable section

namespace PlantedClique

open Finset Matrix MeasureTheory

/-! ## The likelihood ratio, on Gaussian noise -/

variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ} {r : ℝ}

/-- The mean of the bound that `abs_hermite_le` gives for the coefficient of degree `j`. -/
theorem ex_gaussian_abs_add_pow (S : I → ℝ) (j : ℕ) :
    ((gaussian I).ex fun G => (|S ⬝ᵥ G| + l2Norm S) ^ j) = (∫ z, (|z| + 1) ^ j ∂stdNormal) * l2Norm S ^ j := by
  rw [ex_gaussian_dotProduct S fun x => (|x| + l2Norm S) ^ j, ← integral_mul_const]
  exact integral_congr fun z => by rw [abs_mul, abs_of_nonneg (l2Norm_nonneg S), ← mul_pow]; ring

/-- A shift of the noise can be traded for its likelihood ratio. -/
theorem ex_gaussian_shift (r : ℝ) (S : I → ℝ) (hF : Measurable F) : ((gaussian I).ex fun G => F (r • S + G))
    = (gaussian I).ex fun G => shiftDensity r (S ⬝ᵥ G) (S ⬝ᵥ S) * F G :=
  (integral_add_stdGaussian (r • S) hF).trans <| integral_congr fun G => by
    simp only [shiftDensity, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]

theorem integrable_shiftDensity (r v : ℝ) (S : I → ℝ) :
    Integrable (fun G => shiftDensity r (S ⬝ᵥ G) v) (gaussian I).toMeasure := by
  show Integrable (fun G => Real.exp _) (stdGaussian I)
  integrable_by_growth

theorem integrable_hermite (j : ℕ) (v : ℝ) (S : I → ℝ) :
    Integrable (fun G => hermite j (S ⬝ᵥ G) v) (gaussian I).toMeasure :=
  .of_abs_le (μ := stdGaussian I) (g := fun G => (|S ⬝ᵥ G| + √|v|) ^ j) (by integrable_by_growth) (by fun_prop)
    fun G => abs_hermite_le (by simp) ((Real.sq_sqrt (abs_nonneg v)).ge.trans (by gcongr; simp)) j

theorem integrable_truncatedDensity (D : ℕ) (r v : ℝ) (S : I → ℝ) :
    Integrable (fun G => truncatedDensity D r (S ⬝ᵥ G) v) (gaussian I).toMeasure :=
  integrable_finsetSum _ fun j _ => (integrable_hermite j v S).const_mul _

/-- On average, dropping the terms of degree `D` or more changes the likelihood ratio by `O(r |S|) ^ D`. -/
theorem ex_abs_density_sub_le (D : ℕ) : ∃ c : ℕ, ∀ (I : Type) [Fintype I] (S : I → ℝ) (r : ℝ), 0 ≤ r →
    ((gaussian I).ex fun G => |shiftDensity r (S ⬝ᵥ G) (S ⬝ᵥ S) - truncatedDensity D r (S ⬝ᵥ G) (S ⬝ᵥ S)|)
      ≤ c * (r * l2Norm S) ^ D := by
  let K (z : ℝ) : ℝ := (|z| + 1) ^ D * (Real.exp |z| + D)
  have hK : Integrable K stdNormal := by unfold K; integrable_by_growth
  obtain ⟨c, large⟩ := exists_nat_ge (1 + ∫ z, K z ∂stdNormal)
  refine ⟨c, fun I _ S r hr => ?_⟩
  -- The ratio depends only on the component of the noise along `S`, and its mean is 1.
  let W (z : ℝ) : ℝ := shiftDensity r (l2Norm S * z) (l2Norm S ^ 2)
  have hW : Integrable W stdNormal := by unfold W shiftDensity; integrable_by_growth
  have mean : ∫ z, W z ∂stdNormal = 1 := by
    rw [← ex_gaussian_dotProduct S (shiftDensity r · _), ← dotProduct_self_eq_l2Norm_sq]
    simpa only [mul_one, Random.ex_const] using (ex_gaussian_shift r S (F := fun _ => 1) measurable_const).symm
  rw [ex_gaussian_dotProduct S fun x => |shiftDensity r x _ - truncatedDensity D r x _|, dotProduct_self_eq_l2Norm_sq]
  calc _ ≤ ∫ z, (r * l2Norm S) ^ D * (W z + K z) ∂stdNormal :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hW.add hK).const_mul _)
          (.of_forall (abs_density_sub_le D hr (l2Norm_nonneg S)))
    _ = (1 + ∫ z, K z ∂stdNormal) * (r * l2Norm S) ^ D := by rw [integral_const_mul, integral_add hW hK, mean, mul_comm]
    _ ≤ _ := by gcongr

/-! ## The Taylor series of a test -/

/-- The coefficient of `r ^ j` in the mean of `F (r S + G)`. -/
def taylorCoeff (F : (I → ℝ) → ℝ) (j : ℕ) (S : I → ℝ) : ℝ :=
  (gaussian I).ex fun G => hermite j (S ⬝ᵥ G) (S ⬝ᵥ S) * F G

/-- The terms of degree `D` or more in the mean of `F (r S + G)`. -/
def taylorRemainder (F : (I → ℝ) → ℝ) (D : ℕ) (r : ℝ) (S : I → ℝ) : ℝ :=
  ((gaussian I).ex fun G => F (r • S + G)) - ∑ j ∈ range D, r ^ j * taylorCoeff F j S

section

variable {α : Type} [MeasurableSpace α] {S : α → I → ℝ}

@[fun_prop] theorem measurable_taylorCoeff (hF : Measurable F) (j : ℕ) (hS : Measurable S) :
    Measurable fun a => taylorCoeff F j (S a) := by
  unfold taylorCoeff; fun_prop

@[fun_prop] theorem measurable_taylorRemainder (hF : Measurable F) (D : ℕ) (r : ℝ) (hS : Measurable S) :
    Measurable fun a => taylorRemainder F D r (S a) := by
  unfold taylorRemainder; fun_prop

end

/-- The low terms of a test come from the low terms of the likelihood ratio. -/
theorem ex_truncatedDensity_mul (hF : Measurable F) (bounded : ∀ G, |F G| ≤ 1) (D : ℕ) (r : ℝ) (S : I → ℝ) :
    ((gaussian I).ex fun G => truncatedDensity D r (S ⬝ᵥ G) (S ⬝ᵥ S) * F G)
      = ((gaussian I).ex fun G => F (r • S + G)) - taylorRemainder F D r S := by
  simp only [taylorRemainder, sub_sub_cancel, truncatedDensity, sum_mul, mul_assoc, taylorCoeff, ← Random.ex_const_mul]
  exact integral_finsetSum _ fun j _ => ((integrable_hermite j _ S).mul_bounded hF bounded).const_mul _

/-- The bound on the remainder that holds for every bounded function, efficient or not. -/
theorem abs_taylorRemainder_le (D : ℕ) : ∃ c : ℕ, ∀ (I : Type) [Fintype I] (F : (I → ℝ) → ℝ), Measurable F →
    (∀ G, |F G| ≤ 1) → ∀ (S : I → ℝ) (r : ℝ), 0 ≤ r → |taylorRemainder F D r S| ≤ c * (r * l2Norm S) ^ D := by
  obtain ⟨c, small⟩ := ex_abs_density_sub_le D
  refine ⟨c, fun I _ F hF bounded S r hr => le_trans ?_ (small I S r hr)⟩
  have whole := integrable_shiftDensity r (S ⬝ᵥ S) S
  have part := integrable_truncatedDensity D r (S ⬝ᵥ S) S
  -- The remainder is the correlation of `F` with the terms that were dropped from the likelihood ratio.
  have remainder : taylorRemainder F D r S = (gaussian I).ex fun G =>
      (shiftDensity r (S ⬝ᵥ G) (S ⬝ᵥ S) - truncatedDensity D r (S ⬝ᵥ G) (S ⬝ᵥ S)) * F G := by
    rw [← sub_sub_cancel _ (taylorRemainder F D r S), ← ex_truncatedDensity_mul hF bounded, ex_gaussian_shift r S hF]
    simp only [sub_mul]
    exact (integral_sub (whole.mul_bounded hF bounded) (part.mul_bounded hF bounded)).symm
  rw [remainder]
  exact abs_integral_le_of_abs_le (whole.sub' part).abs fun G => by grw [abs_mul, bounded, mul_one]

end PlantedClique
