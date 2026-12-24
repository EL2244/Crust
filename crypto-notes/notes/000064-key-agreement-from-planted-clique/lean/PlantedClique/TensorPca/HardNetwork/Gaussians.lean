import PlantedClique.Gaussians.Averages
import PlantedClique.TensorPca.Networks
import PlantedClique.TensorPca.Numerals
import Shared.LinearAlgebra.GrowthTactic

/-!
# A contraction that is hard on signs is hard on Gaussians

Given their magnitudes, Gaussians are uniform signs with known weights. A contraction is linear in each entry, so it
stays hard when its entries are weighted. The price is the largest weight `‖a‖`, once for each node.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Filter Finset MeasureTheory

variable {I : Type} [Fintype I] {k m Z : ℕ}

/-- On tensors of uniform signs, no test of size `Z` has correlation above `1 / Z` with the contraction. -/
def Network.HardOnSigns (H : Network k) (m Z : ℕ) : Prop :=
  ∀ f : (Fin k × Triple m → Bool) → ℝ, Tossable Z f →
    |(unif _).ex fun y => f y * H.contraction fun x => sgn (y x)| ≤ 1 / Z

/-- The same on Gaussian tensors. The test may even know the magnitudes `a` of the entries in advance, and has to be
efficient only as a function of their signs. -/
def Network.HardOnGaussians (H : Network k) (m Z : ℕ) : Prop :=
  ∀ f : (Fin k × Triple m → ℝ) → ℝ, Measurable f →
    (∀ a : Fin k × Triple m → ℝ, Tossable Z fun y : Fin k × Triple m → Bool => f fun x => a x * sgn (y x)) →
    |∫ z, f z * H.contraction z ∂stdGaussian _| ≤ 1 / Z

/-- Random changes of sign do not change Gaussians. So it is enough to bound the mean over the signs. -/
theorem abs_integral_le_of_signs {F B : (I → ℝ) → ℝ} (hF : Integrable F (stdGaussian I))
    (hB : Integrable B (stdGaussian I)) (h : ∀ a, |(unif (I → Bool)).ex fun y => F fun i => a i * sgn (y i)| ≤ B a) :
    |∫ z, F z ∂stdGaussian I| ≤ ∫ a, B a ∂stdGaussian I := by
  have same (y : I → Bool) : MeasurePreserving (fun a i => a i * sgn (y i)) (stdGaussian I) (stdGaussian I) :=
    measurePreserving_pi _ _ fun i =>
      ⟨measurable_mul_const (sgn (y i)), by simp [ProbabilityTheory.gaussianReal_map_mul_const]⟩
  have integral (y : I → Bool) : ∫ a, (F fun i => a i * sgn (y i)) ∂stdGaussian I = ∫ z, F z ∂stdGaussian I :=
    (same y).hasLaw.integral_comp hF.1
  calc _ = |(unif (I → Bool)).ex fun y => ∫ a, (F fun i => a i * sgn (y i)) ∂stdGaussian I| := by simp [integral]
    _ = |∫ a, ((unif (I → Bool)).ex fun y => F fun i => a i * sgn (y i)) ∂stdGaussian I| :=
        congrArg _ ((gaussian I).law_ex_comm _ fun y _ => (same y).integrable_comp_of_integrable hF)
    _ ≤ _ := abs_integral_le_of_abs_le hB h

namespace Network

variable (H : Network k)

theorem contraction_const_mul (t : ℝ) (z : Fin k × Triple m → ℝ) :
    (H.contraction fun x => t * z x) = t ^ k * H.contraction z := by
  simp [contraction, prod_mul_distrib, mul_div_assoc', mul_sum]

/-- The entries of a term are independent, so the mean of a contraction is the contraction of the means. -/
theorem ex_contraction {A : Type} (μ : Fin k × Triple m → Law A) (φ : Fin k × Triple m → A → ℝ) :
    ((Law.pi μ).ex fun y => H.contraction fun x => φ x (y x)) = H.contraction fun x => (μ x).ex (φ x) := by
  simp only [contraction, ← sum_filter, Law.ex_div_const, Law.ex_sum]
  refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
  rw [← Law.ex_pi_prod (fun u => μ (u, i u)),
    ← Law.pi_map_comp μ (e := fun u => (u, i u)) fun _ _ h => congrArg Prod.fst h]
  rfl

@[fun_prop] theorem measurable_contraction : Measurable (H.contraction (m := m)) := by
  unfold contraction
  simp only [← sum_filter]
  fun_prop

theorem integrable_mul_contraction {f : (Fin k × Triple m → ℝ) → ℝ} (measurable : Measurable f)
    (bounded : ∀ z, |f z| ≤ 1) : Integrable (fun z => f z * H.contraction z) (stdGaussian _) :=
  integrable_of_expGrowth (measurable.mul H.measurable_contraction)
    ((ExpGrowth.of_bounded bounded).mul (by unfold contraction; simp only [← sum_filter]; fun_prop))

variable {H}

/-- Weights `a` on the entries cost a factor `‖a‖ ^ k`. For a weight in `[-1, 1]` is the mean of a random sign, and a
test can undo signs that it knows. -/
theorem HardOnSigns.weighted {S : ℕ} (hard : H.HardOnSigns m Z) (size : (2 * S + 1) * 2 ≤ Z)
    {f : (Fin k × Triple m → Bool) → ℝ} (test : Tossable S f) (a : Fin k × Triple m → ℝ) :
    |(unif _).ex fun y => f y * H.contraction fun x => a x * sgn (y x)| ≤ ‖a‖ ^ k / Z := by
  -- The weighted contraction is a mean of plain ones, whose entries are multiplied by random signs `τ`.
  have mean (y : Fin k × Triple m → Bool) : (H.contraction fun x => a x * sgn (y x))
      = ‖a‖ ^ k * (signs fun x => a x / ‖a‖).ex fun τ => H.contraction fun x => sgn (τ x == y x) := by
    rw [signs, H.ex_contraction _ fun x b => sgn (b == y x), ← contraction_const_mul]
    refine congrArg _ (funext fun x => ?_)
    obtain rfl | nonzero := eq_or_ne a 0
    · simp
    have small : |a x / ‖a‖| ≤ 1 := by rw [abs_div, abs_norm, div_le_one (by positivity)]; exact norm_le_pi_norm a x
    simp only [sgn_beq, Law.ex_mul_const, ex_randomSign_sgn, clip_of_abs_le small]
    field_simp
  simp only [mean, mul_left_comm _ (‖a‖ ^ k)]
  rw [Law.ex_const_mul, abs_mul, abs_pow, abs_norm, div_eq_mul_one_div (‖a‖ ^ k)]
  simp only [← Law.ex_const_mul]
  rw [Law.ex_comm]
  gcongr
  refine Law.abs_ex_le_const _ fun τ => ?_
  -- For each `τ`, move these signs from the contraction to the test.
  have undo : ∀ t b : Bool, (t == (t == b)) = b := by decide
  have flip : Function.Involutive fun (y : Fin k × Triple m → Bool) x => τ x == y x := fun y => funext fun _ => undo _ _
  have cheap : LocalCirc (fun (y : Fin k × Triple m → Bool) x => τ x == y x) (0 + 0 + 1) :=
    .pi fun x => localCirc_op (· == ·) (localCirc_wires (.const (τ x))) (localCirc_wires (by fun_prop))
  rw [← ex_unif_comp (law_bijective flip.bijective)]
  simpa only [undo] using hard _ ((test.call cheap).mono size)

/-- There are only `k m³` Gaussians, so the `k`-th power of the largest magnitude has a mean of at most `m + O(1)`. -/
private theorem meanLE_norm_pow (k m : ℕ) [NeZero k] [NeZero m] :
    (gaussian (Fin k × Triple m)).MeanLE (‖·‖ ^ k) (m + k * ∫ x, (|x| ^ k) ^ 4 ∂stdNormal) := by
  have pos := NeZero.pos m
  -- If this power is above `m`, then it is at most its own fourth power divided by `m³`.
  have pointwise (a : Fin k × Triple m → ℝ) : |‖a‖ ^ k| ≤ m + (m ^ 3 : ℝ)⁻¹ * ∑ x, (|a x| ^ k) ^ 4 := by
    obtain ⟨top, largest : |a top| = ‖a‖⟩ := (IsGreatest.pi_norm a).1
    grw [← single_le_sum (fun _ _ => by positivity) (mem_univ top), largest, abs_pow, abs_norm]
    obtain low | high := le_total (‖a‖ ^ k) m
    · exact le_add_of_le_of_nonneg low (by positivity)
    · exact le_add_of_nonneg_of_le m.cast_nonneg (by rw [le_inv_mul_iff₀ (by positivity), pow_succ _ 3]; gcongr)
  have each (x : Fin k × Triple m) : (gaussian _).MeanLE (fun a => (|a x| ^ k) ^ 4) (∫ x, (|x| ^ k) ^ 4 ∂stdNormal) :=
    .of_nonneg (show Integrable _ (stdGaussian _) by integrable_by_growth) (fun _ => by positivity)
      (integral_eval_stdGaussian x (f := fun x => (|x| ^ k) ^ 4) (by fun_prop)).le
  have tail := (Random.MeanLE.sum univ fun x _ => each x).const_mul (c := (m ^ 3)⁻¹) (by positivity)
  exact (((Random.MeanLE.const m.cast_nonneg).add tail).of_le (.of_forall pointwise)).mono (by simp [field])

/-- **From signs to Gaussians,** at the cost of a factor `m²`. -/
theorem hardOnGaussians_of_signs (k C : ℕ) [NeZero k] :
    ∀ᶠ m : ℕ in atTop, ∀ H : Network k, H.HardOnSigns m (m ^ (C + 2)) → H.HardOnGaussians m (m ^ C) := by
  obtain ⟨c, moment⟩ := exists_nat_ge (k * ∫ x, (|x| ^ k) ^ 4 ∂stdNormal)
  have large : ∀ᶠ m : ℕ in atTop,
      0 < m ∧ (2 * m ^ C + 1) * 2 ≤ m ^ (C + 2) ∧ (m + c : ℝ) / (m ^ (C + 2) : ℕ) ≤ 1 / (m ^ C : ℕ) := by growth
  filter_upwards [large] with m ⟨pos, size, small⟩ H hard f measurable test
  have : NeZero m := ⟨pos.ne'⟩
  have largest := (meanLE_norm_pow k m).mono (add_le_add le_rfl moment)
  have bounded (z) : |f z| ≤ 1 := by simpa using (test z).bounded fun _ => true
  -- Bound the correlation given the magnitudes `a`, and then average over them.
  calc _ ≤ ∫ a, ‖a‖ ^ k / (m ^ (C + 2) : ℕ) ∂stdGaussian (Fin k × Triple m) :=
        abs_integral_le_of_signs (H.integrable_mul_contraction measurable bounded) (largest.integrable.div_const _)
          fun a => hard.weighted size (test a) a
    _ ≤ (m + c : ℝ) / (m ^ (C + 2) : ℕ) := by rw [integral_div]; gcongr; exact le_of_abs_le largest.abs_ex_le
    _ ≤ _ := small

end Network

end PlantedClique
