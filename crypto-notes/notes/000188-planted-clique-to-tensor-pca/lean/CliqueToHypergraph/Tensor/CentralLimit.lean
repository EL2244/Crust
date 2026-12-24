import CliqueToHypergraph.Tensor.Smoothing
import CliqueToHypergraph.Signs.Basic

/-!
# Sums of many signs, with some noise added, are Gaussian

This is the central limit theorem in total variation. We follow Lindeberg: the added noise makes any test smooth, and a
smooth test hardly notices when one sign is replaced by a Gaussian with the same mean.
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open Finset Function MeasureTheory Real

/-- A sign of mean `θ` and the Gaussian `θ + y` have the same mean, and nearly the same second moment. -/
theorem abs_ex_sign_sub_integral_le {φ : ℝ → ℝ} (hφ : IsTest φ) {θ A₀ A₁ A₂ C₂ C₃ : ℝ} (hθ : |θ| ≤ 1)
    (second : |A₂| ≤ C₂) (taylor : ∀ h, |φ h - (A₀ + A₁ * h + A₂ * h ^ 2)| ≤ C₃ * |h| ^ 3) :
    |((randomSign θ).ex fun b => φ (sgn b)) - ∫ y, φ (θ + y) ∂stdNormal| ≤ C₂ * θ ^ 2 + 33 * C₃ := by
  have nonneg : 0 ≤ C₃ := by simpa using (abs_nonneg _).trans (taylor 1)
  have discrete := (randomSign θ).abs_ex_sub_le fun b => taylor (sgn b)
  simp only [sgn_sq, abs_sgn, Law.ex_add, Law.ex_const_mul, Law.ex_const, ex_randomSign_sgn,
    clip_of_abs_le hθ] at discrete
  have cube (y : ℝ) : |θ + y| ^ 3 ≤ 8 + 8 * y ^ 4 := by
    rw [← (show Even 4 by decide).pow_abs y]
    have triangle := abs_add_le θ y
    rcases le_total |y| 1 with h | h
    · linarith [pow_le_pow_left₀ (abs_nonneg _) (show |θ + y| ≤ 2 by linarith) 3, pow_nonneg (abs_nonneg y) 4]
    · linarith [pow_le_pow_left₀ (abs_nonneg _) (show |θ + y| ≤ 2 * |y| by linarith) 3,
        pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)]
  have gaussian := abs_integral_le_of_abs_le (μ := stdNormal) (g := fun y => C₃ * (8 + 8 * y ^ 4))
    (by integrable_by_growth) fun y => (taylor (θ + y)).trans (mul_le_mul_of_nonneg_left (cube y) nonneg)
  have expand (y : ℝ) : A₀ + A₁ * (θ + y) + A₂ * (θ + y) ^ 2
      = (A₁ + 2 * A₂ * θ) * y + A₂ * y ^ 2 + (A₀ + A₁ * θ + A₂ * θ ^ 2) := by ring
  simp only [expand, integral_const_mul] at gaussian
  rw [integral_sub (hφ.comp (g := fun y => θ + y) (by fun_prop)).integrable (by integrable_by_growth)] at gaussian
  repeat rw [integral_add (by integrable_by_growth) (by integrable_by_growth)] at gaussian
  rw [integral_const_mul _ fun y => y] at gaussian
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, integral_id_stdNormal, integral_sq_stdNormal,
    integral_pow_four_stdNormal] at gaussian
  have variance : |A₂ * θ ^ 2| ≤ C₂ * θ ^ 2 := by
    rw [abs_mul, abs_sq]; exact mul_le_mul_of_nonneg_right second (sq_nonneg θ)
  rw [abs_le] at discrete gaussian variance ⊢
  exact ⟨by linarith [discrete.1, gaussian.2, variance.2], by linarith [discrete.2, gaussian.1, variance.1]⟩

/-- The hybrid argument: replace the signs by Gaussians one at a time. -/
theorem abs_ex_signs_sub_integral_le {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : (κ → ℝ) → ℝ} (hΦ : IsTest Φ)
    (θ error : κ → ℝ) (one : ∀ k u,
      |((randomSign (θ k)).ex fun b => Φ (update u k (sgn b))) - ∫ y, Φ (update u k (θ k + y)) ∂stdNormal| ≤ error k) :
    |((signs θ).ex fun ε => Φ fun k => sgn (ε k)) - ∫ y, Φ (fun k => θ k + y k) ∂stdGaussian κ| ≤ ∑ k, error k := by
  let mix (S : Finset κ) (ε : κ → Bool) (y : κ → ℝ) (k : κ) : ℝ := if k ∈ S then sgn (ε k) else θ k + y k
  let hybrid (S : Finset κ) := (signs θ).ex fun ε => ∫ y, Φ (mix S ε y) ∂stdGaussian κ
  have test (S : Finset κ) (ε : κ → Bool) : IsTest fun y => Φ (mix S ε y) :=
    hΦ.comp (Measurable.of_eval fun k => by by_cases h : k ∈ S <;> simp only [mix, h, ↓reduceIte] <;> fun_prop)
  have step (S : Finset κ) (k : κ) (hk : k ∉ S) : |hybrid (insert k S) - hybrid S| ≤ error k := by
    have sign ε y b : mix (insert k S) (update ε k b) y = update (mix S ε y) k (sgn b) :=
      funext fun j => by by_cases h : j = k <;> simp [mix, h]
    have noise ε y t : mix S ε (update y k t) = update (mix S ε y) k (θ k + t) :=
      funext fun j => by by_cases h : j = k <;> simp [mix, h, hk]
    rw [show hybrid (insert k S) = _ from Law.ex_pi_update _ k _]
    refine (signs θ).abs_ex_sub_le_const fun ε => ?_
    rw [ex_integral _ _ fun b => test _ (update ε k b),
      show ∫ y, Φ (mix S ε y) ∂stdGaussian κ = _ from integral_pi_update k (test S ε).measurable
        ((test S ε).integrable (μ := stdGaussian κ))]
    refine (IsTest.ex _ fun b => test _ (update ε k b)).abs_integral_sub_le
      (IsTest.integral (f := fun y t => Φ (mix S ε (update y k t)))
        ((test S ε).comp (measurable_fst.update measurable_snd)) stdNormal) (stdGaussian κ) fun y => ?_
    simpa only [sign, noise] using one k (mix S ε y)
  have total (S : Finset κ) : |hybrid S - hybrid ∅| ≤ ∑ k ∈ S, error k := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih => rw [sum_insert hk]; exact (abs_sub_le _ _ _).trans (add_le_add (step S k hk) ih)
  simpa only [hybrid, mix, mem_univ, notMem_empty, ite_true, ite_false, integral_const, probReal_univ, one_smul,
    Law.ex_const] using total univ

/-- Sums of disjoint blocks of Gaussians, topped up to variance 1 with fresh noise, are standard Gaussians. -/
theorem stdGaussian_map_blockSums {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℝ}
    (variance : a ^ 2 * Fintype.card κ + b ^ 2 = 1) :
    ((stdGaussian (ι × κ)).prod (stdGaussian ι)).map (fun p i => a * ∑ j, p.1 (i, j) + b * p.2 i) = stdGaussian ι := by
  have sums : Measurable fun (p : (ι × κ → ℝ) × (ι → ℝ)) i => a * ∑ j, p.1 (i, j) + b * p.2 i := by fun_prop
  refine Measure.ext_of_integral_cos fun t c => ?_
  let u : ι × κ → ℝ := fun k => a * t k.1
  have phase (y : ι × κ → ℝ) (g : ι → ℝ) : t ⬝ᵥ (fun i => a * ∑ j, y (i, j) + b * g i) = u ⬝ᵥ y + (b • t) ⬝ᵥ g := by
    simp only [dotProduct, u, Fintype.sum_prod_type, ← mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have length : u ⬝ᵥ u + (b • t) ⬝ᵥ (b • t) = t ⬝ᵥ t := by
    simp only [dotProduct, u, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Pi.smul_apply,
      smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linear_combination t i * t i * variance
  rw [integral_map sums.aemeasurable (by fun_prop)]
  simp only [phase, integral_cos_stdGaussian_prod, integral_cos_stdGaussian, length]

/-- **The central limit theorem for a table.** Sum each row of independent signs, scale it to variance about `(3/5)²`,
and add Gaussian noise of variance `(4/5)²`. No test can tell the result from its mean plus standard Gaussian noise. -/
theorem central_limit : ∃ C : ℕ, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : (ι → ℝ) → ℝ), IsTest f →
    ∀ θ : ι × κ → ℝ, (∀ k, |θ k| ≤ 1) → ∀ a : ℝ, 0 ≤ a → a ^ 2 * Fintype.card κ = (3 / 5) ^ 2 →
      |((signs θ).ex fun ε => ∫ g, f (fun i => a * ∑ j, sgn (ε (i, j)) + 4 / 5 * g i) ∂stdGaussian ι)
        - ∫ g, f (fun i => a * ∑ j, θ (i, j) + g i) ∂stdGaussian ι| ≤ ∑ k, (4 * a ^ 2 * θ k ^ 2 + C * a ^ 3) := by
  classical
  obtain ⟨C, smooth⟩ := smoothed_taylor
  obtain ⟨C', large⟩ := exists_nat_ge (33 * (C * (5 / 4) ^ 3))
  refine ⟨C', fun ι κ _ _ f hf θ hθ a ha variance => ?_⟩
  let Φ (u : ι × κ → ℝ) := ∫ g, f (fun i => a * ∑ j, u (i, j) + 4 / 5 * g i) ∂stdGaussian ι
  have sums : Measurable fun (p : (ι × κ → ℝ) × (ι → ℝ)) i => a * ∑ j, p.1 (i, j) + 4 / 5 * p.2 i := by fun_prop
  have hΦ : IsTest Φ := IsTest.integral (hf.comp sums) _
  have gaussian : ∫ g, f (fun i => a * ∑ j, θ (i, j) + g i) ∂stdGaussian ι
      = ∫ y, Φ (fun k => θ k + y k) ∂stdGaussian (ι × κ) := by
    have shifted := hf.comp (g := fun (g : ι → ℝ) i => a * ∑ j, θ (i, j) + g i) (by fun_prop)
    conv_lhs => rw [← stdGaussian_map_blockSums (κ := κ) (a := a) (b := 4 / 5) (by linarith)]
    rw [integral_map sums.aemeasurable shifted.measurable.aestronglyMeasurable,
      integral_prod _ (shifted.comp sums).integrable]
    simp only [Φ, sum_add_distrib, mul_add, add_assoc]
  rw [gaussian]
  refine abs_ex_signs_sub_integral_le hΦ θ _ fun k u => ?_
  -- Changing the input `k` by `t` shifts one coordinate of the noise by `5/4 · a t`.
  obtain ⟨A₀, A₁, A₂, second, taylor⟩ :=
    smooth ι _ (hf.comp (g := fun (g : ι → ℝ) i => a * ∑ j, update u k 0 (i, j) + 4 / 5 * g i) (by fun_prop)) k.1
  have row (t : ℝ) (i : ι) : ∑ j, update u k t (i, j) = ∑ j, update u k 0 (i, j) + if i = k.1 then t else 0 := by
    have split (l : ι × κ) : update u k t l = update u k 0 l + if l = k then t else 0 := by
      by_cases h : l = k <;> simp [h]
    by_cases h : i = k.1 <;> simp [split, sum_add_distrib, Prod.ext_iff, h]
  refine (abs_ex_sign_sub_integral_le (φ := fun t => Φ (update u k t)) (A₀ := A₀) (A₁ := A₁ * (5 / 4 * a))
    (A₂ := A₂ * (5 / 4 * a) ^ 2) (C₂ := 4 * a ^ 2) (C₃ := C * (5 / 4 * a) ^ 3)
    (hΦ.comp (measurable_const.update measurable_id)) (hθ k) ?_ fun t => ?_).trans ?_
  · rw [abs_mul, abs_sq]
    linarith [mul_le_mul_of_nonneg_right second (sq_nonneg a), sq_nonneg a]
  · have taylor := taylor (5 / 4 * a * t)
    rw [abs_mul _ t, abs_of_nonneg (show 0 ≤ 5 / 4 * a by positivity), mul_pow _ |t|, ← mul_assoc C] at taylor
    refine le_of_eq_of_le
      (congrArg _ (congrArg₂ _ (integral_congr fun g => congrArg f (funext fun i => ?_)) (by ring))) taylor
    simp only [row t, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  · linarith [mul_le_mul_of_nonneg_right large (pow_nonneg ha 3)]

end CliqueToHypergraph.Pca
