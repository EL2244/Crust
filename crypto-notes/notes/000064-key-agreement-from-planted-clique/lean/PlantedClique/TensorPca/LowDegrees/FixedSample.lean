import PlantedClique.TensorPca.Tests
import Shared.Probability.Concentration.Hoeffding

/-!
# Estimating a test without coins

The value of a test is a mean over its coins, and the solver of Lemma 14.9 has to compare that value with a threshold.
By Adleman's argument it needs no coins for this: some fixed sample of the test's circuits estimates the value on all
inputs at once.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Complexity Finset

/-- With `8 Z³` samples, Hoeffding's bound for an error of `1 / Z` survives a union bound over `2 ^ Z` inputs. -/
private theorem union_bound_lt_one {ℓ Z : ℕ} (pos : 0 < Z) (few : ℓ ≤ Z) :
    2 ^ ℓ * (2 * Real.exp (-(2 * (8 * Z ^ 3 : ℕ) * (1 / Z) ^ 2 / (1 - -1) ^ 2))) < 1 := by
  have exponent : 2 * (8 * Z ^ 3 : ℕ) * (1 / Z : ℝ) ^ 2 / (1 - -1) ^ 2 = (4 * Z : ℕ) * 1 := by
    push_cast; field_simp; ring
  rw [exponent, Real.exp_neg, Real.exp_nat_mul, ← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]
  calc (2 : ℝ) ^ (ℓ + 1) < 2 ^ (4 * Z) := pow_lt_pow_right₀ one_lt_two (by omega)
    _ ≤ Real.exp 1 ^ (4 * Z) := by grw [Real.exp_one_gt_two.le]

/-- A test on signs is everywhere within `1 / Z` of an easy function. -/
theorem exists_estimate_on_signs : ∃ K : ℕ, ∀ (J : Type) [Fintype J] (Z : ℕ) (f : (J → Bool) → ℝ), 2 ≤ Z →
    Fintype.card J ≤ Z → Tossable Z f → ∃ g, EasyReal (Z ^ K) g ∧ ∀ y, |g y - f y| ≤ 1 / Z := by
  classical
  apply Exists.intro
  intro J _ Z f hZ few test
  obtain ⟨C, small, tosses⟩ := test.toss
  obtain ⟨sample, mem, close⟩ := C.exists_sample_forall_abs_lt (ι := Fin (8 * Z ^ 3)) (ε := 1 / Z) univ
    (fun y c => sgn (c y)) (fun y _ c => abs_le.1 (abs_sgn (c y)).le) (by positivity)
    (by simpa using union_bound_lt_one (by omega) few)
  refine ⟨fun y => (∑ i, sgn (sample i y)) / Fintype.card (Fin (8 * Z ^ 3)), ?_, fun y => ?_⟩
  · easy [fun i => small _ (mem i)]
  · rw [← test.ex_sgn y]
    simpa only [tosses, Law.ex_map] using (close y (mem_univ y)).le

/-- The same for a test on real inputs, which are affine functions of their digits. -/
theorem RealTest.exists_estimate (C : ℕ) : ∃ K : ℕ, ∀ (I : Type) [Fintype I] (W Z : ℕ) (F : (I → ℝ) → ℝ), 2 ≤ Z →
    Fintype.card I ≤ Z → W ≤ Z → RealTest Z C F →
      ∃ g : (I → Numeral W) → ℝ, EasyReal (Z ^ K) g ∧ ∀ w, |g w - F fun i => value (w i)| ≤ 1 / Z := by
  obtain ⟨K, estimate⟩ := exists_estimate_on_signs
  apply Exists.intro
  intro I _ W Z F hZ few hW test
  -- Each input has a sign bit and `2 W` digits, and `number` puts it together from them.
  let Place := I × Option (Fin (2 * W))
  let number (s : Place → ℝ) (i : I) : ℝ :=
    ∑ d, (1 + s (i, some d)) / 2 * (2 ^ d.val / 2 ^ W) - (1 + s (i, none)) / 2 * 2 ^ W
  have bit (b : Bool) (c : ℝ) : (1 + sgn b) / 2 * c = if b then c else 0 := by cases b <;> norm_num
  obtain ⟨g, easy, close⟩ := estimate Place (Z + Fintype.card Place + (Z + Fintype.card Place + 2) ^ C) _
    (by omega) (by omega) ((test.tossable _ number (by unfold number; fun_prop)).mono (Nat.le_add_left _ _))
  refine ⟨fun w => g fun q => q.2.elim (w q.1).1 (w q.1).2, ?_, fun w => ?_⟩
  · refine (easy.rewire (.pi fun q => .elim q.2 (by fun_prop) (by fun_prop))).mono ?_
    unfold Place
    poly_size
  · have close := (close fun q => q.2.elim (w q.1).1 (w q.1).2).trans
      (one_div_le_one_div_of_le (a := (Z : ℝ)) (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (by omega)))
    simpa only [number, bit, Option.elim, value] using close

end PlantedClique.Pca
