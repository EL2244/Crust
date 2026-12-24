import DecodingToLWE.Gaussians.IndependentSums
import DecodingToLWE.Gaussians.RandomizedRounding

/-! # Tails of discrete Gaussians (Lemma 11.3 (a))

The mean of exp (t e) is at most what it would be for a continuous Gaussian, and Markov's inequality does the rest. A residue
has no exponential, so for laws modulo q we bound the mean of every function that lies below such exponentials. -/

noncomputable section
namespace DecodingToLWE
open Classical Real
variable {q : ℕ} {σ v v' y : ℝ} {μ ν : Law (ZMod q)}

/-- An exponential factor only moves the centre of a Gaussian. -/
theorem hasSum_weight_mul_exp (hσ : 0 < σ) (t : ℝ) :
    HasSum (fun k : ℤ => gaussianWeight σ k * exp (t * k)) (exp (σ ^ 2 * t ^ 2 / 2) * theta σ (t * σ ^ 2)) :=
  ((hasSum_theta hσ _).mul_left _).congr_fun fun k => by
    simp only [gaussianWeight, ← exp_add]
    congr 1
    field_simp
    ring

theorem weighted_sum_le (hσ : 0 < σ) {f : ℤ → ℝ} {x t A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (sum : HasSum (fun k : ℤ => gaussianWeight σ k * f k) x) (hf : ∀ k : ℤ, f k ≤ A * exp (t * k) + B * exp (-t * k)) :
    x ≤ theta σ 0 * ((A + B) * exp (σ ^ 2 * t ^ 2 / 2)) := by
  refine (hasSum_le (fun k => ?_) sum
    (((hasSum_weight_mul_exp hσ t).mul_left A).add ((hasSum_weight_mul_exp hσ (-t)).mul_left B))).trans ?_
  · linarith [mul_le_mul_of_nonneg_left (hf k) (gaussianWeight_pos σ k).le]
  · grw [neg_sq, theta_le hσ (t * σ ^ 2), theta_le hσ (-t * σ ^ 2)]
    linarith

/-- The two exponentials that give the best bound for the event |z| ≥ y. -/
theorem exists_exponentials (hv : 0 < v) (hy : 0 ≤ y) : ∃ t A : ℝ, 0 ≤ A ∧
    (A + A) * exp (v * t ^ 2 / 2) = 2 * exp (-y ^ 2 / (2 * v)) ∧
    ∀ z : ℝ, y ≤ |z| → 1 ≤ A * exp (t * z) + A * exp (-t * z) := by
  have t0 : 0 ≤ y / v := by positivity
  refine ⟨y / v, exp (-(y / v * y)), (exp_pos _).le, ?_, fun z hz => ?_⟩
  · rw [← two_mul, mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  · rw [← exp_add, ← exp_add]
    rcases le_abs.1 hz with h | h <;> have := mul_le_mul_of_nonneg_left h t0
    · exact (one_le_exp (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · exact (one_le_exp (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)

/-- A law modulo `q` is as concentrated around zero as a Gaussian of variance `v`. -/
def SubGaussian (μ : Law (ZMod q)) (v : ℝ) : Prop :=
  ∀ (f : ZMod q → ℝ) (t A B : ℝ), 0 ≤ A → 0 ≤ B → (∀ z : ℤ, f z ≤ A * exp (t * z) + B * exp (-t * z)) →
    μ.ex f ≤ (A + B) * exp (v * t ^ 2 / 2)

theorem subGaussian_discreteGaussianMod [NeZero q] (hσ : 0 < σ) : SubGaussian (discreteGaussianMod q σ) (σ ^ 2) :=
  fun f _ _ _ hA hB hf => le_of_mul_le_mul_left
    (weighted_sum_le hσ hA hB (by simpa only [sub_zero, roundMod_zero] using hasSum_roundMod hσ 0 f) hf) (theta_pos hσ 0)

namespace SubGaussian

theorem mono (h : SubGaussian μ v) (le : v ≤ v') : SubGaussian μ v' := fun f t A B hA hB hf =>
  (h f t A B hA hB hf).trans (by gcongr)

theorem neg (h : SubGaussian μ v) : SubGaussian (μ.map (-·)) v := fun f t A B hA hB hf => by
  rw [add_comm]
  refine h (fun x => f (-x)) t B A hB hA fun z => ?_
  have := hf (-z)
  simp only [Int.cast_neg, mul_neg, neg_mul, neg_neg] at this ⊢
  linarith

/-- The variances of independent summands add up. -/
theorem add (hμ : SubGaussian μ v) (hν : SubGaussian ν v') : SubGaussian (μ.bind fun x => ν.map (x + ·)) (v + v') := by
  intro f t A B hA hB hf
  refine (hμ (fun x => ν.ex fun y => f (x + y)) t (A * exp (v' * t ^ 2 / 2)) (B * exp (v' * t ^ 2 / 2)) (by positivity)
    (by positivity) fun x => ?_).trans_eq (by rw [add_mul v, add_div, exp_add]; ring)
  refine (hν _ t (A * exp (t * x)) (B * exp (-t * x)) (by positivity) (by positivity) fun y => ?_).trans_eq (by ring)
  simpa only [Int.cast_add, mul_add, exp_add, mul_assoc] using hf (x + y)

theorem sub (hμ : SubGaussian μ v) (hν : SubGaussian ν v') : SubGaussian (μ.bind fun x => ν.map (x - ·)) (v + v') := by
  simpa only [Law.map_map, ← sub_eq_add_neg] using hμ.add hν.neg

theorem sum {ι : Type} [Finite ι] (h : SubGaussian μ v) (S : Finset ι) :
    SubGaussian ((μ.iid ι).map fun e => ∑ j ∈ S, e j) (S.card * v) := by
  show SubGaussian (sumOver S fun _ => μ) _
  induction S using Finset.induction_on with
  | empty => exact fun f t A B _ _ hf => by simpa using hf 0
  | insert j S hj ih =>
    rw [sumOver_insert hj, Finset.card_insert_of_notMem hj]
    exact (h.add ih).mono (by push_cast; linarith)

/-- **Lemma 11.3 (a).** The residue almost always has a small representative. -/
theorem tail (h : SubGaussian μ v) (hv : 0 < v) (hy : 0 ≤ y) :
    μ.pr (fun x => ∀ z : ℤ, (z : ZMod q) = x → y ≤ |(z : ℝ)|) ≤ 2 * exp (-y ^ 2 / (2 * v)) := by
  obtain ⟨t, A, hA, value, above⟩ := exists_exponentials hv hy
  refine (h _ t A A hA hA fun z => ?_).trans_eq value
  split
  · next far => exact above _ (far z rfl)
  · positivity

end SubGaussian
end DecodingToLWE
