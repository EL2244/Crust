import Shared.Probability.Fourier.Bias
import TestableCodes.Walk.Degree

/-!
# A noise operator from the test (equation 8.2)

The noise `𝒟_ρ` is the sum of a Poisson number of random buckets. Its eigenvalue on a syndrome is `ρ` to the power of
the mean number of odd buckets. So a single error has the eigenvalue `ρ`, and because the hash counts errors, all the
large eigenvalues arise from a few errors.

Our laws have finite support, so we do not draw the Poisson number. We use an equivalent description of the sum, with
one independent coin for each check.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Matrix Module Real

/-! ## Poisson sums -/

section
variable {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]

/-- The sum of a Poisson number of independent vectors. In such a sum, each `c` occurs an independent Poisson number of
times, say `mean c` on average. All that matters is whether that number is odd, which has the probability
`(1 - exp (-2 * mean c)) / 2`. -/
def poissonSum (mean : V → ℝ) : Law V :=
  (Law.pi fun c => bernoulliBit ((1 - exp (-2 * mean c)) / 2)).map fun odd => ∑ c, odd c • c

/-- The eigenvalue decays exponentially in the mean number of summands that violate `w`. -/
theorem eigenvalue_poissonSum {mean : V → ℝ} (nonneg : ∀ c, 0 ≤ mean c) (w : Dual F₂ V) :
    eigenvalue (poissonSum mean) w = exp (-2 * ∑ c, mean c * if w c = 1 then 1 else 0) := by
  simp only [eigenvalue, poissonSum, Law.ex_map, map_sum, map_smul, smul_eq_mul]
  rw [piling_up _ univ fun c (odd : F₂) => odd * w c, mul_sum, exp_sum]
  refine prod_congr rfl fun c _ => ?_
  have le_one : exp (-2 * mean c) ≤ 1 := exp_le_one_iff.2 (by linarith [nonneg c])
  split_ifs with violated
  · simp only [violated, mul_one]
    rw [ex_bernoulliBit_bitSign (by linarith) (by linarith [exp_pos (-2 * mean c)])]
    ring
  · simp [not_not.1 (mt F₂.ne_zero_iff.1 violated)]

end

/-! ## The noise -/

variable {K n d : ℕ} {γ ρ : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)}

/-- **The noise `𝒟_ρ`** is the sum of a Poisson number, with mean `2 ^ (K - 1) ln (1 / ρ)`, of random buckets. -/
def noise (V : LinearCode F₂ (Position n)) (Φ : Law (Hash K n)) (ρ : ℝ) : Law V :=
  letI := Fintype.ofFinite V
  poissonSum fun c => 2 ^ K / 2 * -log ρ * (randomBucket Φ).mass c.1

/-- A translation permutes the buckets. -/
theorem oddBuckets_translate (φ : Hash K n) (t : Position n) (x : Word n) :
    oddBuckets φ (translate t x) = oddBuckets φ x := by
  have moved (y) : translate (-t) (bucket φ y) = bucket φ (y - φ *ᵥ t) := funext fun z => by
    simp only [translate_apply, bucket, sub_neg_eq_add, mulVec_add, eq_sub_iff_add_eq]
  exact card_equiv (Equiv.subRight (φ *ᵥ t)) fun y => by simp only [dotProduct_translate, moved]; simp

/-- The distance `d` can be chosen so that `ρ ^ d` is as small as we like. -/
theorem exists_pow_le {ε : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hε : 0 < ε) : ∃ d ≥ 1, ρ ^ d ≤ ε := by
  obtain ⟨d, small⟩ := exists_pow_lt_of_lt_one hε hρ₁
  exact ⟨d + 1, by omega, (pow_le_pow_of_le_one hρ₀ hρ₁.le d.le_succ).trans small.le⟩

variable (h : CountsErrors V Φ d γ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
include h hρ₀ hρ₁

/-- **Equation (8.2).** The eigenvalue of a word is `ρ` to the power of its mean number of odd buckets. -/
theorem eigenvalue_noise_syndrome (x : Word n) : eigenvalue (noise V Φ ρ) (syndrome V x) = ρ ^ meanOddBuckets Φ x := by
  let _ := Fintype.ofFinite V
  have nonneg (c : V) : 0 ≤ 2 ^ K / 2 * -log ρ * (randomBucket Φ).mass c.1 :=
    mul_nonneg (mul_nonneg (by positivity) (neg_nonneg.2 (log_nonpos hρ₀.le hρ₁))) (Law.mass_nonneg _ _)
  have checks : (randomBucket Φ).support ⊆ univ.map ⟨((↑) : V → _), Subtype.val_injective⟩ := fun c hc =>
    mem_map.2 ⟨⟨c, h.mem_of_mem_support hc⟩, mem_univ _, rfl⟩
  have violated : (∑ c : V, (randomBucket Φ).mass c.1 * if syndrome V x c = 1 then 1 else 0) =
      meanOddBuckets Φ x / 2 ^ K := by
    rw [← pr_randomBucket_violated, Law.pr_eq, Law.ex_eq_sum_of_subset _ checks, sum_map]
    rfl
  rw [noise, eigenvalue_poissonSum nonneg, rpow_def_of_pos hρ₀]
  simp only [mul_assoc, ← mul_sum, violated]
  exact congrArg exp (by field_simp)

theorem eigenvalue_noise (w : Dual F₂ V) : eigenvalue (noise V Φ ρ) w = ρ ^ meanOddBuckets Φ (errors w) := by
  rw [← eigenvalue_noise_syndrome h hρ₀ hρ₁, syndrome_errors]

/-- A single error has the eigenvalue `ρ`. -/
theorem eigenvalue_noise_single (z : Position n) : eigenvalue (noise V Φ ρ) (syndrome V (Pi.single z 1)) = ρ := by
  rw [eigenvalue_noise_syndrome h hρ₀ hρ₁, meanOddBuckets_single, rpow_one]

/-- A syndrome that needs more than `d` errors has an eigenvalue of at most `ρ ^ (d / 2)`. -/
theorem eigenvalue_noise_sq_le (hγ : γ ≤ 1 / 2) {w : Dual F₂ V} (high : d < degree w) :
    eigenvalue (noise V Φ ρ) w ^ 2 ≤ ρ ^ d := by
  have many : _ ≤ meanOddBuckets Φ (errors w) := h.many_odd (errors w)
  rw [distanceTo_errors, min_eq_right high.le] at many
  rw [eigenvalue_noise h hρ₀ hρ₁, sq, ← rpow_add hρ₀, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge hρ₀ hρ₁ (by linarith [mul_le_mul_of_nonneg_right hγ (d.cast_nonneg (α := ℝ))])

/-- The noise flips each position as often as the noise on the cube does. -/
theorem pr_noise_flips (z : Position n) : ((noise V Φ ρ).pr fun c => c.1 z = 1) = (1 - ρ) / 2 := by
  have single := eigenvalue_noise_single h hρ₀ hρ₁ z
  simp only [eigenvalue, syndrome_apply, dotProduct_single, mul_one, Law.ex_bitSign] at single
  linarith

/-- The noise is invariant under translations, because its eigenvalues are. -/
theorem noise_translate (t : Position n) :
    ((noise V Φ ρ).map fun c => translate t c.1) = (noise V Φ ρ).map fun c => c.1 := by
  refine Law.ext_bias fun x => ?_
  have same : eigenvalue (noise V Φ ρ) (syndrome V (translate (-t) x)) = eigenvalue (noise V Φ ρ) (syndrome V x) := by
    simp only [eigenvalue_noise_syndrome h hρ₀ hρ₁, meanOddBuckets, oddBuckets_translate]
  simp only [Law.bias_map, dotProduct_translate]
  simpa only [eigenvalue, syndrome_apply, dotProduct_comm] using same

end TestableCodes.Walk
