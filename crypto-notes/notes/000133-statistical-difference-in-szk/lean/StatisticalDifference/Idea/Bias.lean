import StatisticalDifference.Definitions
import StatisticalDifference.Idea.Series
import Shared.Cryptography.ZeroKnowledge.Guessing
import Shared.Probability.Concentration.Martingale
import Shared.Probability.Entropy.Mixtures
import Shared.Probability.Fourier.Cube

/-!
# Distance and information are both averages (Section 2.2)

A sample tilts the odds on the secret bit by some amount `θ`. The distance is the average of `|θ|` (`statDist_eq_ex_abs`), and the
 information at the noise level `ρ` is the average of `φ (ρ θ)` (`information_eq_ex_φ`).
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- The bit whose probability of being 0 exceeds its probability of being 1 by `x`. -/
def biasedBit (x : ℝ) : Law F2 := bernoulliBit ((1 - x) / 2)

theorem ex_biasedBit {x : ℝ} (h : |x| ≤ 1) (f : F2 → ℝ) : (biasedBit x).ex f = (f 0 + f 1) / 2 + x * ((f 0 - f 1) / 2) := by
  rw [biasedBit, ex_bernoulliBit (by linarith [(abs_le.1 h).2]) (by linarith [(abs_le.1 h).1])]
  ring

theorem entropy_biasedBit {x : ℝ} (h : |x| ≤ 1) : (biasedBit x).entropy = 1 - φ x := by
  rw [biasedBit, Law.entropy_bernoulliBit (by linarith [(abs_le.1 h).2]) (by linarith [(abs_le.1 h).1]), ← φ_neg, φ,
    sub_sub_cancel, sub_eq_add_neg]

theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 :=
  (abs_mul x y).trans_le (mul_le_one₀ hx (abs_nonneg y) hy)

/-! ## Showing a bit next to a sample -/

section
variable {Ω Y : Type} (μ : Law Ω) (S : Ω → Y) {b : Ω → ℝ}

/-- Draw `ω`, and output a bit of bias `b ω` together with `S ω`. -/
def withBit (b : Ω → ℝ) : Law (F2 × Y) := μ.bind fun ω => (biasedBit (b ω)).map (·, S ω)

/-- Biases average. -/
theorem bind_biasedBit (h : ∀ ω, |b ω| ≤ 1) : (μ.bind fun ω => biasedBit (b ω)) = biasedBit (μ.ex b) := by
  ext f
  simp only [Law.ex_bind, ex_biasedBit (h _), ex_biasedBit (μ.abs_ex_le_const h), Law.ex_add, Law.ex_const, Law.ex_mul_const]

/-- The chain rule: the bit adds one bit of entropy, less `φ` of its bias given `S`. -/
theorem entropy_withBit (h : ∀ ω, |b ω| ≤ 1) :
    (withBit μ S b).entropy = (μ.map S).entropy + 1 - μ.ex fun ω => φ (μ.condEx b S ω) := by
  have sampleFirst : (withBit μ S b).map Prod.swap =
      (μ.map S).bind fun s => ((μ.cond (S · = s)).bind fun ω => biasedBit (b ω)).map (s, ·) :=
    Law.ext' fun f => (μ.ex_ex_cond S fun s ω => (biasedBit (b ω)).ex fun v => f (s, v)).symm
  rw [← Law.entropy_map_of_injective _ Prod.swap_injective, sampleFirst, Law.entropy_bind_pair]
  simp only [bind_biasedBit _ h, entropy_biasedBit (Law.abs_ex_le_const _ h), Law.ex_map, Law.ex_sub, Law.ex_const, Law.condEx]
  ring

/-- Equation (3.1): the average of `φ` of a conditional bias is a difference of two entropies. -/
theorem ex_φ_condEx (h : ∀ ω, |b ω| ≤ 1) :
    (μ.ex fun ω => φ (μ.condEx b S ω)) = (withBit μ S fun _ => 0).entropy - (withBit μ S b).entropy := by
  rw [entropy_withBit μ S h, entropy_withBit μ S fun _ => by simp]
  simp [Law.condEx]

end

/-! ## The bias of the secret bit -/

variable {Y : Type} (P : F2 → Law Y) {ρ : ℝ}

/-- The distribution of `θ`: a fair bit `B` selects a distribution, and `θ` is the bias of `B` given a sample of it. -/
def bias : Law ℝ := (labelledSample P).map ((labelledSample P).condEx (fun ω => bitSign ω.1) Prod.snd)

theorem abs_le_one_of_mem_bias {θ : ℝ} (h : θ ∈ (bias P).support) : |θ| ≤ 1 := by
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 h
  exact Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le

theorem ex_labelledSample (f : F2 × Y → ℝ) :
    (labelledSample P).ex f = (((P 0).ex fun y => f (0, y)) + (P 1).ex fun y => f (1, y)) / 2 :=
  ex_unif_F2 fun b => (P b).ex fun y => f (b, y)

/-- Bayes' rule for the bias at the sample `y`. -/
theorem pr_mul_bias (y : Y) : ((labelledSample P).pr (·.2 = y) * ((labelledSample P).cond (·.2 = y)).ex fun ω => bitSign ω.1) =
    ((P 0).mass y - (P 1).mass y) / 2 := by
  classical
  rw [Law.pr_mul_ex_cond, ex_labelledSample]
  simp only [Law.ex_ite, bitSign_zero, bitSign_one, Law.mass_def]
  ring

/-- Equation (2.1): the distance is the average of `|θ|`. -/
theorem statDist_eq_ex_abs : statDist (P 0) (P 1) = (bias P).ex fun θ => |θ| := by
  classical
  have occurs (b : F2) : (P b).support ⊆ ((labelledSample P).map Prod.snd).support := fun y hy =>
    Law.mem_support_bind (μ := unif F2) (f := P) |>.2 ⟨b, by simp, hy⟩
  rw [statDist_eq_half_sum_of_subset (occurs 0) (occurs 1), Finset.sum_div]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (Law.ex_eq_sum_support ((labelledSample P).map Prod.snd)
    fun y => |((labelledSample P).cond (·.2 = y)).ex fun ω => bitSign ω.1|).symm
  rw [← abs_of_nonneg (Law.mass_nonneg ((labelledSample P).map Prod.snd) y), ← abs_mul, Law.mass_map, pr_mul_bias, abs_div,
    abs_two]

theorem noisySample_eq (ρ : ℝ) :
    noisySample P ρ = (labelledSample P).bind fun ω => (biasedBit ρ).map fun flip => (ω.1 + flip, ω.2) := rfl

theorem noisySample_eq_withBit (h : |ρ| ≤ 1) :
    noisySample P ρ = withBit (labelledSample P) Prod.snd fun ω => ρ * bitSign ω.1 := by
  refine (noisySample_eq P ρ).trans (Law.bind_congr _ fun ⟨b, y⟩ => Law.ext' fun f => ?_)
  rw [Law.ex_map, Law.ex_map, ex_biasedBit h, ex_biasedBit (abs_mul_le_one h (abs_bitSign _).le)]
  obtain rfl | rfl := (by decide : ∀ b : F2, b = 0 ∨ b = 1) b <;>
    simp only [zero_add, add_zero, show (1 + 1 : F2) = 0 from rfl, bitSign_zero, bitSign_one] <;> ring

theorem entropy_noisySample (h : |ρ| ≤ 1) :
    (noisySample P ρ).entropy = ((labelledSample P).map Prod.snd).entropy + 1 - (bias P).ex fun θ => φ (ρ * θ) := by
  rw [noisySample_eq_withBit P h, entropy_withBit _ _ fun _ => abs_mul_le_one h (abs_bitSign _).le]
  simp only [bias, Law.ex_map, Law.condEx, Law.ex_const_mul]

/-- The mutual information `I_λ` is the average of `φ (λ θ)`. -/
theorem information_eq_ex_φ (h : |ρ| ≤ 1) : information P ρ = (bias P).ex fun θ => φ (ρ * θ) := by
  have fair : (noisySample P ρ).map Prod.fst = biasedBit 0 := by
    rw [noisySample_eq_withBit P h]
    refine (bind_biasedBit (labelledSample P) fun ω => abs_mul_le_one h (abs_bitSign ω.1).le).trans ?_
    simp [ex_labelledSample]
  have sample : (noisySample P ρ).map Prod.snd = (labelledSample P).map Prod.snd := by
    ext f
    simp [noisySample_eq]
  rw [information, Law.mutualInfo, Law.condEntropy, fair, sample, Law.map_id, entropy_noisySample P h,
    entropy_biasedBit (by simp), φ_zero]
  ring

/-- It is an entropy difference: `I_λ = H(Z_0) - H(Z_λ)`. -/
theorem information_eq_sub (h : |ρ| ≤ 1) : information P ρ = (noisySample P 0).entropy - (noisySample P ρ).entropy := by
  rw [information_eq_ex_φ P h, entropy_noisySample P h, entropy_noisySample P (by simp)]
  simp

/-- An inequality between two functions on `[-1, 1]` holds on average. -/
theorem ex_bias_le {f g : ℝ → ℝ} (h : ∀ x, |x| ≤ 1 → f x ≤ g x) : (bias P).ex f ≤ (bias P).ex g :=
  Law.ex_mono_support _ fun θ mem => h θ (abs_le_one_of_mem_bias P mem)

/-- A V-shaped function of `θ` averages to the same function of the distance. -/
theorem ex_bias_line (a b : ℝ) : ((bias P).ex fun θ => a * |θ| + b) = a * statDist (P 0) (P 1) + b := by
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const, statDist_eq_ex_abs]

end StatisticalDifference
