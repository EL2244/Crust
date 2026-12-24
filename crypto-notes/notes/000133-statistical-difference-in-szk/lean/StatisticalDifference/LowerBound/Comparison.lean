import StatisticalDifference.Idea.Bias
import StatisticalDifference.LowerBound.Moments

/-!
# Moments control entropy (Lemma 7.5)

A number `x` is drawn, and then many signs with mean `x`. An experiment that looks at only one of the signs has output
probabilities that are affine functions of them. The expected entropy of its output then depends on `x` only through the
moments.

The paper writes `U ln U` as a Laplace integral. Here we write `U = u (1 + W)` and note that the part of `U ln U` that is
even in `W` is `u ln u + u φ(W) ln 2`. The series of `φ` has positive coefficients that add up to 1, so it turns close moments
into close averages, with a better constant.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Finset Real

variable {ι : Type} [Fintype ι] {μ ν : Law ℝ} {ε : ℝ}

/-- Draw `x` from `μ`, and then independent bits of bias `x`. -/
def signsOf (μ : Law ℝ) (ι : Type) [Fintype ι] : Law (ι → F2) := μ.bind fun x => (biasedBit x).iid ι

/-- A linear form in the signs of the bits `ξ`. -/
def signSum (w : ι → ℝ) (ξ : ι → F2) : ℝ := ∑ i, w i * bitSign (ξ i)

theorem abs_signSum_le (w : ι → ℝ) (ξ : ι → F2) : |signSum w ξ| ≤ ∑ i, |w i| :=
  (abs_sum_le_sum_abs ..).trans_eq (by simp only [abs_mul, abs_bitSign, mul_one])

/-- The expected product of `k` distinct signs is the `k`th moment. -/
theorem IsSymmetricBias.ex_chi (h : IsSymmetricBias μ) (S : Finset ι) : (signsOf μ ι).ex (Cube.chi S) = μ.ex (· ^ #S) :=
  μ.ex_congr_support fun x hx => (Law.ex_pi_prod_finset (fun _ : ι => biasedBit x) S fun _ => bitSign).trans <| by
    simp [ex_biasedBit (h.bounded x hx)]

/-- A linear form in the signs is symmetric. -/
theorem IsSymmetricBias.ex_neg_signSum (h : IsSymmetricBias μ) (w : ι → ℝ) (f : ℝ → ℝ) :
    ((signsOf μ ι).ex fun ξ => f (-signSum w ξ)) = (signsOf μ ι).ex fun ξ => f (signSum w ξ) := by
  refine (μ.ex_congr_support fun x hx => ?_).trans (h.symmetric fun x => ((biasedBit x).iid ι).ex fun ξ => f (signSum w ξ))
  have flip : biasedBit (-x) = (biasedBit x).map (· + 1) := Law.ext' fun g => by
    rw [Law.ex_map, ex_biasedBit (h.bounded x hx), ex_biasedBit ((abs_neg x).trans_le (h.bounded x hx)), zero_add,
      show (1 + 1 : F2) = 0 from rfl]
    ring
  simp only [Law.iid, flip, Law.pi_map (fun _ : ι => biasedBit x) fun _ => (· + 1), Law.ex_map, signSum, bitSign_add,
    bitSign_one, mul_neg, mul_one, sum_neg_distrib]

namespace MomentsMatch
variable (h : MomentsMatch μ ν ε)
include h

/-- The moments of a linear form are close. The factor `Cube.chi S`, a product of signs, is there for the induction. -/
theorem pow_signSum (w : ι → ℝ) (k : ℕ) (S : Finset ι) :
    |((signsOf μ ι).ex fun ξ => signSum w ξ ^ k * Cube.chi S ξ) - (signsOf ν ι).ex fun ξ => signSum w ξ ^ k * Cube.chi S ξ| ≤
      (∑ i, |w i|) ^ k * ε := by
  classical
  induction k generalizing S with
  | zero => simpa only [pow_zero, one_mul, h.left.ex_chi, h.right.ex_chi] using h.close #S
  | succ k ih =>
    have expand (ξ : ι → F2) :
        signSum w ξ ^ (k + 1) * Cube.chi S ξ = ∑ i, w i * (signSum w ξ ^ k * Cube.chi (symmDiff {i} S) ξ) := by
      rw [pow_succ', mul_assoc]
      exact (sum_mul ..).trans (sum_congr rfl fun i _ => by rw [← Cube.chi_mul_chi, Cube.chi_singleton]; ring)
    simp only [expand, Law.ex_sum, Law.ex_const_mul, ← sum_sub_distrib, ← mul_sub]
    rw [pow_succ', mul_assoc, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun i _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)))

/-- So are its averages of `φ`. -/
theorem φ_signSum {w : ι → ℝ} (short : ∑ i, |w i| ≤ 1) :
    |((signsOf μ ι).ex fun ξ => φ (signSum w ξ)) - (signsOf ν ι).ex fun ξ => φ (signSum w ξ)| ≤ (∑ i, |w i|) * ε := by
  classical
  have series (σ : Law (ι → F2)) :
      HasSum (fun k => φCoeff k * σ.ex fun ξ => signSum w ξ ^ (2 * k)) (σ.ex fun ξ => φ (signSum w ξ)) := by
    simp only [← Law.ex_const_mul]
    simp only [Law.ex_eq_sum_mass]
    exact hasSum_sum fun ξ _ => (hasSum_φ ((abs_signSum_le w ξ).trans short)).mul_left _
  refine (((series _).sub (series _)).norm_le_of_bounded (hasSum_φCoeff.mul_right ((∑ i, |w i|) * ε)) fun k => ?_).trans_eq
    (one_mul _)
  rcases eq_or_ne k 0 with rfl | ne
  · simp
  have moment := h.pow_signSum w (2 * k) ∅
  simp only [Cube.chi_empty, mul_one] at moment
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (φCoeff_nonneg k)]
  exact mul_le_mul_of_nonneg_left (moment.trans (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (sum_nonneg fun _ _ => abs_nonneg _) short (by omega)) h.nonneg)) (φCoeff_nonneg k)

end MomentsMatch

/-- The even part of `-u ln u` around any point is a multiple of `φ`. -/
theorem negMulLog_even_part (u w : ℝ) :
    negMulLog (u * (1 + w)) + negMulLog (u * (1 + -w)) = 2 * negMulLog u - 2 * (log 2 * u) * φ w := by
  rw [negMulLog_mul, negMulLog_mul, φ_eq, ← sub_eq_add_neg]
  field

/-- **Lemma 7.5.** For a nonnegative affine function `U` of the signs, the averages of `-U ln U` are close. -/
theorem MomentsMatch.negMulLog_affine (h : MomentsMatch μ ν ε) {u : ℝ} {b : ι → ℝ} (nonneg : ∑ i, |b i| ≤ u) :
    |((signsOf μ ι).ex fun ξ => negMulLog (u + signSum b ξ)) - (signsOf ν ι).ex fun ξ => negMulLog (u + signSum b ξ)| ≤
      log 2 * ((∑ i, |b i|) * ε) := by
  have b0 : 0 ≤ ∑ i, |b i| := sum_nonneg fun _ _ => abs_nonneg _
  rcases (b0.trans nonneg).eq_or_lt with rfl | u0
  · have zero (ξ) : signSum b ξ = 0 := abs_nonpos_iff.1 ((abs_signSum_le b ξ).trans nonneg)
    simpa [zero] using mul_nonneg log_two_pos.le (mul_nonneg b0 h.nonneg)
  have norm : ∑ i, |b i / u| = (∑ i, |b i|) / u := by simp only [abs_div, abs_of_pos u0, sum_div]
  have average {μ : Law ℝ} (h : IsSymmetricBias μ) : ((signsOf μ ι).ex fun ξ => negMulLog (u + signSum b ξ)) =
      negMulLog u - log 2 * u * (signsOf μ ι).ex fun ξ => φ (signSum (b · / u) ξ) := by
    have factor (ξ) : u + signSum b ξ = u * (1 + signSum (b · / u) ξ) := by
      simp only [signSum, mul_add, mul_one, mul_sum, ← mul_assoc, mul_div_cancel₀ _ u0.ne']
    have both := (signsOf μ ι).ex_congr fun ξ => negMulLog_even_part u (signSum (b · / u) ξ)
    rw [Law.ex_add, Law.ex_sub, h.ex_neg_signSum _ fun w => negMulLog (u * (1 + w)), Law.ex_const, Law.ex_const_mul] at both
    simp only [factor]
    linarith
  rw [average h.left, average h.right, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_sub_comm, abs_of_pos (by positivity)]
  grw [h.φ_signSum (norm.trans_le ((div_le_one u0).2 nonneg)), norm]
  exact le_of_eq (by field)

/-- An experiment draws `ω`, looks at the sign at the place `first ω`, and outputs a value that depends on what it sees. Its
expected entropies differ by at most `ε` times the probability that the sign matters. -/
theorem MomentsMatch.entropy_of_one_sign (h : MomentsMatch μ ν ε) {Ω Y : Type} [Fintype Y] (ρ : Law Ω) (first : Ω → ι)
    (out : Ω → F2 → Y) :
    |((signsOf μ ι).ex fun ξ => (ρ.map fun ω => out ω (ξ (first ω))).entropy) -
      (signsOf ν ι).ex fun ξ => (ρ.map fun ω => out ω (ξ (first ω))).entropy| ≤ (ρ.pr fun ω => out ω 0 ≠ out ω 1) * ε := by
  classical
  let is (y : Y) (ω : Ω) (v : F2) : ℝ := if out ω v = y then 1 else 0
  let u (y : Y) := ρ.ex fun ω => (is y ω 0 + is y ω 1) / 2
  let slope (y : Y) (ω : Ω) := (is y ω 0 - is y ω 1) / 2
  let b (y : Y) (i : ι) := ρ.ex fun ω => if first ω = i then slope y ω else 0
  have affine (ξ : ι → F2) (y : Y) : (ρ.map fun ω => out ω (ξ (first ω))).mass y = u y + signSum (b y) ξ := by
    simp only [signSum, u, b, ← Law.ex_mul_const, ← Law.ex_sum, ← Law.ex_add, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine (ρ.pr_eq fun ω => out ω (ξ (first ω)) = y).trans (ρ.ex_congr fun ω => ?_)
    obtain e | e := (by decide : ∀ v : F2, v = 0 ∨ v = 1) (ξ (first ω)) <;>
      simp only [e, slope, is, bitSign_zero, bitSign_one] <;> ring
  have size (y : Y) : ∑ i, |b y i| ≤ ρ.ex fun ω => |slope y ω| :=
    (sum_le_sum fun i _ => ρ.abs_ex_le _).trans_eq (by simp [← Law.ex_sum, apply_ite (fun x : ℝ => |x|)])
  have dominated (y : Y) (ω : Ω) : |slope y ω| ≤ (is y ω 0 + is y ω 1) / 2 := by
    simp only [slope, is, abs_le]
    split_ifs <;> norm_num
  have total : ∑ y, (ρ.ex fun ω => |slope y ω|) ≤ ρ.pr fun ω => out ω 0 ≠ out ω 1 := by
    rw [← Law.ex_sum, Law.pr_eq]
    refine ρ.ex_mono fun ω => ?_
    by_cases same : out ω 0 = out ω 1
    · simp [slope, is, same]
    · exact (sum_le_sum fun y _ => dominated y ω).trans (by simp [is, ← sum_div, sum_add_distrib, same])
  have entropy (σ : Law Y) : σ.entropy = (∑ y, negMulLog (σ.mass y)) / log 2 := by
    simp [Law.entropy_eq_sum, negMulLog, logb, neg_div, sum_div, mul_div_assoc]
  simp only [entropy, affine, Law.ex_div_const, Law.ex_sum]
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos log_two_pos, div_le_iff₀' log_two_pos]
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ =>
    h.negMulLog_affine (u := u y) (b := b y) ((size y).trans (ρ.ex_mono (dominated y))))).trans ?_
  rw [← mul_sum, ← sum_mul, mul_le_mul_iff_right₀ log_two_pos]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum fun y _ => size y).trans total) h.nonneg

end StatisticalDifference.LowerBound
