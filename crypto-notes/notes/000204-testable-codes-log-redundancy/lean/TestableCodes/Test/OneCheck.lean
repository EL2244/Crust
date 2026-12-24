import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb
import Shared.Probability.Fourier.Bias
import TestableCodes.Test.Buckets

/-!
# Testing with a single parity check (Theorem 7.2)

We add the random buckets together instead of evaluating them separately. A word violates the sum if it violates an odd
number of them, and for a rare event that is nearly as likely as violating one. The number of buckets is odd, so that a
word cannot escape by violating almost all of them. Replacing the sum by zero with a suitable probability makes the
check read each position with probability exactly `2 ^ -κ`.
-/

noncomputable section

namespace TestableCodes
open Finset

variable {K n m d κ : ℕ} {γ ε θ p p' : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)}

/-! ## Sums of independent bits -/

/-- The probability that a sum of `m` independent bits of mean `p` is odd. The paper calls it `F (p)`. -/
def oddSum (m : ℕ) (p : ℝ) : ℝ := (1 - (1 - 2 * p) ^ m) / 2

/-- For an odd number of bits, this probability increases all the way to `p = 1`. -/
theorem oddSum_mono (odd : Odd m) (le : p ≤ p') : oddSum m p ≤ oddSum m p' := by
  have power : (1 - 2 * p') ^ m ≤ (1 - 2 * p) ^ m := odd.strictMono_pow.monotone (by linarith)
  rw [oddSum, oddSum]
  linarith

/-- The union bound. -/
theorem oddSum_le (hp : p ≤ 1) : oddSum m p ≤ m * p := by
  rw [oddSum]
  linarith [Real.one_sub_mul_le_one_sub_pow (x := 2 * p) (by linarith) m]

/-- The union bound is nearly tight if `m p` is small. -/
theorem le_oddSum (pos : 0 < m) (hp : 0 ≤ p) (rare : m * p ≤ ε) (hε : ε ≤ 1 / 2) : (1 - ε) * (m * p) ≤ oddSum m p := by
  have single : p ≤ m * p := le_mul_of_one_le_left hp (Nat.one_le_cast.2 pos)
  have power := calc (1 - 2 * p) ^ m
    _ ≤ Real.exp (-(m * (2 * p))) := Real.one_sub_pow_le_exp_neg_mul (by linarith) m
    _ ≤ 1 + -(m * (2 * p)) + (-(m * (2 * p))) ^ 2 / 2 := Real.exp_le_quadratic_of_nonpos (by linarith)
  rw [oddSum]
  linarith [mul_le_mul_of_nonneg_right rare (hp.trans single)]

/-- **Adding up rare bits keeps the ratio of their means.** If `p'` is nearly `Δ` times `p`, or more, then so it is with
the two sums. -/
theorem mul_oddSum_le {Δ : ℝ} (odd : Odd m) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hΔ : 0 ≤ Δ)
    (rare : Δ * (m * p) ≤ ε / 2) (ratio : (1 - ε / 2) * Δ * p ≤ p') : (1 - ε) * Δ * oddSum m p ≤ oddSum m p' := by
  have loss : 0 ≤ 1 - ε / 2 := by linarith
  have rarer : m * ((1 - ε / 2) * Δ * p) ≤ ε / 2 := by linarith [show 0 ≤ ε * (Δ * (m * p)) by positivity]
  calc (1 - ε) * Δ * oddSum m p
    _ ≤ (1 - ε) * Δ * (m * p) := mul_le_mul_of_nonneg_left (oddSum_le hp₁) (mul_nonneg (sub_nonneg.2 hε₁) hΔ)
    _ ≤ (1 - ε / 2) ^ 2 * Δ * (m * p) := by gcongr; linarith [sq_nonneg ε]
    _ = (1 - ε / 2) * (m * ((1 - ε / 2) * Δ * p)) := by ring
    _ ≤ oddSum m ((1 - ε / 2) * Δ * p) := le_oddSum odd.pos (by positivity) rarer (by linarith)
    _ ≤ oddSum m p' := oddSum_mono odd ratio

/-! ## The check -/

/-- With probability `θ` the sum of `m` independent random buckets, and otherwise zero. -/
def sumOfBuckets (Φ : Law (Hash K n)) (m : ℕ) (θ : ℝ) : Law (Word n) :=
  (coin θ).bind fun heads => if heads then ((randomBucket Φ).iid (Fin m)).map fun c => ∑ j, c j else .pure 0

theorem pr_sumOfBuckets_violated (hθ : θ ∈ Set.Icc 0 1) (x : Word n) :
    ((sumOfBuckets Φ m θ).pr fun c => c ⬝ᵥ x = 1) = θ * oddSum m ((randomBucket Φ).pr fun c => c ⬝ᵥ x = 1) := by
  simp [sumOfBuckets, ex_coin hθ.1 hθ.2, Law.pr_pure, sum_dotProduct, oddSum,
    piling_up_pr (fun _ : Fin m => randomBucket Φ) univ fun _ c => c ⬝ᵥ x]

theorem pr_sumOfBuckets_reads (hθ : θ ∈ Set.Icc 0 1) (z : Position n) :
    ((sumOfBuckets Φ m θ).pr fun c => c z = 1) = θ * oddSum m (1 / 2 ^ K) := by
  simpa only [dotProduct_single, mul_one, pr_randomBucket_reads] using
    pr_sumOfBuckets_violated (Φ := Φ) (m := m) hθ (Pi.single z 1)

private theorem hammingNorm_sum_le {ι J : Type} [Fintype ι] (s : Finset J) (c : J → ι → F₂) :
    hammingNorm (∑ j ∈ s, c j) ≤ ∑ j ∈ s, hammingNorm (c j) :=
  le_sum_of_subadditive (fun x : ι → F₂ => hammingNorm x) (by simp) (fun x y => hammingNorm_add_le x y) s c

/-- The sum of `m` buckets is a parity check of weight at most `m N / 2 ^ K`. -/
theorem CountsErrors.of_mem_support_sumOfBuckets (h : CountsErrors V Φ d γ) {c : Word n}
    (hc : c ∈ (sumOfBuckets Φ m θ).support) : c ∈ V ∧ (hammingNorm c : ℝ) ≤ m * (1 / 2 ^ K) * 2 ^ n := by
  obtain ⟨_ | _, -, outcome⟩ := Law.mem_support_bind.1 hc
  · obtain rfl : c = 0 := by simpa using outcome
    exact ⟨V.zero_mem, by rw [hammingNorm_zero, Nat.cast_zero]; positivity⟩
  · obtain ⟨b, buckets, rfl⟩ := Law.mem_support_map.1 outcome
    rw [Law.mem_support_pi] at buckets
    refine ⟨V.sum_mem fun j _ => h.mem_of_mem_support (buckets j), ?_⟩
    calc (hammingNorm (∑ j, b j) : ℝ)
      _ ≤ ∑ j, (hammingNorm (b j) : ℝ) := by exact_mod_cast hammingNorm_sum_le univ b
      _ = m * (1 / 2 ^ K) * 2 ^ n := by
        simp [fun j => h.hammingNorm_of_mem_support (buckets j), div_eq_inv_mul, mul_assoc]

/-- **A word at distance `Δ ≤ d` violates the check nearly `Δ` times as often as a single error does.** By equation
(7.1) this is true of one bucket, and the sum keeps the ratio. -/
theorem CountsErrors.le_pr_sumOfBuckets_violated (h : CountsErrors V Φ d (ε / 2)) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hθ : θ ∈ Set.Icc 0 1) (odd : Odd m) (rare : d * (m * (1 / 2 ^ K)) ≤ ε / 2) (x : Word n) :
    (1 - ε) * (min (distanceTo V.dual x) d : ℕ) * (θ * oddSum m (1 / 2 ^ K)) ≤
      (sumOfBuckets Φ m θ).pr fun c => c ⬝ᵥ x = 1 := by
  rw [pr_sumOfBuckets_violated hθ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hθ.1
  refine mul_oddSum_le odd hε₀ hε₁ (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two))
    (Nat.cast_nonneg _) (le_trans ?_ rare) ?_
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_right _ _)) (by positivity)
  · rw [mul_one_div]
    exact h.le_pr_violated x

/-! ## The parameters -/

/-- Some odd number of buckets read between `2` and `2.5` times the fraction `2 ^ -κ` of the positions. It is
`2 ^ (K - κ + 1) + 1`. -/
theorem exists_odd_number_of_buckets (lt : κ < K) :
    ∃ m : ℕ, Odd m ∧ 2 * (1 / 2 ^ κ : ℝ) ≤ m * (1 / 2 ^ K) ∧ m * (1 / 2 ^ K) ≤ 5 / 2 * (1 / 2 ^ κ : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have ratio : (1 / 2 ^ κ : ℝ) = 2 * (2 ^ j * (1 / 2 ^ (κ + j + 1))) := by rw [pow_succ, pow_add]; field_simp
  have nonneg : (0 : ℝ) ≤ 1 / 2 ^ (κ + j + 1) := by positivity
  generalize (1 / 2 ^ (κ + j + 1) : ℝ) = p at ratio nonneg
  have le : p ≤ 2 ^ j * p := le_mul_of_one_le_left nonneg (one_le_pow₀ one_le_two)
  refine ⟨2 * (2 * 2 ^ j) + 1, odd_two_mul_add_one _, ?_⟩
  rw [ratio]
  push_cast
  constructor <;> linarith

/-- The sum is odd with probability at least `m p / 2`, and a suitable `θ` brings this down to any smaller value. -/
theorem exists_mul_oddSum_eq {s : ℝ} (pos : 0 < m) (hp : 0 ≤ p) (rare : m * p ≤ 1 / 2) (hs : 0 < s)
    (enough : 2 * s ≤ m * p) : ∃ θ ∈ Set.Icc (0 : ℝ) 1, θ * oddSum m p = s := by
  have le : s ≤ oddSum m p := by linarith [le_oddSum pos hp rare le_rfl]
  have positive : 0 < oddSum m p := hs.trans_le le
  exact ⟨s / oddSum m p, ⟨by positivity, (div_le_one positive).2 le⟩, div_mul_cancel₀ _ positive.ne'⟩

/-- The condition on `κ` says that `2 ^ -κ ≤ ε / (8 d)`. -/
theorem mul_one_div_pow_le_of_logb (hε : 0 < ε) (hd : 1 ≤ d) (hκ : Real.logb 2 (d / ε) + 3 ≤ κ) :
    8 * d * (1 / 2 ^ κ) ≤ ε := by
  have power : d / ε * 2 ^ 3 ≤ (2 : ℝ) ^ κ := by
    rwa [← Real.logb_le_iff_le_pow one_lt_two (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_two_two_pow]
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at power
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- **A hash to more than `κ` bits that counts errors gives the check**, with the same constant `C`. -/
theorem hasSingleCheck_of_countsErrors {C : ℕ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hd : 1 ≤ d)
    (hκ : Real.logb 2 (d / ε) + 3 ≤ κ) (hK : κ < K)
    (codes : ∀ n₀ ≥ 1, ∃ n ∈ Icc n₀ (C * n₀), ∃ (V : LinearCode F₂ (Position n)) (Φ : Law (Hash K n)),
      V.dim ≤ C * n ∧ CountsErrors V Φ d (ε / 2)) : HasSingleCheck ε d κ C := by
  -- We add up m buckets. They are so few that they rarely read any of d given positions.
  obtain ⟨m, odd, lower, upper⟩ := exists_odd_number_of_buckets hK
  have rare : d * (m * (1 / 2 ^ K)) ≤ ε / 2 := by
    linarith [mul_le_mul_of_nonneg_left upper d.cast_nonneg, mul_one_div_pow_le_of_logb hε₀ hd hκ]
  have half : m * (1 / 2 ^ K) ≤ (1 / 2 : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 hd)).trans (by linarith)
  -- We keep the sum with probability θ, so that it reads a position with probability exactly 2 ^ -κ.
  obtain ⟨θ, hθ, reads⟩ := exists_mul_oddSum_eq odd.pos (by positivity) half (by positivity) lower
  intro n₀ pos
  obtain ⟨n, length, V, Φ, dimension, h⟩ := codes n₀ pos
  refine ⟨n, length, V.dual, sumOfBuckets Φ m θ, h.invariant.dual, h.lt_minDist (by linarith) (by omega),
    (redundancy_dual V).trans_le dimension, fun c hc => ?_, fun z => ?_, fun x => ?_⟩
  · obtain ⟨check, light⟩ := h.of_mem_support_sumOfBuckets hc
    refine ⟨V.dual_dual.ge check, ?_⟩
    calc (hammingNorm c : ℝ)
      _ ≤ m * (1 / 2 ^ K) * 2 ^ n := light
      _ ≤ 5 / 2 * (1 / 2 ^ κ) * 2 ^ n := mul_le_mul_of_nonneg_right upper (by positivity)
      _ = 5 / 2 * 2 ^ n / 2 ^ κ := by ring
  · rw [pr_sumOfBuckets_reads hθ, reads]
  · simpa only [reads, mul_one_div] using h.le_pr_sumOfBuckets_violated hε₀.le hε₁.le hθ odd rare x

/-- **Theorem 7.2 follows from Theorem 7.1.** -/
theorem ManyOddBuckets.singleParityCheck (many : ManyOddBuckets) : SingleParityCheck := fun _ _ κ hε₀ hε₁ hd hκ =>
  have ⟨_, hK, C, codes⟩ := many.exists_countsErrors hd (half_pos hε₀) (κ + 1)
  ⟨C, hasSingleCheck_of_countsErrors hε₀ hε₁ hd hκ hK codes⟩

end TestableCodes
