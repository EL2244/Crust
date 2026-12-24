import Shared.LinearAlgebra.Estimates
import TestableCodes.Test.Renaming

/-!
# The test of Theorem 1.1

The test reads `⌊2 ^ K / d⌋` independent random buckets, which takes at most `N / d` queries. A word at distance `d / 3`
has nearly `d / 3` odd buckets on average, so the test finds one with constant probability.
-/

namespace TestableCodes
open Finset

variable {ι : Type} [Fintype ι] {K n m d : ℕ} {γ : ℝ} {V : LinearCode F₂ (Position n)} {Φ : Law (Hash K n)}

/-! ## Evaluating several checks -/

theorem SpotCheck.ofChecks_accepts {c : Fin m → ι → F₂} {x : ι → F₂} :
    (ofChecks c).Accepts x ↔ ∀ j, c j ⬝ᵥ x = 0 := by
  have reads (j) : ∑ z : (ofChecks c).queries, x z * c j z = c j ⬝ᵥ x := by
    rw [dotProduct_comm, sum_coe_sort _ fun z => x z * c j z]
    refine sum_subset (subset_univ _) fun z _ unread => ?_
    have uninvolved : ∀ j, c j z = 0 := by simpa [ofChecks] using unread
    rw [uninvolved, mul_zero]
  exact forall_congr' fun j => (reads j).congr_left

theorem SpotCheck.card_queries_ofChecks_le (c : Fin m → ι → F₂) :
    #(ofChecks c).queries ≤ ∑ j, hammingNorm (c j) := by
  classical
  exact le_trans (card_le_card fun z hz => by simpa [ofChecks] using hz) card_biUnion_le

/-- The test accepts if none of its `m` independent buckets is odd. -/
theorem pr_bucketTest_accepts (Φ : Law (Hash K n)) (m : ℕ) (x : Word n) :
    (bucketTest Φ m).pr (·.Accepts x) = (1 - (randomBucket Φ).pr fun c => c ⬝ᵥ x = 1) ^ m := by
  simp only [bucketTest, Law.pr_map, SpotCheck.ofChecks_accepts, ← Law.pr_not, ← F₂.ne_zero_iff, not_not]
  rw [Law.pr_iid_forall _ fun c => c ⬝ᵥ x = 0, Fintype.card_fin]

/-! ## The three properties of a local test -/

namespace CountsErrors
variable {x : Word n}

/-- The test makes at most `N / d` queries if it reads at most `2 ^ K / d` buckets. -/
theorem few_queries (h : CountsErrors V Φ d γ) (hd : 1 ≤ d) (few : m * d ≤ 2 ^ K) :
    ∀ t ∈ (bucketTest Φ m).support, (#t.queries : ℝ) ≤ Fintype.card (Position n) / d := by
  intro t ht
  obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 ht
  have size (j) : (hammingNorm (c j) : ℝ) = 2 ^ n / 2 ^ K := h.hammingNorm_of_mem_support (Law.mem_support_pi.1 hc j)
  have few : (m : ℝ) ≤ 2 ^ K / d := (le_div_iff₀ (Nat.cast_pos.2 hd)).2 (by exact_mod_cast few)
  calc (#(SpotCheck.ofChecks c).queries : ℝ)
    _ ≤ ∑ j, (hammingNorm (c j) : ℝ) := by exact_mod_cast SpotCheck.card_queries_ofChecks_le c
    _ = m * (2 ^ n / 2 ^ K) := by simp [size]
    _ ≤ 2 ^ K / d * (2 ^ n / 2 ^ K) := by gcongr
    _ = Fintype.card (Position n) / d := by simp [mul_comm]

/-- The test accepts every codeword, because each bucket is a parity check. -/
theorem accepts (h : CountsErrors V Φ d γ) (codeword : x ∈ V.dual) : (bucketTest Φ m).pr (·.Accepts x) = 1 := by
  have never : ((randomBucket Φ).pr fun c => c ⬝ᵥ x = 1) = 0 :=
    Law.pr_eq_zero_iff.2 fun c hc => by simp [codeword c (h.mem_of_mem_support hc)]
  rw [pr_bucketTest_accepts, never, sub_zero, one_pow]

/-- The test often rejects a word at distance `d / 3` if it reads at least `0.99 · 2 ^ K / d` buckets. It then expects
to meet `0.99 · 0.3` odd buckets, and meets none with probability at most `exp (-0.297) < 3 / 4`. -/
theorem rejects (h : CountsErrors V Φ d (1 / 10)) (many : 99 * 2 ^ K ≤ 100 * (m * d))
    (far : (d / 3 : ℝ) ≤ distanceTo V.dual x) : 1 / 4 ≤ (bucketTest Φ m).pr (¬·.Accepts x) := by
  have many : (99 * 2 ^ K : ℝ) ≤ 100 * (m * d) := by exact_mod_cast many
  have third : (d / 3 : ℝ) ≤ (min (distanceTo V.dual x) d : ℕ) := by
    rw [Nat.cast_min]
    exact le_min far (div_le_self d.cast_nonneg (by norm_num))
  let p := (randomBucket Φ).pr fun c => c ⬝ᵥ x = 1
  have expected := calc (297 / 1000 : ℝ)
    _ ≤ m * ((1 - 1 / 10) * (d / 3) / 2 ^ K) := by rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
    _ ≤ m * ((1 - 1 / 10) * (min (distanceTo V.dual x) d : ℕ) / 2 ^ K) := by gcongr
    _ ≤ m * p := mul_le_mul_of_nonneg_left (h.le_pr_violated x) m.cast_nonneg
  rw [Law.pr_not, pr_bucketTest_accepts, le_sub_comm]
  calc (1 - p) ^ m
    _ ≤ Real.exp (-(m * p)) := Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) m
    _ ≤ Real.exp (-(297 / 1000)) := Real.exp_le_exp.2 (neg_le_neg expected)
    _ ≤ 1 - 1 / 4 := (Real.exp_le_quadratic_of_nonpos (by norm_num)).trans (by norm_num)

/-- **A hash that counts errors gives a local test.** Since `2 ^ K ≥ 100 d`, rounding `2 ^ K / d` down loses at most a
hundredth of it. -/
theorem isLocalTest (h : CountsErrors V Φ d (1 / 10)) (hd : 1 ≤ d) (hK : 100 * d ≤ 2 ^ K) :
    IsLocalTest V.dual d (bucketTest Φ (2 ^ K / d)) where
  few_queries := h.few_queries hd (Nat.div_mul_le_self _ _)
  accepts _ := h.accepts
  rejects _ := h.rejects (by have := Nat.lt_div_mul_add (a := 2 ^ K) hd; omega)

end CountsErrors

end TestableCodes
