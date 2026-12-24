import TestableCodes.Construction.Degree
import TestableCodes.Explicit
import TestableCodes.Test
import TestableCodes.Test.ManyChecks
import TestableCodes.Test.OneCheck
import TestableCodes.Walk.Expanders
import TestableCodes.Walk.Majority

/-!
# The theorems

Every statement of `Statements.lean` is proved here. The construction gives a random hash that counts errors, which is
Theorem 7.1, and the other theorems need to know nothing more about it.
-/

namespace TestableCodes
open Complexity Filter Finset

/-- **The construction**, for every degree `K` that is large enough. Its constant `C` is `2 ^ 2 ^ K ^ 4`. -/
theorem construction {d K : ℕ} {γ : ℝ} (hd : 1 ≤ d) (large : LargeDegree (100 * d) γ K) :
    ∃ algorithm : ℕ → HashList K, PolyTime algorithm ∧ ∀ n₀ ≥ 1,
      let ⟨n, _, φ⟩ := algorithm n₀
      n ∈ Icc n₀ (2 ^ 2 ^ K ^ 4 * n₀) ∧
        ∃ V : LinearCode F₂ (Position n), V.dim ≤ 2 ^ 2 ^ K ^ 4 * n ∧ CountsErrors V (law φ) d γ := by
  -- Choose the field and the local codes.
  obtain ⟨F, _, _, _, r, δ, Λ, constants, bounded⟩ := exists_admissible (by omega) large.least_le large.accurate
  -- Compute the labels Z, and list the hashes through all their windows.
  obtain ⟨algorithm, fast, prints⟩ := exists_algorithm Λ K fun _ _ Z => Z.pr_surjective_pos constants
  refine ⟨algorithm, fast, fun n₀ pos => ?_⟩
  obtain ⟨Z, uniform⟩ := prints n₀
  refine ⟨Icc_subset_Icc_right (Nat.mul_le_mul_right _ bounded) (Z.mem_Icc pos), Z.checks K, ?_, ?_⟩
  -- There are few checks, because the labels have constant rate.
  · exact Z.dim_checks_le_mul.trans (Nat.mul_le_mul_right _ bounded)
  -- The hash counts errors, because light windows fit together and one heavy window makes many.
  · exact uniform ▸ Z.countsErrors constants

/-- **Theorem 7.1.** -/
theorem many_odd_buckets : ManyOddBuckets := fun d hd _ hγ =>
  (eventually_largeDegree (100 * d) hγ).mono fun _ large => ⟨_, construction hd large⟩

/-- **The construction is explicit.** -/
theorem explicit_construction : ExplicitConstruction := by
  obtain ⟨a, bounded⟩ := triply_exponential
  refine ⟨a, fun d hd => ⟨leastDegree (100 * d), ?_⟩⟩
  have buckets : 100 * d ≤ 2 ^ leastDegree (100 * d) :=
    le_trans (by omega) ((four_mul_le_leastDegree _).trans Nat.lt_two_pow_self.le)
  obtain ⟨algorithm, fast, correct⟩ := construction hd (largeDegree_leastDegree (by omega))
  refine ⟨algorithm, fast, fun n₀ pos => ?_⟩
  obtain ⟨length, V, dimension, counts⟩ := correct n₀ pos
  refine ⟨Icc_subset_Icc_right (Nat.mul_le_mul_right _ (bounded d hd)) length, ?_⟩
  -- The printed buckets span the space V of all checks.
  rw [counts.bucketCode_eq hd (by norm_num), redundancy_dual]
  exact ⟨counts.lt_minDist (by norm_num) (by omega), dimension.trans (Nat.mul_le_mul_right _ (bounded d hd)),
    counts.isLocalTest hd buckets⟩

/-- **The constant is triply exponential.** -/
theorem triply_exponential_constant : TriplyExponentialConstant := by
  obtain ⟨a, explicit⟩ := explicit_construction
  refine ⟨a, fun d hd => ?_⟩
  obtain ⟨K, algorithm, -, correct⟩ := explicit d hd
  suffices HasTestableCodes d (2 ^ 2 ^ 2 ^ (a * d ^ 3) : ℕ) by exact_mod_cast this
  refine hasTestableCodes_of_frequently (frequently_atTop.2 fun n₀ => ?_)
  obtain ⟨length, code⟩ := correct (n₀ + 1) n₀.succ_pos
  exact ⟨_, n₀.le_succ.trans (mem_Icc.1 length).1, _, _, code⟩

/-- **Theorem 1.1.** -/
theorem logarithmic_redundancy : LogarithmicRedundancy := fun d hd =>
  have ⟨_, codes⟩ := triply_exponential_constant
  ⟨_, codes d hd⟩

/-- **Theorem 7.2.** -/
theorem single_parity_check : SingleParityCheck := many_odd_buckets.singleParityCheck

/-- **The constant in Theorem 7.2.** -/
theorem single_check_constant : SingleCheckConstant := by
  obtain ⟨a, bounded⟩ := triply_exponential_add
  refine ⟨a, fun ε d κ hε₀ hε₁ hd hκ => ?_⟩
  have error : 1 / 2 ^ κ ≤ ε / 2 := by
    have one : (1 / 2 ^ κ : ℝ) ≤ d * (1 / 2 ^ κ) := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 hd)
    linarith [mul_one_div_pow_le_of_logb hε₀ hd hκ]
  obtain ⟨algorithm, -, correct⟩ := construction hd (largeDegree_leastDegree_add (by omega) error)
  refine hasSingleCheck_of_countsErrors hε₀ hε₁ hd hκ (K := leastDegree (100 * d) + κ)
    (by have := four_mul_le_leastDegree (100 * d); omega) fun n₀ pos => ?_
  obtain ⟨length, V, dimension, counts⟩ := correct n₀ pos
  exact ⟨_, Icc_subset_Icc_right (Nat.mul_le_mul_right _ (bounded d hd κ)) length, V, _,
    dimension.trans (Nat.mul_le_mul_right _ (bounded d hd κ)), counts⟩

/-- **Strong soundness** is Theorem 7.2 with `ε = 1 / 2` and the least `κ`, for which `16 d ≤ 2 ^ κ ≤ 32 d`. -/
theorem strong_soundness : StrongSoundness := by
  intro d hd
  let κ := Nat.clog 2 (16 * d)
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have lower : (16 * d : ℝ) ≤ 2 ^ κ := by exact_mod_cast Nat.le_pow_clog one_lt_two (16 * d)
  have upper : (2 : ℝ) ^ κ ≤ 32 * d := by
    have below : 2 ^ κ.pred < 16 * d := Nat.pow_pred_clog_lt_self one_lt_two (by omega)
    have step : 2 ^ κ = 2 ^ κ.pred * 2 := by
      rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred (Nat.clog_pos one_lt_two (by omega)).ne']
    exact_mod_cast (by omega : 2 ^ κ ≤ 32 * d)
  have admissible : Real.logb 2 (d / (1 / 2)) + 3 ≤ κ := by
    have power : Real.logb 2 (d / (1 / 2) * 2 ^ 3) ≤ κ :=
      (Real.logb_le_iff_le_pow one_lt_two (by positivity)).2 (by linarith)
    rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_two_two_pow] at power
  obtain ⟨C, codes⟩ := single_parity_check (1 / 2) d κ (by norm_num) (by norm_num) hd admissible
  refine ⟨C, frequently_atTop.2 fun n₀ => ?_⟩
  obtain ⟨n, length, 𝒞, check, -, distance, small, light, -, sound⟩ := codes (n₀ + 1) n₀.succ_pos
  refine ⟨n, n₀.le_succ.trans (mem_Icc.1 length).1, 𝒞, check, distance, small,
    fun c hc => ⟨(light c hc).1, (light c hc).2.trans ?_⟩, fun x => le_trans ?_ (sound x)⟩
  · rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith [pow_pos (two_pos (α := ℝ)) n]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (min (distanceTo 𝒞 x) d)]

/-- **Theorem 1.2.** -/
theorem small_set_expanders : SmallSetExpanders := many_odd_buckets.smallSetExpanders

/-- **Theorem 8.1.** -/
theorem majority_is_stablest_on_checks : MajorityIsStablestOnChecks := many_odd_buckets.majorityIsStablestOnChecks

end TestableCodes
