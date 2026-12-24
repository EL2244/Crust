import CoinFlipping.Teams

/-!
# Building the coalition (Theorem 1.1)

Let `A` and `B` be the sets on which the output is stuck at `true` and at `false`. While both are large, we can recruit
either a single player, if `A` has large total influence, or else a whole team. Either way, each recruit lowers
`μ(A) + μ(B)` by `Ω(log² n / n)`. Instead of running this process, we take a coalition at which it cannot continue, by
minimizing `μ(A) + μ(B)` plus a price for each player.
-/

namespace CoinFlipping

open Finset Real

variable {n : ℕ}

local notation "μ" => unif (Fin n → Bool)

/-- Half of the influence of a uniform bit consists in leaving the set. -/
theorem pr_canLeave_singleton (A : Set (Fin n → Bool)) (i : Fin n) :
    Law.pr μ (CanLeave {i} A) = influence μ (· ∈ A) {i} / 2 := by
  have leave (x : Fin n → Bool) : CanLeave {i} A x ↔ x ∈ A ∧ Cube.flipAt i x ∉ A := by
    refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, mem_fiber_singleton.2 ⟨_, rfl⟩, h⟩⟩
    obtain ⟨a, rfl⟩ := mem_fiber_singleton.1 hy
    obtain rfl | rfl := BitType.eq_or_eq_not a (x i)
    · simp [hx] at h
    · exact h
  have symmetric := pr_unif_comp (Cube.law_flipAt i) (CanLeave {i} A)
  have split : influence μ (· ∈ A) {i} = Law.pr μ fun x => CanLeave {i} A x ∨ CanLeave {i} A (Cube.flipAt i x) := by
    rw [influence_singleton]
    exact Law.pr_congr _ fun x => by simp only [leave, Cube.flipAt_flipAt, ne_eq, eq_iff_iff]; tauto
  rw [split, Law.pr_or_of_disjoint _ fun x h h' => ((leave x).1 h).2 h'.1, symmetric, add_self_div_two]

/-- While `A` and `B` are both large, some set of recruits lowers `μ(A) + μ(B)` by more than `1 / T` per player. -/
theorem exists_recruits {K η T : ℝ} (hK : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T) (single : 2 * n ≤ K * T)
    (team : exp (112 * √K / (η ^ 2 / 2)) ≤ η ^ 2 / 2 * T) {A B : Set (Fin n → Bool)} (hAB : Disjoint A B)
    (hA : η < Law.pr μ (· ∈ A)) (hB : η < Law.pr μ (· ∈ B)) :
    ∃ R : Finset (Fin n), #R / T < Law.pr μ (CanLeave R A) + Law.pr μ (CanLeave R B) := by
  rcases lt_or_ge K (totalInfluence μ (· ∈ A)) with large | small
  · have : ∑ _i : Fin n, 2 * (1 / T) ≤ K := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq_of_le (by ring) ((div_le_iff₀ hT).2 single)
    obtain ⟨i, -, influential⟩ := exists_lt_of_sum_lt (this.trans_lt large)
    refine ⟨{i}, ?_⟩
    rw [card_singleton, Nat.cast_one, pr_canLeave_singleton A]
    linarith [Law.pr_nonneg μ (CanLeave {i} B)]
  · obtain ⟨R, few, leaves⟩ := exists_team (θ := η ^ 2 / 2) hK (by positivity)
      (by linarith [pow_le_one₀ (n := 2) hη.le hη']) hAB small
    exact ⟨R, by linarith [(div_le_iff₀ hT).2 (few.trans team), mul_lt_mul'' hA hB hη.le hη.le]⟩

/-- So some `T` players can force a value. -/
theorem exists_forcing_coalition {K η T : ℝ} (hK : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T)
    (single : 2 * n ≤ K * T) (team : exp (112 * √K / (η ^ 2 / 2)) ≤ η ^ 2 / 2 * T) (f : (Fin n → Bool) → Bool) :
    ∃ (b : Bool) (Q : Finset (Fin n)), #Q ≤ T ∧ 1 - η ≤ Law.pr μ (CanForce Q f b) := by
  let stuckAt (Q : Finset (Fin n)) (b : Bool) : ℝ := Law.pr μ (· ∈ stuck Q {x | f x = b})
  obtain ⟨Q, -, best⟩ := exists_min_image univ (fun Q => stuckAt Q true + stuckAt Q false + #Q / T) univ_nonempty
  have size : #Q ≤ T := by
    have start : stuckAt ∅ false = 1 - stuckAt ∅ true := by simp [stuckAt, ← Law.pr_not]
    have nonneg (b : Bool) : 0 ≤ stuckAt Q b := Law.pr_nonneg _ _
    have := best ∅ (mem_univ _)
    rw [card_empty, Nat.cast_zero, zero_div] at this
    exact (div_le_one hT).1 (by linarith [nonneg true, nonneg false])
  obtain ⟨b, rare⟩ : ∃ b, stuckAt Q (!b) ≤ η := by
    by_contra! large
    obtain ⟨R, gain⟩ := exists_recruits hK hη hη' hT single team (Set.disjoint_left.2 fun x h h' =>
      Bool.noConfusion ((stuck_subset Q {x | f x = true} h).symm.trans (stuck_subset Q {x | f x = false} h')))
      (large false) (large true)
    have cost : #(R ∪ Q) / T ≤ #R / T + #Q / T := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le R Q) hT.le
    simp only [pr_canLeave, stuck_stuck] at gain
    have := best (R ∪ Q) (mem_univ _)
    simp only [stuckAt] at this
    linarith
  refine ⟨b, Q, size, ?_⟩
  rw [Law.pr_congr _ fun _ => canForce_iff_not_stuck, Law.pr_not]
  exact sub_le_sub_left rare 1

/-- **Theorem 1.1.** With `K = (η² ln n / 448)²`, a team has at most `√n` members. -/
theorem oneRound : OneRound := by
  intro n η hn hη hη' f
  have n1 : (1 : ℝ) < n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have log0 := log_pos n1
  have two0 := log_pos one_lt_two
  obtain ⟨K, hK⟩ : ∃ K, K = (η ^ 2 * log n / 448) ^ 2 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  suffices ∃ (b : Bool) (Q : Finset (Fin n)), #Q ≤ 2 * n / K ∧ 1 - η ≤ (unif _).pr (CanForce Q f b) by
    obtain ⟨b, Q, small, forces⟩ := this
    refine ⟨b, Q, small.trans ?_, forces⟩
    calc 2 * n / K = 2 * (448 / log 2) ^ 2 / η ^ 4 * (n / logb 2 n ^ 2) := by rw [hK, logb]; field_simp
      _ ≤ _ := by gcongr; numerical
  rcases lt_or_ge K 1 with small | large
  · refine ⟨f default, univ, ?_, by rw [Law.pr_eq_one _ (canForce_univ f default)]; linarith⟩
    rw [card_univ, Fintype.card_fin, le_div_iff₀ K0]
    linarith [mul_lt_mul_of_pos_left small n0]
  refine exists_forcing_coalition large hη (by linarith) (by positivity) (mul_div_cancel₀ _ K0.ne').ge ?_ f
  -- Write `n = q⁴`. The team has `q²` members, and `ln n ≤ 4 q`.
  obtain ⟨q, hq⟩ : ∃ q, q = exp (log n / 4) := ⟨_, rfl⟩
  have fourth : q ^ 4 = n := by rw [hq, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero, exp_log n0]
  have members : exp (112 * √K / (η ^ 2 / 2)) = q ^ 2 := by
    rw [hK, sqrt_sq (by positivity), hq, ← exp_nat_mul]
    congr 1; field_simp; norm_num
  have short : η * log n / 448 ≤ q := by linarith [add_one_le_exp (log n / 4), mul_lt_mul_of_pos_right hη' log0]
  rw [members, ← mul_div_assoc, le_div_iff₀ K0]
  calc q ^ 2 * K = η ^ 2 * q ^ 2 * (η * log n / 448) ^ 2 := by rw [hK]; ring
    _ ≤ η ^ 2 * q ^ 2 * q ^ 2 := by gcongr
    _ = _ := by rw [← fourth]; ring

end CoinFlipping
