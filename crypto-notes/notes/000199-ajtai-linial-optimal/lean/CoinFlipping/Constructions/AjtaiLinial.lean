import CoinFlipping.Constructions.Nations
import CoinFlipping.Statements
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.Chernoff

/-!
# The function of Ajtai and Linial

All the nations consist of the same players, who stand in `t` rows of length `m`. Each nation shifts every row by a
random amount and takes the columns as its tribes. A coalition `Q` then has exposure `O(|Q| / 2 ^ t)` on average, and
there are so many nations that, by the Chernoff bound, no coalition at all does much better.
-/

noncomputable section

namespace CoinFlipping

open Filter Finset Real

namespace Nation

variable {n m t N : ℕ} [NeZero m]

/-- The nation in which the `k`th members of the tribes have all moved `s k` tribes along. -/
def shift (ν : Nation n m t) (s : Fin t → Fin m) : Nation n m t :=
  ⟨fun w => ν (w.1 + s w.2, w.2), by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    obtain ⟨h, rfl⟩ := Prod.mk.inj (ν.injective h)
    exact Prod.ext (add_right_cancel h) rfl⟩

theorem ex_exposure_shift_le (ν : Nation n m t) {Q : Finset (Fin n)} (small : #Q ≤ m) :
    ((unif (Fin t → Fin m)).ex fun s => (ν.shift s).exposure Q) ≤ 2 * #Q / 2 ^ t := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  -- Place `k` of a tribe is corrupted with probability `q k`, independently for each `k`.
  let q (k : Fin t) : ℝ := (unif (Fin m)).pr fun j => ν (j, k) ∈ Q
  have total : ∑ k, q k ≤ #Q / m := by
    simp only [q, pr_unif, Fintype.card_fin, ← sum_div, ← Nat.cast_sum]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans ?_ (card_preimage_le Q ν))) m0.le
    simp only [card_filter, Fintype.sum_prod_type]
    exact sum_comm.le
  have tribe (j : Fin m) : ((unif (Fin t → Fin m)).ex fun s => 2 ^ #((ν.shift s).seats Q j)) ≤ 1 + 2 * (#Q / m) := calc
    _ = (unif (Fin t → Fin m)).ex fun s => ∏ k, if ν (j + s k, k) ∈ Q then 2 else 1 :=
      Law.ex_congr _ fun s => by rw [← prod_filter, prod_const]; rfl
    _ = ∏ k, (1 + q k) := by
      rw [ex_unif_prod fun k (a : Fin m) => if ν (j + a, k) ∈ Q then 2 else 1]
      refine prod_congr rfl fun k _ => ?_
      rw [ex_unif_comp (law_add_left j) fun a => if ν (a, k) ∈ Q then 2 else 1, Law.ex_ite]
      ring
    _ ≤ exp (#Q / m) := (prod_one_add_le_exp_sum _ fun _ => Law.pr_nonneg _ _).trans (exp_le_exp.2 total)
    _ ≤ _ := exp_le_one_add_two_mul (div_nonneg (Nat.cast_nonneg _) m0.le) ((div_le_one m0).2 (Nat.cast_le.2 small))
  simp only [exposure, Law.ex_sum, Law.ex_div_const, Law.ex_sub, Law.ex_const]
  calc _ ≤ ∑ _j : Fin m, 2 * (#Q / m : ℝ) / 2 ^ t :=
        sum_le_sum fun j _ => div_le_div_of_nonneg_right (by linarith [tribe j]) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- There are `N` nations, on the same players, whose average exposure to every coalition is small. -/
theorem exists_spread (ν : Nation n m t) (many : (n + 1) * 2 ^ t ≤ N) : ∃ nations : Fin N → Nation n m t,
    ∀ Q : Finset (Fin n), #Q ≤ m → ∑ a, (nations a).exposure Q ≤ 12 * N / 2 ^ t * #Q := by
  let μ := (unif (Fin t → Fin m)).iid (Fin N)
  have large : (n + 1 : ℝ) ≤ N / 2 ^ t := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast many)
  have unlikely (Q : Finset (Fin n)) :
      (μ.pr fun s => #Q ≤ m ∧ 12 * N / 2 ^ t ≤ ∑ a, (ν.shift (s a)).exposure Q / #Q) ≤ 1 / 2 ^ (n + 1) := by
    by_cases small : #Q ≤ m
    swap; · simp [small]
    have chernoff := Law.subPoisson_sum (fun _ : Fin N => unif (Fin t → Fin m)) univ
      (fun _ s => (ν.shift s).exposure Q / #Q) fun _ _ s _ => ⟨div_nonneg (exposure_nonneg _ _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ ((exposure_le_card _ Q).trans (Nat.cast_le.2 (card_preimage_le Q _))) (Nat.cast_nonneg _)⟩
    have mean : ((unif (Fin t → Fin m)).ex fun s => (ν.shift s).exposure Q / #Q) ≤ 2 / 2 ^ t := by
      rw [Law.ex_div_const]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ((ν.ex_exposure_shift_le small).trans_eq (by ring))
    simp only [small, true_and]
    refine (chernoff.six_times ?_ (by positivity)).trans ?_
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_le_of_eq (by grw [mean]) (by ring : 6 * (N * (2 / 2 ^ t) : ℝ) = _)
    · rw [one_div, ← rpow_natCast 2 (n + 1), ← rpow_neg two_pos.le]
      refine rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [mul_div_assoc]
      push_cast
      linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨s, good⟩ := μ.exists_forall_not ((sum_le_sum fun Q _ => unlikely Q).trans_lt (by
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))
  refine ⟨fun a => ν.shift (s a), fun Q small => ?_⟩
  rcases Q.eq_empty_or_nonempty with rfl | nonempty
  · simp [exposure, seats]
  · rw [← div_le_iff₀ (Nat.cast_pos.2 (card_pos.2 nonempty)), sum_div]
    exact (not_le.1 (not_and.1 (good Q) small)).le

end Nation

/-- The function of Ajtai and Linial with tribes of size `t`. -/
theorem exists_resilient {n t : ℕ} (ht : 1 ≤ t) (fits : 2 * t * 2 ^ t * t ≤ n) (few : (n + 1) * 2 ^ t ≤ exp (2 * t)) :
    ∃ f : (Fin n → Bool) → Bool, |(unif _).pr (f · = true) - 1 / 2| ≤ exp (-(2 * t)) ∧
      ∀ Q, influence (unif _) f Q ≤ 96 * #Q / 2 ^ t := by
  have : NeZero (2 * t * 2 ^ t) := ⟨by positivity⟩
  obtain ⟨ν⟩ : Nonempty (Nation n (2 * t * 2 ^ t) t) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  obtain ⟨rare, N, enough, barely⟩ := Nation.exists_count ht
  have many : exp (2 * t) ≤ N := by
    have := enough.trans (mul_le_mul_of_nonneg_left rare N.cast_nonneg)
    rwa [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at this
  obtain ⟨nations, spread⟩ := ν.exists_spread (N := N) (by exact_mod_cast few.trans many)
  obtain ⟨f, balanced, resilient⟩ := Nation.exists_balanced nations enough
  refine ⟨f, balanced.trans rare, fun Q => ?_⟩
  rcases le_total (2 * #Q) (2 ^ t) with small | large
  · have := spread Q (le_trans (by omega) (Nat.le_mul_of_pos_left (2 ^ t) (by omega)))
    have p0 := Nation.noChance_nonneg (2 * t * 2 ^ t) t
    refine (resilient Q small).trans ((mul_le_mul_of_nonneg_left this (by linarith)).trans ?_)
    have := mul_le_mul_of_nonneg_right barely (div_nonneg (#Q).cast_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ t))
    linear_combination 48 * this
  · exact (Law.pr_le_one _ _).trans ((one_le_div (by positivity)).2 (by exact_mod_cast (by omega : 2 ^ t ≤ 96 * #Q)))

/-- **Equation (2.1).** Take the largest `t` that fits, so that `2 ^ t` is about `n / log² n`. -/
theorem ajtaiLinial : AjtaiLinial := by
  refine ⟨96 * 16, fun δ hδ => ?_⟩
  have large : ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ exp (-(2 * t)) ≤ δ ∧ 16 * (t : ℝ) ^ 2 ≤ (5 / 4) ^ t := by growth
  filter_upwards [Nation.eventually_exists_size (players := fun t => 2 * t * 2 ^ t * t)
    (fun t => by rcases t with _ | t; exacts [le_rfl, Nat.le_mul_of_pos_left _ (by positivity)]) large]
    with n ⟨t, ⟨ht, bias, slow⟩, fits, tight⟩
  have tight : (n + 1 : ℝ) ≤ 16 * t ^ 2 * 2 ^ t := by
    exact_mod_cast calc n + 1 ≤ 2 * (t + 1) * 2 ^ (t + 1) * (t + 1) := tight
      _ ≤ 2 * (t + t) * 2 ^ (t + 1) * (t + t) := by gcongr
      _ = 16 * t ^ 2 * 2 ^ t := by ring
  obtain ⟨f, balanced, resilient⟩ := exists_resilient ht fits <| calc
    _ ≤ (5 / 4 : ℝ) ^ t * 2 ^ t * 2 ^ t := by grw [tight, slow]
    _ = 5 ^ t := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ exp 2 ^ t := pow_le_pow_left₀ (by norm_num) (by linarith [quadratic_le_exp_of_nonneg zero_le_two]) t
    _ = _ := by rw [← exp_nat_mul, mul_comm]
  refine ⟨f, balanced.trans bias, fun Q => (resilient Q).trans ?_⟩
  have pow : 2 ^ t ≤ n := ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ ht)).trans fits
  have log : t ≤ logb 2 n :=
    (logb_two_two_pow t).ge.trans (logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast pow))
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 ((Nat.two_pow_pos t).trans_le pow))]
  have : (n : ℝ) ≤ 16 * logb 2 n ^ 2 * 2 ^ t := le_trans (by linarith : (n : ℝ) ≤ 16 * t ^ 2 * 2 ^ t) (by gcongr)
  linarith [mul_le_mul_of_nonneg_left this (#Q).cast_nonneg]

end CoinFlipping
