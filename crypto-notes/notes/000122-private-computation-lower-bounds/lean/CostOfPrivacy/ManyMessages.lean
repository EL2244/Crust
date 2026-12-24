import CostOfPrivacy.Statements
import CostOfPrivacy.ManyMessages.Flips

/-!
# Many simultaneous messages need k²n/3 bits (Section 11)

With three flips, the number of values around a centre grows with the cube of the number of short messages, and the
cost of the centre only linearly. So few messages can be short. With two flips the two sides are of the same order,
and the constants decide.
-/

namespace CostOfPrivacy

open Finset Filter ManyMessages
open Real (logb)

namespace ManyMessages

variable {k n : ℕ}

theorem cast_choose_three (j : ℕ) : (j.choose 3 : ℝ) = j * (j - 1) * (j - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
  norm_num [prod_range_succ, Nat.factorial]

/-- What the inequality for three flips says about the number of short messages. -/
theorem card_short_le {γ : ℝ} (hγ : 0 < γ) (π : PSM k n) (large : 2 ≤ k * n)
    (three : γ ^ 2 / 18 * ((#(shortParties π 3)).choose 3 * n ^ 3) <
      k * n + 2 + n * ∑ i ∈ shortParties π 3, (π.length i + 1)) :
    #(shortParties π 3) ≤ 2 + 11 / γ * √(k / n) := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_mul_pos_left (a := k) (by omega))
  have hs : (2 : ℝ) ≤ k * n := by exact_mod_cast large
  have cost : ∑ i ∈ shortParties π 3, (π.length i + 1) ≤ #(shortParties π 3) * (k * n / 3) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i short => ?_
    rw [mem_shortParties, Nat.cast_ofNat] at short
    linarith [Real.one_le_logb one_lt_two hs]
  generalize ∑ i ∈ shortParties π 3, (π.length i + 1) = bits at three cost
  generalize #(shortParties π 3) = j at three cost
  rcases le_or_gt j 2 with few | many
  · exact le_add_of_le_of_nonneg (by exact_mod_cast few) (by positivity)
  have hj : (3 : ℝ) ≤ j := by exact_mod_cast many
  have n_pos : (0 : ℝ) < n := by linarith
  have j_pos : (0 : ℝ) < j - 2 := by linarith
  have square : γ ^ 2 * (j - 2) ^ 2 * n ≤ 108 * k := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < j * n ^ 2 from mul_pos (by linarith) (by positivity))
    rw [cast_choose_three] at three
    have : 3 * 1 * (k * n : ℝ) ≤ j * n * (k * n) := by gcongr
    have : 0 ≤ γ ^ 2 * j * n ^ 3 * (j - 2) := mul_nonneg (by positivity) j_pos.le
    linarith [mul_le_mul_of_nonneg_left cost n_pos.le]
  have root : γ * (j - 2) / 11 ≤ √(k / n) := Real.le_sqrt_of_sq_le <| by
    rw [le_div_iff₀ n_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith

/-- Every party that is not short sends at least the threshold. -/
theorem le_communication (π : PSM k n) (τ : ℕ) :
    ∑ i ∈ shortParties π τ, π.length i + (k - #(shortParties π τ)) * (k * n / τ - 5 * logb 2 (k * n)) ≤
      π.communication := by
  have long := card_nsmul_le_sum (shortParties π τ)ᶜ π.length _ fun i hi =>
    (not_le.1 (mt mem_shortParties.2 (mem_compl.1 hi))).le
  rw [nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_fin] at long
  rw [PSM.communication, ← sum_add_sum_compl (shortParties π τ)]
  linarith

theorem natCard_short (π : PSM k n) :
    Nat.card {i // π.length i ≤ k * n / 3 - 5 * logb 2 (k * n)} = #(shortParties π 3) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

end ManyMessages

/-- **Theorem 11.2**, by three flips. -/
theorem many_message_bound : ManyMessageBound := by
  intro δ ε hδ hε small
  have pos : 0 < 1 - 2 * δ - ε := by linarith
  have le_one : 1 - 2 * δ - ε ≤ 1 := by linarith
  have with_errors := flips (worth_noisy pos le_one) (div_pos pos four_pos) (τ := 3) (by decide)
  have weak := flips worth_exact one_half_pos (τ := 3) (by decide)
  refine (with_errors.and weak).mono ?_
  filter_upwards [eventually_ge_atTop 2]
  rintro _ large k n rfl f ⟨with_errors, weak⟩ π secure
  rw [natCard_short]
  refine card_short_le pos π large ?_
  rcases secure with ⟨correct, privacy⟩ | privacy
  · exact with_errors π (hasCommonEncoding_of_errors rfl pos hε correct privacy)
  · refine lt_of_le_of_lt ?_ (weak π (hasCommonEncoding_of_weaklyPrivate privacy))
    exact mul_le_mul_of_nonneg_right (by linarith [pow_le_one₀ (n := 2) pos.le le_one]) (by positivity)

/-- For large `k`, all but an `η` fraction of the parties send `(1/3 - η) k n` bits. -/
theorem many_message_total : ManyMessageTotal := by
  intro δ ε hδ hε small c hc
  obtain ⟨η, η_pos, η_le, c_le⟩ : ∃ η > 0, η ≤ 1 / 3 ∧ η ≤ (1 / 3 - c) / 2 :=
    ⟨_, lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨k₀, few⟩ : ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 + 11 / (1 - 2 * δ - ε) * √k ≤ η * k := by
    generalize 11 / (1 - 2 * δ - ε) = C
    growth
  refine ⟨k₀, (many_message_bound δ ε hδ hε small).mono ?_⟩
  filter_upwards [(by growth : ∀ᶠ s : ℕ in atTop, 5 * logb 2 s ≤ η * s), eventually_ge_atTop 1]
  rintro _ log_le pos k n rfl f bound large π secure
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_mul_pos_left pos)
  have short : #(shortParties π 3) ≤ η * k := by
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg k) hn))
      (show 0 ≤ 11 / (1 - 2 * δ - ε) from div_nonneg (by norm_num) (by linarith))
    rw [← natCard_short]
    linarith [bound π secure, few k large]
  push_cast at log_le
  calc c * k ^ 2 * n ≤ (1 - η) * (1 / 3 - η) * k ^ 2 * n := by gcongr; linarith [sq_nonneg η]
    _ = (1 - η) * k * ((1 / 3 - η) * (k * n)) := by ring
    _ ≤ (k - #(shortParties π 3)) * (k * n / 3 - 5 * logb 2 (k * n)) :=
        mul_le_mul (by linarith) (by linarith) (mul_nonneg (by linarith) (by positivity))
          (by linarith [mul_nonneg (show 0 ≤ 1 - η by linarith) (Nat.cast_nonneg k)])
    _ ≤ π.communication :=
        (le_add_of_nonneg_left (sum_nonneg fun i _ => length_nonneg π i)).trans (le_communication π 3)

/-- **Proposition 11.4**, by two flips. -/
theorem one_bit_inputs_bound : OneBitInputsBound := by
  refine (flips worth_exact one_half_pos (τ := 2) (by decide)).mono ?_
  filter_upwards [(by growth : ∀ᶠ s : ℕ in atTop, 5 ≤ logb 2 s), eventually_ge_atTop 1]
  rintro _ log_ge pos k n rfl f bound rfl π weak
  have two := bound π (hasCommonEncoding_of_weaklyPrivate weak)
  have total := le_communication π 2
  simp only [Nat.cast_choose_two, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat, mul_one]
    at two total log_ge pos
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 pos
  have slack := mul_le_mul_of_nonneg_left log_ge (Nat.cast_nonneg k)
  constructor
  · have := mul_le_mul_of_nonneg_left log_ge (Nat.cast_nonneg #(shortParties π 2))
    linarith [sq_nonneg (#(shortParties π 2) - k / 2 : ℝ), Nat.cast_nonneg (α := ℝ) #(shortParties π 2)]
  · by_contra! short
    have everyone : shortParties π 2 = univ := eq_univ_of_forall fun i => mem_shortParties.2 (by simpa using short i)
    have cost := sum_le_card_nsmul univ _ _ fun i _ => short i
    simp only [everyone, card_univ, Fintype.card_fin, nsmul_eq_mul] at two cost
    linarith

theorem perfect_is_weakly_private : PerfectIsWeaklyPrivate := by
  rintro k n f π correct ⟨simulated, close⟩
  have same (x) : π.messages x = simulated (f x) := close_zero_iff.1 (statDist_le_iff.1 (close x))
  exact ⟨correct, fun x x' h => by rw [same, same, h]⟩

end CostOfPrivacy
