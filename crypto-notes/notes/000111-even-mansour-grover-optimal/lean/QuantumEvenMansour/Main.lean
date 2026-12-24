import QuantumEvenMansour.Statements
import QuantumEvenMansour.Bounds

/-! # The theorems

All of them follow from the two bounds on Δ(q) in `Bounds`. -/

namespace QuantumEvenMansour
open Fintype (card)

/-- A bound Δ(q) = O(δ), with δ ≥ 1 / √M, gives Adv(q) = O(δ) and Succ(q) = O(δ²). -/
theorem GapAtMost.both {n r q : ℕ} {Key : Type} [Fintype Key] [Nonempty Key] {model : Model} {C δ : ℝ}
    {k : Key → Fin (r + 1) → Block n} (h : GapAtMost model k q (C * δ)) (hC : 0 ≤ C) (guess : 1 / √(card Key) ≤ δ) :
    AdvantageAtMost model k q ((C + 1) ^ 2 * δ) ∧ KeyRecoveryAtMost model k q ((C + 1) ^ 2 * δ ^ 2) := by
  have hδ : 0 ≤ δ := le_trans (by positivity) guess
  refine ⟨(h.advantage (by positivity)).weaken ?_, fun A => (h.keyRecovery A).trans ?_⟩
  · linarith [mul_nonneg (sq_nonneg C) hδ]
  · calc _ ≤ (C * δ + δ) ^ 2 := by gcongr
      _ = _ := by ring

/-- A bound O(δ) is below ε once δ is small. -/
theorem exists_threshold (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ c > (0 : ℝ), ∀ δ, 0 ≤ δ → δ ≤ c → C * δ ≤ ε := by
  refine ⟨ε / max C 1, by positivity, fun δ nonneg small => ?_⟩
  calc _ ≤ max C 1 * (ε / max C 1) := mul_le_mul (le_max_left _ _) small nonneg (by positivity)
    _ = _ := by field_simp

/-! ## One key -/

/-- **Theorem 1.1.** Long chains cover four rounds. -/
theorem single_key : SingleKey := by
  refine ⟨(gapConstant 4 + 1) ^ 2, fun model n r q Key _ _ k hn hq hr injective => ?_⟩
  have value : q * √(eta 4 n (card Key) q) = √(n ^ 3) * q / √(card Key) := by
    rw [eta, ite_eq_right (by norm_num), ite_eq_left rfl, Real.sqrt_div (by positivity)]
    ring
  have bound := gap_of_dependent (.single hn injective) hq hr
  rw [value] at bound
  have both := bound.both (gapConstant_nonneg 4) (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.2 (one_le_pow₀ (Nat.one_le_cast.2 hn))) (Nat.one_le_cast.2 hq)) (Real.sqrt_nonneg _))
  rwa [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at both

/-- The case in which every round key is the key itself. -/
theorem repeated_key {model : Model} {r : ℕ} (hr : model.rounds 5 11 13 ≤ r) :
    ∃ c > (0 : ℝ), ∀ n q : ℕ, 1 ≤ n → 1 ≤ q → q ≤ c * √(2 ^ n) / √(n ^ 3) →
      AdvantageAtMost model (r := r) (fun (K : Block n) _ => K) q (1 / 3) := by
  obtain ⟨C, bound⟩ := single_key
  obtain ⟨c, pos, threshold⟩ := exists_threshold C (ε := 1 / 3) (by norm_num)
  refine ⟨c, pos, fun n q hn hq few => ?_⟩
  refine (bound model n r q (Block n) _ hn hq hr fun _ _ _ same => same).1.weaken (threshold _ (by positivity) ?_)
  rw [card_block, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  exact (le_div_iff₀' (by positivity)).1 few

theorem eleven_rounds : ElevenRounds := repeated_key le_rfl

theorem five_rounds : FiveRounds := repeated_key le_rfl

/-! ## Independent round keys -/

/-- **Theorem 1.2.** -/
theorem independent_keys : IndependentKeys := fun _ _ _ _ _ _ _ _ _ hs hr uniform =>
  ((gap_of_independent hs hr uniform).advantage (by positivity)).weaken (le_of_eq (by ring))

theorem independent_keys_exponent : IndependentKeysExponent := by
  intro n r q s hs hr few
  refine (independent_keys .Q2 n r q s _ _ hs hr (PMF.map_id _)).weaken ?_
  have power : (90 * q : ℝ) ^ (s + 2) ≤ (2 ^ n) ^ s := by
    refine (pow_le_pow_left₀ (by positivity) ((le_div_iff₀' (by norm_num)).1 few) _).trans_eq ?_
    rw [← Real.rpow_natCast _ (s + 2), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ s, Nat.cast_add,
      Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  calc _ = (30 * q : ℝ) ^ 2 * (12 * q / 2 ^ n) ^ s := by
        rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt (by positivity)]
    _ ≤ (30 * q : ℝ) ^ 2 * (90 * q / 2 ^ n) ^ s := by gcongr; norm_num
    _ = (1 / 3) ^ 2 * ((90 * q : ℝ) ^ (s + 2) / (2 ^ n) ^ s) := by rw [div_pow _ (2 ^ n), pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ power (by positivity))

theorem independent_keys_128 : IndependentKeys128 := by
  refine (independent_keys .Q2 128 11 (2 ^ 72) 3 _ _ (by norm_num) le_rfl (PMF.map_id _)).weaken ?_
  have root : √(12 * (2 ^ 72 : ℕ) / 2 ^ 128) ≤ 3.47 / 2 ^ 28 := Real.sqrt_le_iff.2 (by norm_num)
  calc _ ≤ 30 * (2 ^ 72 : ℕ) * (3.47 / 2 ^ 28 : ℝ) ^ 3 := by gcongr
    _ ≤ _ := by norm_num

/-! ## Two variations on the one-key theorem -/

/-- **Theorem 10.1.** Long chains cover three rounds. -/
theorem adjacent_keys : AdjacentKeys := by
  have nonneg := gapConstant_nonneg 3
  refine ⟨2 * gapConstant 3, fun model n r q Key _ _ k hq hr inner around => ?_⟩
  refine ((gap_of_dependent (.adjacent inner around) hq hr).advantage (by positivity)).weaken (le_of_eq ?_)
  rw [eta, ite_eq_left rfl, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- **Theorem 10.2.** Long chains cover six rounds. -/
theorem single_key_more_rounds : SingleKeyMoreRounds := by
  have nonneg := gapConstant_nonneg 6
  refine ⟨(gapConstant 6 + 1) ^ 2, fun model n r q Key _ _ k hq hr injective => ?_⟩
  refine ((gap_of_dependent (.singleMoreRounds injective) hq hr).weaken (mul_le_mul_of_nonneg_left ?_ nonneg)).both nonneg ?_
  · have root : √(1 + n ^ 3 * q ^ 2 / 2 ^ n) ≤ 1 + √(n ^ 3) * q / √(2 ^ n) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [show 0 ≤ √(n ^ 3) * q / √(2 ^ n) by positivity]
    rw [eta, ite_eq_right (by norm_num), ite_eq_right (by norm_num), Real.sqrt_div (by positivity), ← mul_div_assoc, mul_div_right_comm]
    gcongr
  · exact (div_le_div_of_nonneg_right (Nat.one_le_cast.2 hq) (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem full_length_keys : FullLengthKeys := by
  intro ε hε
  obtain ⟨C, bound⟩ := single_key_more_rounds
  obtain ⟨c, pos, threshold⟩ := exists_threshold C hε
  refine ⟨min 1 c / 2, by positivity, fun model n r q k hn hq hr injective few => ?_⟩
  obtain ⟨advantage, recovery⟩ := bound model n r q (Block n) k hq hr injective
  rw [card_block, Nat.cast_pow, Nat.cast_ofNat] at advantage recovery
  -- With x = n^(3/4) q / √N, the bound δ is at most x + x².
  have small : q / √(2 ^ n) * (1 + √(n ^ 3) * q / √(2 ^ n)) ≤ min 1 c := by
    have one : 1 ≤ √(√(n ^ 3)) := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (one_le_pow₀ (Nat.one_le_cast.2 hn)))
    have half : √(√(n ^ 3)) * (q / √(2 ^ n)) ≤ min 1 c / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (le_div_iff₀' (by positivity)).1 few
    have nonneg : 0 ≤ q / √(2 ^ n) := by positivity
    rw [mul_div_assoc, ← Real.sq_sqrt (Real.sqrt_nonneg (n ^ 3))]
    generalize √(√(n ^ 3)) = a, q / √(2 ^ n) = b at one half nonneg
    linarith only [half, le_mul_of_one_le_left nonneg one,
      mul_le_of_le_one_left (by positivity : 0 ≤ a * b) (by linarith only [half, min_le_left 1 c] : a * b ≤ 1)]
  rw [le_min_iff] at small
  exact ⟨advantage.weaken (threshold _ (by positivity) small.2), fun A => (recovery A).trans
    (threshold _ (sq_nonneg _) ((pow_le_of_le_one (by positivity) small.1 two_ne_zero).trans small.2))⟩

theorem short_keys : ShortKeys := by
  have large : 1 ≤ 2 * gapConstant 6 := by linarith [show 160 ≤ gapConstant 6 from le_max_left _ _]
  refine ⟨(2 * gapConstant 6 + 1) ^ 2, fun model n r q Key _ _ k hq hr injective short => ?_⟩
  have keys : (0 : ℝ) < card Key := Nat.cast_pos.2 Fintype.card_pos
  have bound : GapAtMost model k q (2 * gapConstant 6 * (q / √(card Key))) := by
    obtain many | few := le_total (card Key) (q ^ 2)
    · exact gapAtMost_one.weaken (one_le_mul_of_one_le_of_one_le large
        ((one_le_div (Real.sqrt_pos.2 keys)).2 (Real.sqrt_le_iff.2 ⟨q.cast_nonneg, by exact_mod_cast many⟩)))
    have small : (n ^ 3 * q ^ 2 / 2 ^ n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.mul_le_mul_left _ few).trans short) (by positivity)
    have root : √(eta 6 n (card Key) q) ≤ 2 / √(card Key) := by
      rw [eta, ite_eq_right (by norm_num), ite_eq_right (by norm_num), Real.sqrt_div (by positivity)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩) (Real.sqrt_nonneg _)
    exact (gap_of_dependent (.singleMoreRounds injective) hq hr).weaken
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left root q.cast_nonneg) (gapConstant_nonneg 6)).trans_eq (by ring))
  have both := bound.both (by linarith) (div_le_div_of_nonneg_right (Nat.one_le_cast.2 hq) (Real.sqrt_nonneg _))
  rwa [div_pow, Real.sq_sqrt keys.le] at both

end QuantumEvenMansour
