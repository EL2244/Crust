import RandomLinearCodes.GeneralBound
import RandomLinearCodes.Decodability
import Shared.LinearAlgebra.Numerical

/-!
# The main theorem and its corollaries (Section 5.1)

Each is Theorem 4.1 for a choice of `ε` and `L`.
-/

open Real

namespace RandomLinearCodes

/-- To deduce one statement of high probability from another, compare the failure probabilities and then the events. -/
theorem likely_mono {Ω : Type} {μ : Law Ω} {E E' : Ω → Prop} {p p' : ℝ} (h : 1 - p ≤ μ.pr E) (hp : p ≤ p')
    (hE : ∀ ω, E ω → E' ω) : 1 - p' ≤ μ.pr E' :=
  ((sub_le_sub_left hp 1).trans h).trans (μ.pr_mono hE)

/-- A list of size `⌊1 / loss⌋` loses at most `loss` of the radius. -/
theorem radius_floor {x loss : ℝ} (hx : x ≤ 1) (pos : 0 < loss) {L : ℕ} (hL : L = ⌊loss⁻¹⌋₊) : x - loss ≤ L / (L + 1) * x := by
  have : 1 < (L + 1) * loss := (inv_lt_iff_one_lt_mul₀ pos).1 (hL ▸ Nat.lt_floor_add_one _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ## Theorem 1.1 -/

/-- **(5.1).** The step from `9.16` to `10` absorbs a sixtieth of the exponent. -/
theorem failure_le {q ε x b : ℝ} {n : ℕ} (hε : 0 < ε) (hq : 10 ^ (1 / ε) ≤ q) (hx : x ≤ -(59 / 60 * ε * n)) (hb : 0 ≤ b) :
    min 9.16 b ^ n * q ^ x ≤ 2 ^ (-n / 15 : ℝ) := by
  have q_ge : 1 ≤ q := (one_le_rpow (by norm_num) (by positivity)).trans hq
  have field : q ^ x ≤ (10 ^ (-59 / 60 : ℝ)) ^ n :=
    calc q ^ x ≤ q ^ (-(59 / 60 * ε * n)) := rpow_le_rpow_of_exponent_le q_ge hx
      _ ≤ (10 ^ (1 / ε)) ^ (-(59 / 60 * ε * n)) := rpow_le_rpow_of_nonpos (by positivity) hq (neg_nonpos.2 (by positivity))
      _ = _ := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num)]
          congr 1
          field_simp
  calc _ ≤ (9.16 : ℝ) ^ n * (10 ^ (-59 / 60 : ℝ)) ^ n :=
        mul_le_mul (pow_le_pow_left₀ (le_min (by norm_num) hb) (min_le_left _ _) n) field (rpow_nonneg (by linarith) _)
          (pow_nonneg (by norm_num) n)
    _ ≤ (2 ^ (-1 / 15 : ℝ)) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by numerical) (by numerical) n
    _ = _ := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two]
        congr 1
        ring

theorem one_alphabet_for_all_lists : OneAlphabetForAllLists := by
  intro F _ _ _ n k R ε k_pos hk hε gap hq
  have hR := rate_pos k_pos hk
  by_cases long : (120 / ε) ^ 2 ≤ n
  · -- Apply Theorem 4.1 with a slightly smaller `ε`. The list size `L₀` then brings the radius all the way to `1 - R - ε`.
    let L₀ := ⌊120 / ε⌋₊
    have L₀_pos : 1 ≤ L₀ := Nat.floor_pos.2 ((one_le_div hε).2 (by linarith))
    have L₀_le : L₀ ≤ ε * n / 120 :=
      calc (L₀ : ℝ) ≤ 120 / ε := Nat.floor_le (by positivity)
        _ = ε * (120 / ε) ^ 2 / 120 := by field_simp
        _ ≤ _ := by gcongr
    refine likely_mono (general_bound F n k L₀ R (119 / 120 * ε) k_pos hk (by linarith) (by linarith) L₀_pos)
      (failure_le hε hq (by linarith) (by positivity)) fun C decodable L hL _ => ?_
    obtain small | large := le_total L L₀
    · exact (decodable L hL small).smaller_radius (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · refine ((decodable L₀ L₀_pos le_rfl).larger_list large).smaller_radius ?_
      calc L / (L + 1) * (1 - R - ε) ≤ 1 - R - ε :=
            mul_le_of_le_one_left (by linarith) ((div_le_one (by positivity)).2 (by linarith))
        _ = 1 - R - 119 / 120 * ε - ε / 120 := by ring
        _ ≤ _ := radius_floor (by linarith) (by positivity) (by rw [inv_div])
  · simp only [long, or_false]
    obtain tiny | pos := Nat.eq_zero_or_pos ⌊ε * n / 60⌋₊
    · -- There is no list size to consider.
      rw [Law.pr_eq_one _ fun C L hL small => absurd (Nat.le_floor small) (by omega)]
      exact sub_le_self _ (by positivity)
    · have := Nat.floor_le (show 0 ≤ ε * n / 60 by positivity)
      exact likely_mono (general_bound F n k _ R ε k_pos hk hε gap pos) (failure_le hε hq (by linarith) (by positivity))
        fun C decodable L hL small => decodable L hL (Nat.le_floor small)

/-! ## Near capacity -/

/-- The list size of Corollary 1.2 loses at most the remaining `(1 - η) ε` of the gap. -/
theorem radius_near_capacity {R ε η : ℝ} {L : ℕ} (hε : 0 < ε) (gap : ε < 1 - R) (hη : η < 1)
    (hL : L = ⌈(1 - R - ε) / ((1 - η) * ε)⌉₊) : 1 ≤ L ∧ 1 - R - ε ≤ L / (L + 1) * (1 - R - η * ε) := by
  have rest : 0 < (1 - η) * ε := mul_pos (sub_pos.2 hη) hε
  have : 1 - R - ε ≤ L * ((1 - η) * ε) := (div_le_iff₀ rest).1 (hL ▸ Nat.le_ceil _)
  refine ⟨hL ▸ Nat.ceil_pos.2 (div_pos (sub_pos.2 gap) rest), ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem near_capacity : NearCapacity := by
  intro F _ _ _ n k L R ε η k_pos hk hε gap η_pos hη hL hq hn
  obtain ⟨L_pos, radius⟩ := radius_near_capacity hε gap hη hL
  have pos := mul_pos η_pos hε
  rw [div_le_iff₀ pos] at hn
  exact likely_mono (one_alphabet_for_all_lists F n k R (η * ε) k_pos hk pos ((mul_lt_of_lt_one_left hε hη).trans gap) hq)
    le_rfl fun C decodable => (decodable L L_pos (.inl (by linarith))).smaller_radius radius

/-- The even split `η = 1/2`. -/
theorem both_at_once : BothAtOnce := by
  intro F _ _ _ n k R ε k_pos hk hε gap hq hn
  have hR := rate_pos k_pos hk
  let L := ⌈(1 - R - ε) / ((1 - 1 / 2) * ε)⌉₊
  have short : L ≤ 2 / ε :=
    calc (L : ℝ) ≤ (1 - R - ε) / ((1 - 1 / 2) * ε) + 1 := (Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))).le
      _ = (2 - 2 * R - ε) / ε := by field_simp; ring
      _ ≤ 2 / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have field : (10 : ℝ) ^ (1 / (1 / 2 * ε)) = 100 ^ (1 / ε) := by
    rw [show 1 / (1 / 2 * ε) = (2 : ℕ) * (1 / ε) by push_cast; field_simp, rpow_mul (by norm_num), rpow_natCast]
    norm_num
  have length : 60 * L / (1 / 2 * ε) ≤ n :=
    calc 60 * L / (1 / 2 * ε) ≤ 60 * (2 / ε) / (1 / 2 * ε) := by gcongr
      _ = 240 / ε ^ 2 := by field_simp; ring
      _ ≤ n := hn
  exact likely_mono (near_capacity F n k L R ε (1 / 2) k_pos hk hε gap (by norm_num) (by norm_num) rfl (field ▸ hq) length)
    le_rfl fun C decodable => (decodable.larger_list (Nat.cast_le.1 (short.trans (Nat.le_ceil _)))).listDecodable
      (k_pos.trans_le (dim_le_length hk (by linarith)))

theorem example_achieved : ExampleAchieved := by
  intro F _ _ _ n k hn hq long
  have length : (43200 : ℝ) ≤ n := by exact_mod_cast long
  rw [show (0.45 : ℝ) = 1 - 1 / 2 - 1 / 20 by norm_num]
  refine near_capacity F n k 18 (1 / 2) (1 / 20) (1 / 2) (by omega) (by rw [hn]; push_cast; ring) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (le_trans (by norm_num) length)
  · exact (Nat.ceil_natCast (R := ℝ) 18).symm.trans (congrArg _ (by norm_num))
  · rw [hq, Nat.cast_pow, Nat.cast_ofNat]
    numerical

/-! ## When almost every symbol is wrong -/

/-- The failure probability in Corollary 1.3, from `h(ρ) ≤ ρ log₂(e / ρ)`. -/
theorem failure_le_of_high_noise {q γ x : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1) (hq : (5 / γ) ^ 9 ≤ q)
    (hx : x ≤ -(8 / 27 * γ * n)) : min 9.16 (16 ^ binaryEntropy (2 / 3 * γ)) ^ n * q ^ x ≤ 2 ^ (-(3 * γ * n / 4)) := by
  have q_ge : 1 ≤ q := (one_le_pow₀ ((one_le_div h0).2 (by linarith))).trans hq
  have q_pos : 0 < q := one_pos.trans_le q_ge
  have field : 9 * (log 5 - log γ) ≤ log q := by
    simpa only [log_pow, log_div (by norm_num : (5 : ℝ) ≠ 0) h0.ne', Nat.cast_ofNat] using log_le_log (by positivity) hq
  have entropy := binaryEntropy_mul_log_two_le (p := 2 / 3 * γ) (by linarith)
  rw [log_mul (by norm_num) h0.ne'] at entropy
  have constants : 8 / 3 * (1 - log (2 / 3) - log 5) ≤ -(3 / 4 * log 2) := by numerical
  have per_position : 4 * log 2 * binaryEntropy (2 / 3 * γ) - 8 / 27 * γ * log q ≤ -(3 / 4 * γ * log 2) := by
    linarith [mul_le_mul_of_nonneg_left field h0.le, mul_le_mul_of_nonneg_left constants h0.le]
  calc _ ≤ (16 ^ binaryEntropy (2 / 3 * γ)) ^ n * q ^ (-(8 / 27 * γ * n)) :=
        mul_le_mul (pow_le_pow_left₀ (le_min (by norm_num) (by positivity)) (min_le_right _ _) n)
          (rpow_le_rpow_of_exponent_le q_ge hx) (by positivity) (by positivity)
    _ ≤ _ := by
        rw [rpow_def_of_pos q_pos, rpow_def_of_pos two_pos, rpow_def_of_pos (by norm_num), ← exp_nat_mul, ← exp_add, exp_le_exp,
          show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, Nat.cast_ofNat]
        linarith [mul_le_mul_of_nonneg_left per_position n.cast_nonneg]

theorem high_noise : HighNoise := by
  intro F _ _ _ n k R γ k_pos hk h0 h1 hR hq hn
  let L := ⌊3 / γ⌋₊
  have L_pos : 1 ≤ L := Nat.floor_pos.2 ((one_le_div h0).2 (by linarith))
  have L_le : L ≤ γ * n / 27 :=
    calc (L : ℝ) ≤ 3 / γ := Nat.floor_le (by positivity)
      _ = γ * (81 / γ ^ 2) / 27 := by field_simp; ring
      _ ≤ _ := by gcongr
  have general := general_bound F n k L R (2 / 3 * γ - R) k_pos hk (by linarith) (by linarith) L_pos
  rw [add_sub_cancel] at general
  refine likely_mono general (failure_le_of_high_noise h0 h1 hq ?_) fun C decodable => (decodable L L_pos le_rfl).smaller_radius ?_
  · linarith [mul_le_mul_of_nonneg_right hR n.cast_nonneg]
  · exact le_trans (by linarith) (radius_floor (loss := γ / 3) (by linarith) (by positivity) (by rw [inv_div]))

end RandomLinearCodes
