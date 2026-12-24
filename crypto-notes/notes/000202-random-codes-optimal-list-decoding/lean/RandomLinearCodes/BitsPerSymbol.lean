import RandomLinearCodes.UpperBounds
import RandomLinearCodes.LowerBounds

/-!
# The constant in the number of bits (end of Section 5)

As `ε → 0`, the volume bound asks for `h(R) / ε` bits per symbol, and Theorem 4.1 gets by with `4 / η` times as many.
-/

open Filter Real Topology

namespace RandomLinearCodes

theorem tendsto_binaryEntropy (R η : ℝ) : Tendsto (fun ε => binaryEntropy (R + η * ε)) (𝓝 0) (𝓝 (binaryEntropy R)) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem bits_needed : BitsNeeded := by
  intro R β h0 h1 hβ
  obtain ⟨slack, pos, hβ⟩ : ∃ s > 0, β + s < binaryEntropy R := ⟨(binaryEntropy R - β) / 2, by linarith, by linarith⟩
  -- For small `ε`, the bound `Ω(1/ε)` already gives `2 / q ≤ slack`.
  have crude : ∀ᶠ ε in 𝓝 (0 : ℝ), (logb 2 (2 / slack) + R) * ε < R * (1 - R) :=
    (tendsto_id.const_mul _).eventually (gt_mem_nhds (by simpa using mul_pos h0 (sub_pos.2 h1)))
  simp only [eventually_nhdsWithin_iff, Set.mem_Ioi]
  filter_upwards [gt_mem_nhds (sub_pos.2 h1), (tendsto_binaryEntropy R 1).eventually (lt_mem_nhds hβ), crude]
    with ε gap entropy crude hε
  obtain ⟨c, c_pos, long⟩ := symbols_must_be_long R ε h0 hε gap
  obtain ⟨c', c'_pos, volume⟩ := largeAlphabet_of_short_lists h0 hε rfl (by linarith)
  refine ⟨min c c', lt_min c_pos c'_pos, ?_⟩
  filter_upwards [long, volume] with n long volume q L code short
  have short {d : ℝ} (h : min c c' ≤ d) : (L : ℝ) ≤ 2 ^ (d * n) :=
    short.trans (rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right h n.cast_nonneg))
  have q_pos : (0 : ℝ) < q := Nat.cast_pos.2 (two_pos.trans_le (code.nontrivial h0).2)
  have : 2 / q ≤ slack := by
    rw [div_le_iff₀' q_pos, ← div_le_iff₀ pos, ← logb_le_logb one_lt_two (by positivity) q_pos]
    exact le_trans ((le_div_iff₀ hε).2 (by linarith)) (long q L code (short (min_le_left _ _)))
  rw [one_mul] at entropy
  rw [div_le_iff₀' hε]
  linarith [le_of_max_le_right (volume q L (sub_sub 1 R ε ▸ code) (short (min_le_right _ _))).2]

/-- With `b > 4 h(R + ε) / ε` bits per symbol or more, the failure probability of Theorem 4.1 tends to 0. -/
theorem eventually_decodable {R ε b p : ℝ} {L : ℕ} (hR : 0 < R) (hε : 0 < ε) (gap : ε < 1 - R) (hL : 1 ≤ L)
    (hb : 4 * binaryEntropy (R + ε) < ε * b) (hp : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], b ≤ logb 2 (Fintype.card F) →
      p ≤ (randomLinearCode F n ⌈R * n⌉₊).pr fun C =>
        AvgRadiusDecodable (C : Set (Fin n → F)) (L / (L + 1) * (1 - R - ε)) L := by
  have long {a : ℝ} (ha : 0 < a) (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ a * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop x
  filter_upwards [long hε (L + 1), long (sub_pos.2 hb) ((L + 1) * b - logb 2 (1 - p)), long one_pos 1]
    with n h₁ h₂ h₃ F _ _ _ bits
  have n_pos : (0 : ℝ) < n := by linarith
  have k_pos : 0 < ⌈R * n⌉₊ := Nat.ceil_pos.2 (by positivity)
  have k_lt := Nat.ceil_lt_add_one (show 0 ≤ R * n by positivity)
  generalize ⌈R * n⌉₊ = k at k_pos k_lt ⊢
  -- Rounding raises the rate to `k / n`. The excess is taken out of `ε`.
  have above : k / n < R + ε := (div_lt_iff₀ n_pos).2 (by linarith [L.cast_nonneg (α := ℝ)])
  have general := general_bound F n k L (k / n) (R + ε - k / n) k_pos (by field_simp) (sub_pos.2 above) (by linarith) hL
  rw [add_sub_cancel, sub_mul, div_mul_cancel₀ _ n_pos.ne', show 1 - k / n - (R + ε - k / n) = 1 - R - ε by ring] at general
  rw [← sub_sub_cancel 1 p]
  refine likely_mono general ?_ fun C decodable => decodable L hL le_rfl
  have q_ge : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.2 Fintype.card_pos
  generalize (Fintype.card F : ℝ) = q at q_ge bits ⊢
  have q_pos := one_pos.trans_le q_ge
  calc _ ≤ (16 ^ binaryEntropy (R + ε)) ^ n * q ^ (L + 1 - ε * n) :=
        mul_le_mul (pow_le_pow_left₀ (le_min (by norm_num) (by positivity)) (min_le_right _ _) n)
          (rpow_le_rpow_of_exponent_le q_ge (by linarith)) (by positivity) (by positivity)
    _ ≤ 1 - p := by
        rw [← logb_le_logb one_lt_two (by positivity) (sub_pos.2 hp), logb_mul (by positivity) (by positivity), logb_pow,
          logb_rpow_eq_mul_logb_of_pos q_pos, logb_rpow_eq_mul_logb_of_pos (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
          logb_two_two_pow, Nat.cast_ofNat]
        linarith [mul_le_mul_of_nonpos_left bits (sub_nonpos.2 h₁)]

theorem bits_sufficient : BitsSufficient := by
  intro R η β h0 h1 η_pos hη hβ
  simp only [eventually_nhdsWithin_iff, Set.mem_Ioi]
  filter_upwards [gt_mem_nhds (sub_pos.2 h1), ((tendsto_binaryEntropy R η).const_mul (4 / η)).eventually (gt_mem_nhds hβ)]
    with ε gap entropy hε p hp
  obtain ⟨L_pos, radius⟩ := radius_near_capacity hε gap hη rfl
  have enough : 4 * binaryEntropy (R + η * ε) < η * ε * (β / ε) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ η_pos] at entropy
    exact entropy.trans_eq (by field_simp)
  filter_upwards [eventually_decodable h0 (mul_pos η_pos hε) ((mul_lt_of_lt_one_left hε hη).trans gap) L_pos enough hp]
    with n likely F _ _ _ bits
  exact (likely F bits).trans (Law.pr_mono _ fun C decodable => decodable.smaller_radius radius)

end RandomLinearCodes
