import OptimalRounds.LowMC.Pairs
import OptimalRounds.General.Exponentials

/-!
# The size of `τ` (Remark 10.4)

Each S-box is worth a constant number of bits in a round. A full layer of the best S-boxes is worth nearly `n / 2` bits.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Filter

theorem sq_two_rpow_neg_half (n : ℕ) : ((2 : ℝ) ^ (-n / 2 : ℝ)) ^ 2 = (1 / 2) ^ n := by
  rw [sq, ← Real.rpow_add two_pos, add_halves, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]

/-- The second term of `τ` is small, and falls exponentially. -/
theorem second_term_le {n : ℕ} (hn : 24 ≤ n) : (19 * n + 430) * (2 : ℝ) ^ (-n / 2 : ℝ) ≤ 216 * (3 / 4) ^ n := by
  have root : (2 : ℝ) ^ (-n / 2 : ℝ) ≤ 0.70711 ^ n := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [sq_two_rpow_neg_half, pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  refine (mul_le_mul_of_nonneg_left root (by positivity)).trans ?_
  clear root
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have large : (24 : ℝ) ≤ n := by exact_mod_cast hn
    have nonneg : (0 : ℝ) ≤ 0.70711 ^ n := by positivity
    rw [pow_succ, pow_succ, Nat.cast_succ]
    generalize (0.70711 : ℝ) ^ n = x at *
    linarith [mul_le_mul_of_nonneg_right large nonneg]

variable (L : LowMC)

theorem c₀_sq_le_of_rest {j : ℕ} (pos : j ≠ 0) (enough : 2 * j ≤ L.rest) : L.c₀ ^ 2 ≤ (1 / (1 - 1 / 2 ^ j)) ^ 2 := by
  have gap : (0 : ℝ) < 1 - 1 / 2 ^ j := sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two pos))
  have wider : (1 - 1 / 2 ^ j : ℝ) ≤ 1 - 1 / 2 ^ (L.rest / 2) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))) 1
  rw [c₀, ite_eq_right (by omega)]
  exact pow_le_pow_left₀ (one_div_pos.2 (gap.trans_le wider)).le (one_div_le_one_div_of_le gap wider) 2

theorem c₀_sq_le_always : L.c₀ ^ 2 ≤ 3.47 ^ 2 := by
  by_cases short : L.rest < 2
  · rw [c₀, ite_eq_left short]
  · exact (L.c₀_sq_le_of_rest one_ne_zero (by omega)).trans (by norm_num)

theorem β_pow_le_of_le {j : ℕ} (le : j ≤ L.g) : L.β ^ L.g ≤ (5 / 8) ^ j :=
  (pow_le_pow_left₀ L.β_pos.le L.β_le _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)

/-- **Remark 10.4.** With few S-boxes, the identity part is long and `c₀` is close to 1. -/
theorem τ_lt (hn : 24 ≤ L.n) : L.τ < 0.85 := by
  have second := (second_term_le hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num))
  have product {c : ℝ} (hc : L.c₀ ^ 2 ≤ c ^ 2) (j : ℕ) (le : j ≤ L.g) : L.c₀ ^ 2 * L.β ^ L.g ≤ c ^ 2 * (5 / 8) ^ j :=
    mul_le_mul hc (L.β_pow_le_of_le le) (pow_pos L.β_pos _).le (sq_nonneg c)
  have first : L.c₀ ^ 2 * L.β ^ L.g ≤ 0.63 := by
    rw [n] at hn
    obtain one | few | many : L.g ≤ 1 ∨ (2 ≤ L.g ∧ L.g ≤ 6) ∨ 7 ≤ L.g := by omega
    · exact (product (L.c₀_sq_le_of_rest (j := 10) (by omega) (by omega)) 1 L.g_pos).trans (by norm_num)
    · exact (product (L.c₀_sq_le_of_rest (j := 3) (by omega) (by omega)) 2 few.1).trans (by norm_num)
    · exact (product L.c₀_sq_le_always 7 many).trans (by norm_num)
  exact (add_le_add first second).trans_lt (by norm_num)

/-- `τ = 2 ^ (-Ω(g))`. -/
theorem τ_le_of_any_layer (hn : 24 ≤ L.n) : L.τ ≤ 2 ^ (-(L.g / 105) : ℝ) := by
  have decays : L.τ ≤ 230 * (3 / 4) ^ L.g := by
    have first := mul_le_mul L.c₀_sq_le_always
      (pow_le_pow_left₀ L.β_pos.le (L.β_le.trans (by norm_num : _ ≤ (3 / 4 : ℝ))) L.g)
      (pow_pos L.β_pos _).le (sq_nonneg _)
    have fewer : (3 / 4 : ℝ) ^ L.n ≤ (3 / 4) ^ L.g :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [n]; omega)
    rw [τ]
    linarith [second_term_le hn, (by positivity : (0 : ℝ) ≤ (3 / 4) ^ L.g)]
  refine le_of_pow_le_pow_left₀ (n := 105) (by omega) (by positivity) ?_
  have := L.τ_pos
  calc L.τ ^ 105 = (L.τ ^ 34 * L.τ) ^ 3 := by ring
    _ ≤ (0.85 ^ 34 * (230 * (3 / 4) ^ L.g)) ^ 3 := by gcongr; exact (L.τ_lt hn).le
    _ = (0.85 ^ 34 * 230) ^ 3 * ((3 / 4) ^ 3) ^ L.g := by rw [← mul_assoc, mul_pow _ (_ ^ L.g), pow_right_comm _ L.g]
    _ ≤ 1 * 2⁻¹ ^ L.g := by gcongr ?_ * ?_ ^ _ <;> norm_num
    _ = _ := by
      rw [← Real.rpow_natCast _ 105, ← Real.rpow_mul zero_le_two, neg_mul, Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num),
        Real.rpow_neg zero_le_two, Real.rpow_natCast, one_mul, inv_pow]

theorem τ_le_of_129_bits (full : L.rest = 0) (best : affineComponents L.sbox = 0) (boxes : L.g = 43) :
    L.τ ≤ 2 ^ (-53 : ℝ) := by
  have root : (2 : ℝ) ^ (-(129 : ℕ) / 2 : ℝ) ≤ 0.7072 / 2 ^ 64 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [sq_two_rpow_neg_half]; norm_num)
  rw [τ, c₀, β, best, ite_eq_left (by omega), n, full, boxes, Real.rpow_neg zero_le_two 53, ← Nat.cast_ofNat (n := 53),
    Real.rpow_natCast]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left root (by positivity))).trans (by norm_num)

/-- If an S-box is worth `3 γ` bits, then a full layer on a large block is worth nearly `γ n`, up to `n / 2`. -/
theorem τ_le_of_large_block {c γ : ℝ} (lt : c < γ) (half : γ ≤ 1 / 2) :
    ∀ᶠ n in atTop, ∀ L : LowMC, L.n = n → L.rest = 0 → L.β ≤ 2 ^ (-(3 * γ)) → L.τ ≤ 2 ^ (-(c * L.n)) := by
  obtain ⟨w, one_lt, below⟩ := exists_between (Real.one_lt_rpow one_lt_two (sub_pos.2 lt))
  filter_upwards [eventually_ge_atTop 1, eventually_natCast_le_pow one_lt,
    eventually_mul_pow_le (one_pos.trans one_lt) below 462]
  rintro _ one_le linear absorbs L rfl full worth
  have boxes : L.β ^ L.g ≤ 2 ^ (-(γ * L.n)) := (pow_le_pow_left₀ L.β_pos.le worth _).trans_eq <| by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, n, full]
    exact congrArg _ (by push_cast; ring)
  have rest : (2 : ℝ) ^ (-L.n / 2 : ℝ) ≤ 2 ^ (-(γ * L.n)) := Real.rpow_le_rpow_of_exponent_le one_le_two <| by
    linarith [mul_le_mul_of_nonneg_right half (Nat.cast_nonneg L.n)]
  calc L.τ
    _ ≤ (3.47 ^ 2 + (19 * L.n + 430)) * 2 ^ (-(γ * L.n)) := by
      rw [τ, add_mul (_ ^ 2)]
      exact add_le_add (mul_le_mul L.c₀_sq_le_always boxes (pow_pos L.β_pos _).le (sq_nonneg _))
        (mul_le_mul_of_nonneg_left rest (by positivity))
    _ ≤ (2 ^ (γ - c)) ^ L.n * 2 ^ (-(γ * L.n)) :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.one_le_cast (α := ℝ)).2 one_le]) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      exact congrArg _ (by ring)

end OptimalRounds.LowMC
