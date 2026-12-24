import SecretSBoxes.Scheme.Hint
import SecretSBoxes.Scheme.LookupMatrix
import SecretSBoxes.Scheme.Scales
import SecretSBoxes.Scheme.ShallowFunction

/-!
# Fitting the requirements to the general construction (Section 8.4)

At the scale `z` the construction needs a matrix with `2 ^ (U z)` columns, so the sum of products must withstand about the
`U`-th power of its length in examples. The constant `U` depends on the setting. It has to grow with the number `K` of factors,
but only like `K ^ ε`.
-/

namespace SecretSBoxes.Scheme
open Filter Generic

/-- For every `K` there is a setting `j` that allows `K` factors and has `U = O(K ^ (1 / x))`. -/
theorem exists_setting (κ j₀ : ℕ) {x : ℕ} {ε : ℝ} (fine : 1 ≤ ε * x) : ∃ C : ℕ, ∀ K : ℕ, 0 < K →
    ∃ j ≥ j₀, K ≤ 2 ^ (x * (E κ * j + 3)) ∧ 2 ^ j ≤ U κ j ∧ U κ j ≤ C * (K : ℝ) ^ ε := by
  have x_pos : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; norm_num at fine)
  have E_pos : 0 < E κ := by unfold E; cases segments κ <;> simp [exponent]
  refine ⟨2 ^ ((j₀ + 1) * E κ), fun K K_pos => ?_⟩
  have above := Nat.lt_mul_div_succ (Nat.log 2 K) (Nat.mul_pos x_pos E_pos)
  have below := Nat.div_mul_le_self (Nat.log 2 K) (x * E κ)
  generalize Nat.log 2 K / (x * E κ) = q at *
  refine ⟨j₀ + 1 + q, by omega, ?_, Nat.le_self_pow E_pos.ne' _, ?_⟩
  · exact (Nat.lt_pow_succ_log_self one_lt_two K).le.trans
      (Nat.pow_le_pow_right two_pos (by linarith [Nat.zero_le (x * E κ * j₀)]))
  have power : (2 ^ (q * E κ)) ^ x ≤ K := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (by linarith)).trans (Nat.pow_log_le_self 2 K_pos.ne')
  have root : ((2 ^ (q * E κ) : ℕ) : ℝ) ≤ (K : ℝ) ^ ε := by
    refine le_of_pow_le_pow_left₀ x_pos.ne' (Real.rpow_nonneg K.cast_nonneg ε) ?_
    rw [← Real.rpow_natCast (_ ^ ε), ← Real.rpow_mul K.cast_nonneg]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 K_pos) fine)
    rw [Real.rpow_one]
    exact_mod_cast power
  rw [U, ← pow_mul, add_mul _ q, pow_add, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left root (Nat.cast_nonneg _)

variable {K t : ℕ} {ρ : ℝ}

/-- One bound on `ρ` leaves enough samples for both requirements. -/
theorem enough_samples {ε : ℝ} {U C ρ₀ : ℕ} (pos : 0 < ε) (K_pos : 0 < K) (t_pos : 0 < t) (U_le : U ≤ C * (K : ℝ) ^ ε)
    (enough : (35 * C + ρ₀ + 1) * t * (K : ℝ) ^ ε ≤ ρ) : (35 * U * t : ℕ) ≤ ρ ∧ ρ₀ ≤ ρ := by
  have one_le : 1 ≤ t * (K : ℝ) ^ ε :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 t_pos) (Real.one_le_rpow (Nat.one_le_cast.2 K_pos) pos.le)
  have sums := mul_le_mul_of_nonneg_right U_le t.cast_nonneg
  have labels := mul_le_mul_of_nonneg_left one_le ρ₀.cast_nonneg
  push_cast
  constructor <;> linarith [ρ₀.cast_nonneg (α := ℝ), mul_nonneg (U.cast_nonneg (α := ℝ)) t.cast_nonneg]

/-- **Lemma 7.6.** The first requirement supplies the matrix and the shallow function, at a word length for which the sum of
products has length about `2 ^ (z / 2)`. -/
theorem sums_supply {U ω W e : ℕ} (c : ℕ) (K_pos : 0 < K) (t_pos : 0 < t) (factors : K ≤ 2 ^ e) (depth : e < W)
    (width : 4 ≤ W) (ω_pos : 0 < ω) (ω_le : ω ≤ U) (enough : (35 * U * t : ℕ) ≤ ρ) :
    Supplies (Requirements K t c) ρ fun z L =>
      LookupMatrix (U * z) K z z (L + ω * z) ∧ ShallowWeakPrf (U * z) (W * z) W L := by
  refine ⟨22 * 57 * U + 5 * t, by omega, (eventually_ge_atTop ((K + e + 4) * (2 * t + 1))).mono fun z large => ?_⟩
  replace large := (Nat.le_div_iff_mul_le (2 * t).succ_pos).2 large
  have above := Nat.lt_mul_div_succ z (2 * t).succ_pos
  have below := Nat.div_mul_le_self z (2 * t + 1)
  simp only [Nat.succ_eq_add_one] at large above
  generalize z / (2 * t + 1) = w at *
  have w_le : w ≤ t * w := Nat.le_mul_of_pos_left _ t_pos
  have t_le : t ≤ t * w := Nat.le_mul_of_pos_right _ (by omega)
  replace above : z ≤ 5 * t * w := by linarith
  replace below : w + 2 * (t * w) ≤ z := by linarith
  refine ⟨w, above.trans (Nat.mul_le_mul_right w (by omega)), fun L Z low room ⟨unpredictable, _⟩ => ?_⟩
  have mono {a b : ℕ} (le : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos le
  have z_le : z ≤ U * z := Nat.le_mul_of_pos_left _ (by omega)
  have slack : ω * z ≤ U * z := Nat.mul_le_mul_right _ ω_le
  have level : (L + 57 * (U * z)) * 22 ≤ (22 * 57 * U + 5 * t) * (L + z) := by
    linarith [Nat.le_mul_of_pos_left L (show 0 < U by omega), Nat.zero_le (t * (L + z)), Nat.zero_le L]
  have sum : PseudorandomSum K z (2 ^ (4 * (U * z) + 3)) (L + 57 * (U * z)) := by
    refine pseudorandomSum_of_unpredictable unpredictable K_pos (by omega) ?products (by omega) ?examples (mono (by omega))
      (((pow_mul _ _ _).ge.trans (mono level)).trans room)
    case products => calc
      _ ≤ N w * N w ^ t * N w ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 ^ (w + 2 * (t * w)) := by unfold N; ring
      _ ≤ _ := mono below
    case examples =>
      refine le_trans ?_ (floor_N_rpow_mono w enough)
      rw [floor_N_rpow_natCast, ← pow_mul]
      exact mono (by linarith [Nat.mul_le_mul_left U above, show 1 ≤ U * z by omega])
  exact ⟨sum.lookupMatrix ((pow_add 2 _ _).ge.trans (mono (by omega))) (mono (by omega)) (factors.trans (mono (by omega)))
      (mono (a := 2) (by omega)) (by rw [← pow_mul, ← pow_add]; exact mono (by omega)),
    sum.shallowWeakPrf factors depth (by omega) z_le (le_trans (by omega) (Nat.mul_le_mul_right z width)) (by omega)⟩

/-- The second requirement supplies the hint problem, at another word length. It needs only a fixed power of `N` in samples. -/
theorem labels_supply (c : ℕ) : ∃ ρ₀ : ℕ, ∀ (K t W : ℕ) (ρ : ℝ), ρ₀ ≤ ρ →
    Supplies (Requirements K t c) ρ fun z L => HintIsHard ((W + 1) * z) L := by
  obtain ⟨a, a_pos, hint⟩ := hint_problem_is_hard c
  obtain ⟨w₀, hint⟩ := eventually_atTop.1 hint
  refine ⟨a + c + 2, fun K t W ρ enough => ⟨(a + 1) * (W + 1), by positivity, ?_⟩⟩
  filter_upwards [eventually_ge_atTop ((w₀ + a) * a)] with z large
  have z_le : z ≤ (W + 1) * z := Nat.le_mul_of_pos_left _ W.succ_pos
  replace large := (Nat.le_div_iff_mul_le a_pos).2 (large.trans z_le)
  have above := Nat.lt_mul_div_succ ((W + 1) * z) a_pos
  have below := Nat.mul_div_le ((W + 1) * z) a
  generalize (W + 1) * z / a = w at *
  replace above : (W + 1) * z ≤ (a + 1) * w := by linarith [show a ≤ w by omega]
  refine ⟨w, (z_le.trans above).trans (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ W.succ_pos)),
    fun L Z low room ⟨_, labels⟩ => ?_⟩
  have level : a * (L + (W + 1) * z) + L ≤ (a + 1) * (W + 1) * (L + z) := by
    linarith [Nat.zero_le ((a + 1) * W * L), Nat.zero_le ((W + 1) * z)]
  exact hint w (by omega) _ L _ Z below above (by omega) ((floor_N_rpow_natCast w _).ge.trans (floor_N_rpow_mono w enough))
    ((Nat.pow_le_pow_right two_pos (by omega)).trans room) labels

end SecretSBoxes.Scheme
