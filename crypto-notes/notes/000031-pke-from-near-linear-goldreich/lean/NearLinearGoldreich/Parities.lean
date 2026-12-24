import NearLinearGoldreich.Parities.OneLength
import NearLinearGoldreich.Parities.Translation

/-! # From one-wayness to pseudorandom parities (Section 7)

A distinguisher for many parities with one noise bit gives a list of keys that contains the secret, even if its advantage
is tiny (`Recovery.list_of_keys`). Either assumption supplies the noisy parities that this reduction reads, and a way to
pick the secret from the list. -/

noncomputable section
namespace NearLinearGoldreich
open Filter Pke Recovery

variable {r : ℕ}

/-- For large v, half of v^(-ξ/4) is at least four times v^(-ξ/3), and at least 1/v. -/
theorem eventually_bias_gap (hr : 1 < r) : ∀ᶠ v : ℕ in atTop, ∀ {b b₀ : ℝ}, 0 < b → b ^ (3 * r) * v ≤ 1 →
    (v : ℝ) ^ (-(1 / r : ℝ) / 4) ≤ 2 * b₀ → 4 * b ≤ b₀ ∧ 1 ≤ b₀ * v := by
  have grows := (tendsto_rpow_atTop (y := ((12 * r : ℕ) : ℝ)⁻¹) (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop 8] with v large b b₀ pos low high
  -- All three numbers are powers of x = v^(ξ/12).
  have power := Real.rpow_inv_natCast_pow v.cast_nonneg (show 12 * r ≠ 0 by omega)
  rw [show -(1 / r : ℝ) / 4 = -(((12 * r : ℕ) : ℝ)⁻¹ * (3 : ℕ)) by push_cast; ring, Real.rpow_neg v.cast_nonneg,
    Real.rpow_mul_natCast v.cast_nonneg] at high
  rw [Function.comp_apply] at large
  generalize (v : ℝ) ^ ((12 * r : ℕ) : ℝ)⁻¹ = x at large high power
  rw [← power] at low ⊢
  have cube : 0 < x ^ 3 := by positivity
  replace high : 1 ≤ 2 * b₀ * x ^ 3 := (inv_le_iff_one_le_mul₀ cube).1 high
  replace low : b * x ^ 4 ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (show 3 * r ≠ 0 by omega)).1 (le_of_eq_of_le (by ring) low)
  have step : 8 * x ^ 3 ≤ x ^ 4 := by linarith [mul_le_mul_of_nonneg_right large cube.le]
  have gap : 4 * b ≤ b₀ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left step pos.le]) cube
  have top : 8 * x ^ 3 ≤ x ^ (12 * r) := step.trans (pow_le_pow_right₀ (by linarith) (by omega))
  exact ⟨gap, by linarith [mul_le_mul_of_nonneg_left top (show 0 ≤ b₀ by linarith)]⟩

theorem two_pow_le_outputs (hr : 1 < r) (v : ℕ) : 2 ^ (v + 2 * (surplus r v / 2)) ≤ outputs (1 / r) v := by
  rw [outputs, ← surplus_eq_floor hr]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- For large v, the table of the predicate has at most v^(ξ/4) entries. -/
theorem eventually_table_le {δ : ℝ} (pos : 0 < δ) (k₀ : ℝ) :
    ∀ᶠ v : ℕ in atTop, ∀ {k : ℕ}, k ≤ max k₀ (δ * Real.logb 2 v) → (2 : ℝ) ^ k ≤ v ^ δ := by
  have grows := ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).const_mul_atTop pos
  filter_upwards [grows.eventually_ge_atTop k₀, eventually_gt_atTop 0] with v large hv k arity
  rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  exact arity.trans (max_le large le_rfl)

theorem parities_of_localFunction (hr : 1 < r) (h : LocalFunctionAssumption (1 / r)) : Parities r := by
  obtain ⟨k₀, k, M, P, shape, oneWay⟩ := h
  obtain ⟨c, hard⟩ := hard_of_oneWay
  refine fun A => ⟨(A + 1) * 3, ?_⟩
  filter_upwards [shape, oneWay ((A + 1) * 12), eventually_room hr A, eventually_bias_gap hr,
    eventually_table_le (δ := 1 / r / 4) (by positivity) k₀, eventually_gt_atTop c]
  intro v ⟨⟨many, few⟩, arity⟩ oneWay room gap table hc m K b address pointers pos low
  rw [pow_mul] at oneWay pointers
  replace oneWay := inv_of_oneWay oneWay
  replace table := table arity
  have hv : 1 ≤ v := by omega
  have short : (2 : ℝ) ^ k v ≤ v := table.trans <| Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 hv) <| by
    linarith [Nat.cast_inv_le_one (α := ℝ) r, one_div (r : ℝ)]
  -- The predicate is not constant, so there is a parity inside it with bias at least 2^-k.
  obtain ⟨_, e, g, ν, inside, biased⟩ := parity_inside_predicate (varies_of_oneWay oneWay)
  have nonneg : 0 ≤ bias ν := (pos_of_mul_pos_left (one_pos.trans_le biased) (by positivity)).le
  have high : (v : ℝ) ^ (-(1 / r : ℝ) / 4) ≤ bias ν := by
    rw [neg_div, Real.rpow_neg v.cast_nonneg, inv_le_iff_one_le_mul₀ (by positivity)]
    exact biased.trans (mul_le_mul_of_nonneg_left table nonneg)
  exact hard inside room (hc.le.trans room.key) (Nat.pow_le_pow_right hv A.le_succ)
    (le_trans (mod_cast short) room.key) address pointers pos (gap pos low (by linarith))
    ((two_pow_le_outputs hr v).trans many) few oneWay

theorem parities_of_sparseLpn (hr : 1 < r) (h : SparseLpnAssumption (1 / r)) : Parities r := by
  obtain ⟨k₀, k, M, η, shape, hidden⟩ := h
  refine fun A => ⟨(A + k₀ + 1) * 3, ?_⟩
  filter_upwards [shape, hidden ((A + k₀ + 1) * 13), eventually_room hr (A + k₀), eventually_bias_gap hr, eventually_gt_atTop 0]
  intro v ⟨⟨many, few⟩, ⟨nonempty, arity⟩, high, le⟩ hidden room gap hv m K b address pointers pos low
  have pow {i : ℕ} (le : i ≤ A + k₀ + 1) : v ^ i ≤ v ^ (A + k₀ + 1) := Nat.pow_le_pow_right hv le
  obtain ⟨k', hk⟩ : ∃ k', k v = k' + 1 := ⟨k v - 1, by omega⟩
  rw [pow_mul] at hidden pointers
  rw [hk] at hidden arity
  generalize v ^ (A + k₀ + 1) = W at hidden pointers room pow
  have size : 2 ^ W ^ 12 + M v ≤ 2 ^ W ^ 13 := by
    have big : 1 < W := by have := room.large.trans room.key; omega
    have := (room.input few).trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right big.le (show 10 ≤ 12 by omega)))
    have : 2 ^ W ^ 12 * 2 ≤ 2 ^ W ^ 13 := Nat.pow_le_pow_right two_pos (Nat.pow_lt_pow_right big (show 12 < 13 by omega))
    omega
  have biased : 0 < 1 - 2 * η v := lt_of_lt_of_le (by positivity) high
  obtain ⟨N, _, _, ν, close, hidden⟩ := exists_hidden hidden size (by linarith) (by linarith)
  exact room.hard_of_hidden (pow (by omega)) (arity.trans (pow (by omega))) address pointers pos (gap pos low (high.trans close))
    ((two_pow_le_outputs hr v).trans many) few hidden

/-- **Proposition 6.5,** for ξ = 1/r. Either assumption gives pseudorandom noisy parities. -/
theorem parities_of_assumption (hr : 1 < r) (h : LocalFunctionAssumption (1 / r) ∨ SparseLpnAssumption (1 / r)) : Parities r :=
  h.elim (parities_of_localFunction hr) (parities_of_sparseLpn hr)

end NearLinearGoldreich
