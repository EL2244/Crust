import ParamCounts.FamilyDefinitions
/-! The closed-form parameters meet the interpolation count. -/
open Finset
namespace SeedParamCount

lemma ratio (e s : ℕ) : ∀ κ : ℕ,
    ((e + s + 1 : ℝ) - κ * s) * (e + s + κ).choose κ ≤ (e + s + 1) * (e + κ).choose κ
  | 0 => by simp
  | κ + 1 => by
    have ih := ratio e s κ
    have a : (e + κ + 1 : ℝ) * (e + κ).choose κ = (e + (κ + 1)).choose (κ + 1) * (κ + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (e + κ) κ
    have b : (e + s + κ + 1 : ℝ) * (e + s + κ).choose κ = (e + s + (κ + 1)).choose (κ + 1) * (κ + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (e + s + κ) κ
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < κ + 1 by positivity)
    rw [mul_assoc, mul_assoc, ← a, ← b]
    push_cast
    have c := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ e + κ + 1 by positivity)
    have d : (0 : ℝ) ≤ s * κ * (s + 1) * (e + s + κ).choose κ := by positivity
    nlinarith

lemma sums (β c : ℝ) (m : ℕ) : ∑ j ∈ range (m + 1), (β - j) * (1 - c * j) =
    (m + 1) * (β - m / 2) - c * (m * (m + 1) * (3 * β - 2 * m - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- If `β = (ω + 1/2) √(n / d₀) ≤ ω A / d₀`, then `d₁ = ⌈β⌉ - 1`, `d₂ = ⌈κ d₃ (β²/3 + 1)⌉ - 1` serve. -/
theorem star_closed_form {n N A κ d₃ ω : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hκ : 1 ≤ κ) (h3 : 1 ≤ d₃) {β : ℝ}
    (hβ : β = (ω + 1 / 2) * √(n / (N - 1))) (h : β ≤ ω * A / (N - 1)) :
    Star n N A κ d₃ ω (⌈β⌉₊ - 1) (⌈κ * d₃ * (β ^ 2 / 3 + 1)⌉₊ - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hβ h
  have d0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have t1 : (1 : ℝ) ≤ d₃ := by exact_mod_cast h3
  have b0 : 0 < β := by rw [hβ]; positivity
  have b2 : d * β ^ 2 = (ω + 1 / 2) ^ 2 * n := by
    rw [hβ, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [le_div_iff₀ d0] at h
  obtain ⟨m, hm⟩ : ∃ m, ⌈β⌉₊ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 b0)).symm⟩
  obtain ⟨H, hH⟩ : ∃ H, ⌈κ * d₃ * (β ^ 2 / 3 + 1)⌉₊ = H + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 (by positivity))).symm⟩
  have m1 : (m : ℝ) < β := Nat.lt_ceil.1 (by omega)
  have m2 : β ≤ m + 1 := by exact_mod_cast Nat.ceil_le.1 hm.le
  have H2 : κ * d₃ * (β ^ 2 / 3 + 1) ≤ H + 1 := by exact_mod_cast Nat.ceil_le.1 hH.le
  rw [hm, hH, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h12 : m * d₃ ≤ H := by
    have q : β ≤ β ^ 2 / 3 + 1 := by nlinarith [sq_nonneg (β - 3 / 2)]
    have : (m * d₃ : ℝ) < H + 1 := calc
      (m * d₃ : ℝ) < β * d₃ := by gcongr
      _ = 1 * d₃ * β := by ring
      _ ≤ κ * d₃ * (β ^ 2 / 3 + 1) := by gcongr
      _ ≤ _ := H2
    have : m * d₃ < H + 1 := by exact_mod_cast this
    omega
  refine ⟨h12, ?_⟩
  have H0 : (0 : ℝ) < H + 1 := by positivity
  have C0 : (0 : ℝ) < (H + κ).choose κ := by exact_mod_cast Nat.choose_pos (by omega)
  set c : ℝ := κ * d₃ / (H + 1) with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c * (β ^ 2 / 3 + 1) ≤ 1 := by rw [hc, div_mul_eq_mul_div, div_le_one H0]; exact H2
  have key : (d : ℝ) * (H + κ).choose κ * ∑ j ∈ range (m + 1), (β - j) * (1 - c * j) ≤
      (∑ j ∈ range (m + 1), (ω * A - (d + 1 - 1) * j) * (H - d₃ * j + κ).choose κ : ℕ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_le_sum fun j hj => ?_
    have j1 : j ≤ m := Nat.le_of_lt_succ (mem_range.1 hj)
    have j2 : (j : ℝ) < β := lt_of_le_of_lt (by exact_mod_cast j1) m1
    obtain ⟨e, he⟩ : ∃ e, H = e + d₃ * j := ⟨H - d₃ * j, by
      have : d₃ * j ≤ H := by nlinarith
      omega⟩
    have r := ratio e (d₃ * j) κ
    have r' : (1 - c * j) * (H + κ).choose κ ≤ (H - d₃ * j + κ).choose κ := by
      rw [← he, show (e : ℝ) + (d₃ * j : ℕ) = H by rw [he]; push_cast; ring,
        show e = H - d₃ * j by omega] at r
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ r) H0
      rw [hc]; push_cast; field_simp
    have s : d * (β - j) ≤ (ω * A - (d + 1 - 1) * j : ℕ) := by
      have : d * j ≤ ω * A := by
        have : (d * j : ℝ) ≤ ω * A := by nlinarith
        exact_mod_cast this
      rw [Nat.add_sub_cancel, Nat.cast_sub this]; push_cast; linarith
    have s0 : 0 ≤ d * (β - j) := mul_nonneg d0.le (by linarith)
    rw [Nat.cast_mul]
    calc _ = d * (β - j) * ((1 - c * j) * (H + κ).choose κ) := by ring
      _ ≤ d * (β - j) * (H - d₃ * j + κ).choose κ := mul_le_mul_of_nonneg_left r' s0
      _ ≤ _ := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg _)
  rw [← Nat.cast_lt (α := ℝ)]
  refine lt_of_lt_of_le ?_ key
  rw [sums, Nat.cast_mul, Nat.cast_mul, Nat.cast_choose_two, mul_right_comm (d : ℝ)]
  refine mul_lt_mul_of_pos_right ?_ C0
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have s1 : (β ^ 2 + β) / 2 ≤ (m + 1) * (β - m / 2) := by nlinarith
  have s2 : m * (m + 1) * (3 * β - 2 * m - 1) / 6 ≤ β ^ 3 / 6 := by
    have := mul_nonneg m0 (sq_nonneg (β - m - 1 / 2))
    have := pow_nonneg (sub_nonneg.2 m1.le) 3
    nlinarith
  have s3 : c * (β ^ 3 / 6) ≤ β / 2 := by nlinarith [mul_le_mul_of_nonneg_left c1 b0.le, mul_nonneg c0 b0.le]
  have s4 := mul_le_mul_of_nonneg_left s2 c0
  have s5 := mul_le_mul_of_nonneg_left (show β ^ 2 / 2 ≤
    (m + 1) * (β - m / 2) - c * (m * (m + 1) * (3 * β - 2 * m - 1) / 6) by linarith) d0.le
  push_cast
  nlinarith

end SeedParamCount
