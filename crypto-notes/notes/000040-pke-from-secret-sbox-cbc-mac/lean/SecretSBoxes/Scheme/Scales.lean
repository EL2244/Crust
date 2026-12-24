import SecretSBoxes.Exponents

/-!
# From word lengths to scales

The general construction works at a *scale* `z`, the length of a pointer, and asks for security at a *level* `L`, which
means size `2 ^ L` and advantage `1 / 2 ^ L`. At each scale we use our assumption at a word length proportional to `z`.
Polynomial hardness then gives every level `q z`, and subexponential hardness gives some level `2 ^ (z / r)`.
-/

namespace SecretSBoxes.Scheme
open Filter

/-- At each large scale `z`, the claim at level `L` follows from hardness for size `2 ^ O(L + z)` at one word length
`Ω(z)`, provided that the level is well below `N`. -/
def Supplies (hard : (w M Z : ℕ) → Prop) (ρ : ℝ) (claim : (z L : ℕ) → Prop) : Prop :=
  ∃ J, 0 < J ∧ ∀ᶠ z in atTop, ∃ w, z ≤ J * w ∧
    ∀ L Z, J * (L + z) ≤ N w → 2 ^ (J * (L + z)) ≤ Z → hard w ⌊(N w : ℝ) ^ ρ⌋₊ Z → claim z L

/-- Large scales use long words. -/
theorem for_large_scales {P : ℕ → Prop} (h : ∀ᶠ w in atTop, P w) (J : ℕ) : ∀ᶠ z in atTop, ∀ w, z ≤ J * w → P w :=
  let ⟨w₀, h⟩ := eventually_atTop.1 h
  (eventually_gt_atTop (J * w₀)).mono fun _ large w long => h w (Nat.lt_of_mul_lt_mul_left (large.trans_le long)).le

variable {hard : (w M Z : ℕ) → Prop} {ρ : ℝ} {claim : (z L : ℕ) → Prop}

theorem Supplies.polynomial (h : Supplies hard ρ claim) (isHard : PolynomiallyHard hard ρ) (q : ℕ) :
    ∀ᶠ z in atTop, claim z (q * z) := by
  obtain ⟨J, -, supply⟩ := h
  have small (c : ℕ) : ∀ᶠ w : ℕ in atTop, c * w ≤ 2 ^ w := by growth
  filter_upwards [supply, for_large_scales ((isHard (J * (q + 1) * J)).and (small (J * (q + 1) * J))) J]
    with z ⟨w, long, supply⟩ large
  obtain ⟨isHard, small⟩ := large w long
  have level : J * (q * z + z) ≤ J * (q + 1) * J * w := by linarith [Nat.mul_le_mul_left (J * (q + 1)) long]
  exact supply _ _ (level.trans small) ((Nat.pow_le_pow_right two_pos level).trans (pow_mul' 2 _ w).le) isHard

theorem exists_root_le {δ : ℝ} (pos : 0 < δ) : ∃ s, 0 < s ∧ ∀ w, 2 ^ (w / s) ≤ ⌊(N w : ℝ) ^ δ⌋₊ := by
  obtain ⟨s, large⟩ := exists_nat_gt (1 / δ)
  refine ⟨s, Nat.cast_pos.1 ((one_div_pos.2 pos).trans large), fun w => Nat.le_floor ?_⟩
  have rounded : ((w / s : ℕ) : ℝ) * s ≤ w := by exact_mod_cast Nat.div_mul_le_self w s
  have exponent : ((w / s : ℕ) : ℝ) ≤ w * δ := by
    rw [div_lt_iff₀ pos] at large
    nlinarith [Nat.cast_nonneg (α := ℝ) (w / s)]
  simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast 2 w, ← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two exponent

theorem Supplies.subexponential (h : Supplies hard ρ claim) (isHard : SubexponentiallyHard hard ρ) :
    ∀ᶠ r in atTop, ∀ᶠ z in atTop, claim z (2 ^ (z / r)) := by
  obtain ⟨J, J_pos, supply⟩ := h
  obtain ⟨δ, pos, isHard⟩ := isHard
  obtain ⟨s, s_pos, root⟩ := exists_root_le pos
  -- The level is at most `2 ^ v`, which is about the square root of `N ^ (1 / s)`.
  have small (c : ℕ) : ∀ᶠ v : ℕ in atTop, J + c * (v + 1) ≤ 2 ^ v := by growth
  obtain ⟨v₀, small⟩ := eventually_atTop.1 (small (J * J * (s * 2)))
  filter_upwards [eventually_ge_atTop (J * (s * 2))] with r slow
  filter_upwards [supply, for_large_scales (isHard.and (eventually_ge_atTop (v₀ * (s * 2)))) J] with z ⟨w, long, supply⟩ large
  obtain ⟨isHard, large⟩ := large w long
  have below : z / r ≤ w / (s * 2) := calc
    _ ≤ J * w / (J * (s * 2)) := Nat.div_le_div long slow (by positivity)
    _ = _ := Nat.mul_div_mul_left _ _ J_pos
  have level : J * (2 ^ (z / r) + z) ≤ 2 ^ (w / s) := by
    have scale := long.trans (Nat.mul_le_mul_left J (Nat.lt_mul_div_succ w (show 0 < s * 2 by omega)).le)
    have twice : w / (s * 2) + w / (s * 2) ≤ w / s := by rw [← Nat.div_div_eq_div_mul]; omega
    specialize small (w / (s * 2)) ((Nat.le_div_iff_mul_le (by omega)).2 large)
    generalize w / (s * 2) = v at *
    calc _ ≤ J * (2 ^ v + J * (s * 2 * (v + 1)) * 2 ^ v) := Nat.mul_le_mul_left J <|
          Nat.add_le_add (Nat.pow_le_pow_right two_pos below) (scale.trans (Nat.le_mul_of_pos_right _ v.two_pow_pos))
      _ = (J + J * J * (s * 2) * (v + 1)) * 2 ^ v := by ring
      _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul_right _ small
      _ ≤ _ := (pow_add 2 v v).ge.trans (Nat.pow_le_pow_right two_pos twice)
  exact supply _ _ (level.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self w s)))
    (Nat.pow_le_pow_right two_pos (level.trans (root w))) isHard

end SecretSBoxes.Scheme
