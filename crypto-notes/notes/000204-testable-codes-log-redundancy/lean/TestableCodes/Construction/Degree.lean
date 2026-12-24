import TestableCodes.Construction.Constants

/-!
# The choice of the degree (Sections 4.2 and 7.2)

The other constants can be chosen as soon as the degree `K` of the checks is large enough. For Theorem 1.1, a degree
that is exponential in `d³` will do. This is the first of the three exponentials in `C`.
-/

namespace TestableCodes
open Filter

/-- The degree `K` is **large enough** for lists of size `D` and the error `γ`. -/
structure LargeDegree (D : ℕ) (γ : ℝ) (K : ℕ) : Prop where
  /-- A heavy window often has many odd buckets. -/
  least_le : leastDegree D ≤ K
  /-- There are so many buckets that `D` errors hardly ever collide. -/
  accurate : D ^ 3 * (1 / 2 ^ K) ≤ min γ 1 / 10 ^ 9

theorem eventually_largeDegree (D : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ K in atTop, LargeDegree D γ K := by
  obtain ⟨K₀, above⟩ := exists_nat_ge (D ^ 3 / (min γ 1 / 10 ^ 9))
  filter_upwards [eventually_ge_atTop (leastDegree D), eventually_ge_atTop K₀] with K least_le large
  have power : (K₀ : ℝ) ≤ 2 ^ K := by exact_mod_cast large.trans K.lt_two_pow_self.le
  refine ⟨least_le, ?_⟩
  rw [mul_one_div, div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
  exact above.trans power

/-- The least degree is large enough for Theorem 1.1, where `γ = 1 / 10`. -/
theorem largeDegree_leastDegree {D : ℕ} (hD : 100 ≤ D) : LargeDegree D (1 / 10) (leastDegree D) := by
  have buckets : D ^ 3 * 10 ^ 10 ≤ 2 ^ leastDegree D := calc
    _ ≤ (2 ^ D) ^ 3 * 2 ^ D := Nat.mul_le_mul (Nat.pow_le_pow_left D.lt_two_pow_self.le 3)
        (le_trans (by norm_num) (Nat.pow_le_pow_right Nat.two_pos hD))
    _ = 2 ^ (4 * D) := by ring
    _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos (four_mul_le_leastDegree D)
  replace buckets : (D : ℝ) ^ 3 * 10 ^ 10 ≤ 2 ^ leastDegree D := by exact_mod_cast buckets
  refine ⟨le_rfl, ?_⟩
  rw [mul_one_div, div_le_iff₀ (by positivity), min_eq_left (by norm_num)]
  linarith

/-- For an error `γ ≥ 2 ^ -κ`, another `κ` bits are enough. -/
theorem largeDegree_leastDegree_add {D κ : ℕ} {γ : ℝ} (hD : 100 ≤ D) (hγ : 1 / 2 ^ κ ≤ γ) :
    LargeDegree D γ (leastDegree D + κ) := by
  have least : (D : ℝ) ^ 3 * (1 / 2 ^ leastDegree D) ≤ 1 / 10 ^ 9 :=
    (largeDegree_leastDegree hD).accurate.trans (by gcongr; exact min_le_right _ _)
  have error : (1 / 2 ^ κ : ℝ) ≤ min γ 1 := le_min hγ (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
  refine ⟨Nat.le_add_right _ _, ?_⟩
  calc (D : ℝ) ^ 3 * (1 / 2 ^ (leastDegree D + κ)) = D ^ 3 * (1 / 2 ^ leastDegree D) * (1 / 2 ^ κ) := by ring
    _ ≤ 1 / 10 ^ 9 * min γ 1 := by gcongr
    _ = min γ 1 / 10 ^ 9 := by ring

theorem leastDegree_le {D : ℕ} (hD : 100 ≤ D) : leastDegree D ≤ 2 ^ (2 * D ^ 3) := by
  have square : 100 * D ≤ D * D := Nat.mul_le_mul_right D hD
  have cube : 100 * (D * D) ≤ D * (D * D) := Nat.mul_le_mul_right _ hD
  calc leastDegree D
    _ ≤ 2 ^ ((D + 1) * (D + 2)) * 2 ^ ((D + 1) ^ 2 * (D + 2)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right Nat.two_pos (by linarith)

/-- With the least degree `K` for `D = 100 d`, the constant `C = 2 ^ 2 ^ K ^ 4` is triply exponential in `O (d³)`. -/
theorem triply_exponential : ∃ a : ℕ, ∀ d ≥ 1, 2 ^ 2 ^ leastDegree (100 * d) ^ 4 ≤ 2 ^ 2 ^ 2 ^ (a * d ^ 3) := by
  obtain ⟨a, exponent⟩ : ∃ a, ∀ d, 2 * (100 * d) ^ 3 * 4 = a * d ^ 3 := ⟨8000000, fun d => by ring⟩
  refine ⟨a, fun d hd => Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right Nat.two_pos ?_)⟩
  rw [← exponent, pow_mul]
  exact Nat.pow_le_pow_left (leastDegree_le (by omega)) 4

/-- With `κ` more bits, it is triply exponential in `O (d³ + κ)`. -/
theorem triply_exponential_add :
    ∃ a : ℕ, ∀ d ≥ 1, ∀ κ, 2 ^ 2 ^ (leastDegree (100 * d) + κ) ^ 4 ≤ 2 ^ 2 ^ 2 ^ (a * (d ^ 3 + κ)) := by
  refine ⟨8000004, fun d hd κ => Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right Nat.two_pos ?_)⟩
  have cube : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have degree : leastDegree (100 * d) + κ ≤ 2 ^ (2 * (100 * d) ^ 3 + κ + 1) := by
    have least := (leastDegree_le (D := 100 * d) (by omega)).trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ κ))
    have more := κ.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_left κ (2 * (100 * d) ^ 3)))
    rw [pow_succ]
    omega
  refine (Nat.pow_le_pow_left degree 4).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos (by rw [mul_pow]; omega)

end TestableCodes
