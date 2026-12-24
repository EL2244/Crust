import Mathlib
/-!
# The parameters (Section 8.2)

The numbers that the proof of Theorem 8.3 uses, with all the arithmetic about them.
-/
noncomputable section
namespace DenseCNF.Criterion

/-- The situation that Theorem 8.3 rules out: depth `2 ^ h` and size `2 ^ w`, with `L ≥ 2¹¹ β h⁶ w⁴ / μ`. -/
structure Parameters (L β μ : ℝ) where
  (h w : ℕ)
  one_le_β : 1 ≤ β
  μ_pos : 0 < μ
  μ_le_one : μ ≤ 1
  two_le_h : 2 ≤ h
  h_le_w : h ≤ w
  large : 2 ^ 11 * h ^ 6 * w ^ 4 ≤ L * μ / β

namespace Parameters
variable {L β μ : ℝ} (c : Parameters L β μ)

/-- The progress toward a target that one batch of random answers can make by chance. -/
def δ : ℕ := ⌈(c.h + 2) * c.w / μ⌉₊

/-- The rank of the targets. -/
def r : ℕ := 4 * c.h * c.w * c.δ

/-- What one narrow line may add to a closure. -/
def R : ℝ := 2 * β * c.r

/-- The fraction of the targets that one stretch may approach. -/
def ν : ℝ := c.δ / (3 * c.h * c.R)

/-- The number of lines in a batch. -/
def K : ℝ := 96 * β * c.h ^ 3 * c.w ^ 2

/-- The paper's `λ`: each answer multiplies the weight of the targets that include it by this factor. -/
def factor : ℝ := 2 ^ ((4 * c.h * c.δ : ℕ) : ℝ)⁻¹

/-- The factor for `δ` answers. -/
def u : ℝ := c.factor ^ c.δ

/-- The weight that a gain of `g` adds, beyond what a gain of `2 δ` would. -/
def φ (g : ℕ) : ℝ := max (c.factor ^ g - c.u ^ 2) 0

/-- The excess per surviving answer in a stretch of `2 ^ j` steps. -/
def η (j : ℕ) : ℝ := (c.u ^ (4 * j) - 1) / (6 * c.h * c.R)

/-! ## Sizes -/

theorem two_le_cast_h : (2 : ℝ) ≤ c.h := mod_cast c.two_le_h
theorem two_le_w : 2 ≤ c.w := c.two_le_h.trans c.h_le_w
theorem two_le_cast_w : (2 : ℝ) ≤ c.w := mod_cast c.two_le_w

theorem δ_pos : 0 < c.δ := by
  have := c.two_le_cast_w; have := c.μ_pos
  exact Nat.ceil_pos.2 (by positivity)

theorem r_pos : (0 : ℝ) < c.r := by
  have := c.two_le_h; have := c.two_le_w; have := c.δ_pos
  unfold r; positivity

theorem R_pos : 0 < c.R := by
  have := c.one_le_β; have := c.r_pos
  unfold R; positivity

theorem ν_pos : 0 < c.ν := by
  have := c.δ_pos; have := c.two_le_cast_h; have := c.R_pos
  unfold ν; positivity

theorem K_nonneg : 0 ≤ c.K := by
  have := c.one_le_β
  unfold K; positivity

theorem r_eq : c.r = c.K * (c.ν * c.δ) := by
  have := c.δ_pos; have := c.two_le_cast_h; have := c.two_le_cast_w; have := c.one_le_β
  simp only [K, ν, R, r]; push_cast; field_simp; norm_num

/-- Guessing more than `δ` answers is too unlikely for any of `2 ^ ((h + 1) w)` guesses to succeed. -/
theorem guesses_fail : (2 : ℝ) ^ ((c.h + 1) * c.w) * (4 * 2 ^ (-μ * (c.δ + 1))) < 1 := by
  have entropy : (c.h + 2) * c.w ≤ c.δ * μ := (div_le_iff₀ c.μ_pos).1 (Nat.le_ceil _)
  rw [← mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
  push_cast; linarith [c.μ_pos, c.two_le_cast_w]

/-- **(8.1)** The adversary has room for `h` batches. This is where the exponent 10 comes from. -/
theorem room : c.r * (2 * (c.h * (c.K + 1)) + 1) ≤ L := by
  have hh := c.two_le_cast_h; have hw := c.two_le_cast_w; have hβ := c.one_le_β; have hK := c.K_nonneg
  have hδ : c.δ * μ ≤ 9 / 4 * (c.h * c.w) := by
    have := c.μ_pos
    have ceil : c.δ - 1 < (c.h + 2) * c.w / μ := sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ c.μ_pos).1 ceil, c.μ_le_one, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg c.w)]
  have batches : 2 * (c.h * (c.K + 1)) + 1 ≤ 193 * β * c.h ^ 4 * c.w ^ 2 := by
    have : 1 * 2 ^ 3 * 2 ^ 2 * (c.h : ℝ) ≤ β * c.h ^ 3 * c.w ^ 2 * c.h := by gcongr
    unfold K; linarith
  refine le_of_mul_le_mul_right ?_ c.μ_pos
  calc c.r * (2 * (c.h * (c.K + 1)) + 1) * μ = 4 * c.h * c.w * (c.δ * μ) * (2 * (c.h * (c.K + 1)) + 1) := by
        rw [r]; push_cast; ring
    _ ≤ 4 * c.h * c.w * (9 / 4 * (c.h * c.w)) * (193 * β * c.h ^ 4 * c.w ^ 2) := by gcongr
    _ = 9 * 193 * c.h ^ 6 * c.w ^ 4 * β := by ring
    _ ≤ 2 ^ 11 * c.h ^ 6 * c.w ^ 4 * β := by gcongr ?_ * _ * _ * _; norm_num
    _ ≤ L * μ := (le_div_iff₀ (by positivity)).1 c.large

/-! ## Weights -/

theorem one_le_factor : 1 ≤ c.factor := Real.one_le_rpow one_le_two (by positivity)

theorem one_le_u : 1 ≤ c.u := one_le_pow₀ c.one_le_factor

theorem u_pow_eq_two : c.u ^ (4 * c.h) = 2 := by
  have := c.two_le_h; have := c.δ_pos
  rw [u, ← pow_mul, mul_comm, factor, Real.rpow_inv_natCast_pow zero_le_two (by positivity)]

theorem u_pow_le_two {k : ℕ} (hk : k ≤ 4 * c.h) : c.u ^ k ≤ 2 := c.u_pow_eq_two ▸ pow_le_pow_right₀ c.one_le_u hk

/-- All the answers of a target together multiply its weight by the size of the refutation. -/
theorem factor_pow_r : c.factor ^ c.r = 2 ^ c.w := by
  rw [← c.u_pow_eq_two, u, r]; ring

theorem u_sq_add_le : c.u ^ 2 + 1 / (6 * c.h) ≤ c.u ^ 3 := by
  have hu := c.one_le_u; have := c.two_le_cast_h
  have log_two : Real.log 2 ≤ 4 * c.h * (c.u - 1) := by
    rw [← c.u_pow_eq_two, Real.log_pow]; push_cast; gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
  have : 1 / (6 * c.h) ≤ c.u - 1 := by rw [div_le_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  linarith [le_mul_of_one_le_left (sub_nonneg.2 hu) (one_le_pow₀ (n := 2) hu)]

theorem φ_nonneg (g : ℕ) : 0 ≤ c.φ g := le_max_right _ _

theorem φ_eq_zero {g : ℕ} (hg : g ≤ 2 * c.δ) : c.φ g = 0 := by
  rw [φ, max_eq_right_iff, sub_nonpos, u, ← pow_mul']
  exact pow_le_pow_right₀ c.one_le_factor hg

theorem factor_pow_le (g : ℕ) : c.factor ^ g ≤ c.u ^ 2 + c.φ g := sub_le_iff_le_add'.1 (le_max_left _ _)

/-- A gain is made up of at most `δ` from the batch, `g₁` from the first half and `g₂` from the second. -/
theorem φ_le {g g₁ g₂ : ℕ} (hg : g ≤ c.δ + g₁ + g₂) :
    c.φ g ≤ c.u ^ 4 - 1 + c.u ^ 3 * c.φ g₁ + c.u * (c.factor ^ g₁ * c.φ g₂) := by
  have hu := c.one_le_u; have := c.one_le_factor; have := c.φ_nonneg g₁; have := c.φ_nonneg g₂
  have : 0 ≤ c.u ^ 4 - 1 := sub_nonneg.2 (one_le_pow₀ hu)
  have small : 0 ≤ (c.u - 1) * (c.u + 1 - c.u ^ 4) :=
    mul_nonneg (sub_nonneg.2 hu) (by linarith [c.u_pow_le_two (k := 4) (by linarith [c.two_le_h])])
  have := calc c.factor ^ g ≤ c.factor ^ (c.δ + g₁ + g₂) := pow_le_pow_right₀ c.one_le_factor hg
    _ = c.u * c.factor ^ g₁ * c.factor ^ g₂ := by rw [u]; ring
    _ ≤ c.u * c.factor ^ g₁ * (c.u ^ 2 + c.φ g₂) := by gcongr; exact c.factor_pow_le g₂
    _ = c.u ^ 3 * c.factor ^ g₁ + c.u * (c.factor ^ g₁ * c.φ g₂) := by ring
    _ ≤ c.u ^ 3 * (c.u ^ 2 + c.φ g₁) + c.u * (c.factor ^ g₁ * c.φ g₂) := by gcongr; exact c.factor_pow_le g₁
  exact max_le (by linarith) (by positivity)

/-! ## Rates -/

@[simp] theorem η_zero : c.η 0 = 0 := by simp [η]

/-- Rather than doubling, the rate grows only slightly from one scale to the next. -/
theorem η_succ (j : ℕ) : c.η (j + 1) = (c.u ^ 4 - 1) / (6 * c.h * c.R) + c.u ^ 4 * c.η j := by
  simp only [η]; ring

theorem η_nonneg (j : ℕ) : 0 ≤ c.η j :=
  have := c.R_pos
  div_nonneg (sub_nonneg.2 (one_le_pow₀ c.one_le_u)) (by positivity)

theorem η_mul_R_le {j : ℕ} (hj : j ≤ c.h) : c.η j * c.R ≤ 1 / (6 * c.h) := by
  rw [η, ← div_div, div_mul_cancel₀ _ c.R_pos.ne']
  gcongr
  linarith [c.u_pow_le_two (k := 4 * j) (by omega)]

/-- Reaching one target would add more weight than the whole walk can. -/
theorem η_lt_φ {g : ℕ} (hg : c.r ≤ g) : c.η c.h * 2 ^ c.w * c.r < c.φ g := by
  have hh := c.two_le_cast_h; have := c.η_nonneg c.h
  have rate := calc c.η c.h * (2 * 1 * c.r) ≤ c.η c.h * (2 * β * c.r) := by gcongr; exact c.one_le_β
    _ ≤ 1 / (6 * c.h) := c.η_mul_R_le le_rfl
    _ ≤ 1 / (6 * 2) := by gcongr
  have size : (2 : ℝ) ^ 2 ≤ 2 ^ c.w := pow_le_pow_right₀ one_le_two c.two_le_w
  have weight : 2 ^ c.w ≤ c.u ^ 2 + c.φ g :=
    c.factor_pow_r ▸ (pow_le_pow_right₀ c.one_le_factor hg).trans (c.factor_pow_le g)
  linarith [c.u_pow_le_two (k := 2) (by linarith [c.two_le_h]),
    mul_le_mul_of_nonneg_right rate (by positivity : (0 : ℝ) ≤ 2 ^ c.w)]

end Parameters
end DenseCNF.Criterion
