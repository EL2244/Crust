import VariableDensity.Scheme.Existence
import VariableDensity.Scheme.Security

/-!
# From the reduction to the theorem (Section 3.3)

Given `N`, let `s = log N`. Proposition 3.6 is applied to the function at `n = Θ(s² / log³ s)`, which is about the largest
`n` that it allows. The exponent drops by `3 s` on the way to LPN, and by another `2 s` on the way to the scheme.
-/

noncomputable section
namespace VariableDensity
open Cryptography Filter

variable {L : ℕ → ℝ} {γ κ : ℝ}

/-- The size `n = κ s² / log³ s` of the function that stands behind rows of length `N`. -/
def functionSize (κ : ℝ) (N : ℕ) : ℕ := ⌈κ * securityExponent N⌉₊

/-- For a small `κ`, LPN of length `N` is nearly as hard as the function of that size. -/
theorem ReductionToLPN.at_scale (reduction : ReductionToLPN) (hardness : FunctionHasHardness L) (γ_pos : 0 < γ)
    (γ_lt : γ < 1 / 2) : ∃ κ > 0, ∀ᶠ N : ℕ in atTop, ∀ L', 0 ≤ L' → L' + 3 * lg N ≤ lg N ^ 2 →
      L' + 3 * lg N ≤ L (functionSize κ N) → LPNIsHardInRange γ N L' := by
  obtain ⟨c₁, c₁_pos, c₂, c₂_pos, pseudorandom⟩ := hardness
  obtain ⟨κ, κ_pos, κ_small⟩ : ∃ κ, 0 < κ ∧ c₁ * κ < γ ^ 2 / 200 := exists_pos_mul_lt (by positivity) c₁
  have grows : Tendsto (fun N => functionSize κ N) atTop atTop := by growth
  have fits : ∀ᶠ N : ℕ in atTop, lg N ≤ ⌈c₁ * functionSize κ N⌉₊ ∧
      ⌈c₁ * functionSize κ N⌉₊ ≤ γ ^ 2 * lg N ^ 2 / (200 * lg (lg N) ^ 3) ∧ lg N / 2 ≤ ⌈c₂ * functionSize κ N⌉₊ := by growth
  refine ⟨κ, κ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 4, grows.eventually pseudorandom, fits]
  intro N four pseudorandom ⟨wide, narrow, deep⟩ L' nonneg moderate hard
  simpa only [add_sub_cancel_right] using reduction γ γ_pos γ_lt N four _ _ (L' + 3 * lg N)
    ⟨⟨wide, narrow⟩, deep, le_add_of_nonneg_left nonneg, moderate⟩ (pseudorandom.mono hard)

/-! ## The exact bound for the scheme -/

/-- From `N = 2 ^ 60` on, the weight and the noise rate of the scheme lie in the range for `γ = 1/5`. -/
theorem scheme_in_range {N : ℕ} (large : 60 ≤ lg N) :
    4 ≤ N ∧ 2 * h₀ N ≤ N ∧ (N : ℝ) ^ (1 / 5 - 1 / 2 : ℝ) ≤ 1 / (32 * h₀ N) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at large))
  obtain ⟨x, x_eq⟩ : ∃ x : ℝ, x = (N : ℝ) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  have power (k : ℕ) {y : ℝ} (eq : y = 1 / 10 * k := by norm_num) : (N : ℝ) ^ y = x ^ k := by
    rw [eq, Real.rpow_mul pos.le, Real.rpow_natCast, x_eq]
  have big : 64 ≤ x := by
    rw [x_eq, ← Real.two_rpow_mul_logb pos, show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [large])
  have square : 64 * 64 ≤ x ^ 2 := by nlinarith only [big]
  have weight : (h₀ N : ℝ) ≤ 2 * x ^ 2 := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg pos.le (1 / 5))
    rw [power 2 (y := 1 / 5)] at this
    rw [h₀, power 2]
    linarith only [this, square]
  have cube : 64 * x ^ 2 ≤ x ^ 3 := by nlinarith only [big, square]
  have length : x ^ 3 ≤ N := ((Real.rpow_one _).symm.trans (power 10)).symm ▸ pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨by exact_mod_cast (by linarith : (4 : ℝ) ≤ N), by exact_mod_cast (by linarith : (2 : ℝ) * h₀ N ≤ N), ?_⟩
  have one : (1 : ℝ) ≤ h₀ N := Nat.one_le_cast.2 (one_le_h₀ (Nat.cast_pos.1 pos))
  rw [show (1 / 5 - 1 / 2 : ℝ) = -(3 / 10) by norm_num, Real.rpow_neg pos.le, power 3, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- So Lemma 3.4 applies. -/
theorem scheme_secure_of_range {N : ℕ} (large : 60 ≤ lg N) (L L' : ℝ) (enough : 3 * lg N ≤ L) (loss : L' ≤ L - 2 * lg N)
    (range : LPNIsHardInRange (1 / 5) N L) : LPNIsHard N (h₀ N) (η₀ N) L' ∧ SchemeIsSecure N L' := by
  obtain ⟨four, sparse, noisy⟩ := scheme_in_range large
  have pos : 1 ≤ N := by omega
  have one : (1 : ℝ) ≤ h₀ N := Nat.one_le_cast.2 (one_le_h₀ pos)
  have hard := range (h₀ N) (η₀ N) (Nat.le_ceil _) sparse (noisy.trans (η₀_between pos).1)
    ((η₀_between pos).2.trans (one_div_le_one_div_of_le two_pos (by linarith)))
  exact ⟨hard.mono (by linarith), (security_from_lpn N four L enough hard).mono loss⟩

theorem eventually_large : ∀ᶠ N : ℕ in atTop, 60 ≤ lg N := by growth

/-- The two bounds on `w` force `N` to be far larger than that. -/
theorem Admissible.large {N w D : ℕ} {L : ℝ} (four : 4 ≤ N) (admissible : Admissible (1 / 5) (lg N) w D L) : 60 ≤ lg N := by
  have two : 2 ≤ lg N := by
    exact_mod_cast (Real.le_logb_iff_pow_le (k := 2) one_lt_two (Nat.cast_pos.2 (by omega : 0 < N))).2
      (by norm_num; exact_mod_cast four)
  have one : 1 ≤ lg (lg N) ^ 3 := one_le_pow₀ (Real.one_le_logb one_lt_two two)
  have narrow := (le_div_iff₀ (by positivity)).1 (admissible.width.1.trans admissible.width.2)
  nlinarith only [two, one, narrow, mul_le_mul_of_nonneg_left one (zero_le_two.trans two)]

theorem ReductionToLPN.exactSecurity (reduction : ReductionToLPN) : ExactSecurity := by
  intro N four w D L admissible enough pseudorandom
  exact (scheme_secure_of_range (admissible.large four) (L - 3 * lg N) _ (by linarith) (by linarith)
    (reduction (1 / 5) (by norm_num) (by norm_num) N four w D L admissible pseudorandom)).2

/-! ## Exponential hardness -/

/-- **Theorem 3.5 for LPN** follows from Proposition 3.6. -/
theorem ReductionToLPN.hardnessOfLPN (reduction : ReductionToLPN) : HardnessOfLPN := by
  intro ⟨ε, ε_pos, hardness⟩ γ γ_pos γ_lt
  obtain ⟨κ, κ_pos, inherits⟩ := reduction.at_scale hardness γ_pos γ_lt
  have large : ∀ᶠ N : ℕ in atTop, 0 ≤ ε * κ / 2 * securityExponent N ∧
      ε * κ / 2 * securityExponent N + 3 * lg N ≤ lg N ^ 2 ∧ 3 * lg N ≤ ε * κ / 2 * securityExponent N := by growth
  refine ⟨ε * κ / 2, by positivity, ?_⟩
  filter_upwards [inherits, large] with N inherits ⟨nonneg, moderate, loss⟩
  have rounded : κ * securityExponent N ≤ functionSize κ N := Nat.le_ceil _
  exact inherits _ nonneg moderate (by linarith [mul_le_mul_of_nonneg_left rounded ε_pos.le])

/-- **Theorem 3.5 for the scheme** follows from its claim on LPN. -/
theorem HardnessOfLPN.scheme_secure (lpn : HardnessOfLPN) (assumption : VariableDensityLPN) :
    ∃ ε' > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let L := ε' * securityExponent N
      LPNIsHard N (h₀ N) (η₀ N) L ∧ SchemeIsSecure N L ∧ (scheme N).CPA (size L) (2 ^ (-L)) := by
  obtain ⟨ε', pos, range⟩ := lpn assumption (1 / 5) (by norm_num) (by norm_num)
  have large : ∀ᶠ N : ℕ in atTop, 0 ≤ lg N ∧ 4 * lg N + 4 ≤ ε' * securityExponent N := by growth
  refine ⟨ε' / 2, half_pos pos, ?_⟩
  filter_upwards [eventually_large, range, large] with N sixty range ⟨nonneg, loss⟩
  obtain ⟨hard, hides⟩ := scheme_secure_of_range sixty _ (ε' / 2 * securityExponent N + 2) (by linarith) (by linarith) range
  exact ⟨hard.mono (by linarith), hides.mono (by linarith), hides.cpa (by linarith)⟩

/-- The size `2 ^ Ω(s² / log³ s)` exceeds every polynomial `N ^ c`. -/
theorem resists_polynomials (pos : 0 < κ) (secure : ∀ᶠ N : ℕ in atTop, SchemeIsSecure N (κ * securityExponent N)) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, SchemeIsSecure N (c * lg N) := by
  have large : ∀ᶠ N : ℕ in atTop, c * lg N ≤ κ * securityExponent N := by growth
  filter_upwards [secure, large] with N secure below using secure.mono below

/-! ## Less hardness -/

/-- At `n = κ s² / log³ s`, the root of `n log³ n` is `Ω(s)`. -/
theorem lg_le_sqrt_at_scale (pos : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, √κ * lg N ≤ √(functionSize κ N * lg (functionSize κ N) ^ 3) := by
  have large : ∀ᶠ N : ℕ in atTop, 1 < lg N ∧ lg N ≤ functionSize κ N := by growth
  filter_upwards [large] with N ⟨above, below⟩
  have lg_pos : 0 < lg (lg N) := Real.logb_pos one_lt_two above
  refine Real.le_sqrt_of_sq_le ?_
  calc _ = κ * securityExponent N * lg (lg N) ^ 3 := by rw [mul_pow, Real.sq_sqrt pos.le, securityExponent]; field_simp
    _ ≤ _ := by gcongr; exacts [Nat.le_ceil _, Real.logb_two_le_logb_two (by linarith) below]

/-- So a function with the exponent `ω(√(n log³ n))` gives LPN with the exponent `ω(s)`. -/
theorem ReductionToLPN.lpn_resists_polynomials (reduction : ReductionToLPN) (hardness : FunctionHasHardness L)
    (fast : Tendsto (fun n : ℕ => L n / √(n * lg n ^ 3)) atTop atTop) (γ_pos : 0 < γ) (γ_lt : γ < 1 / 2) {c : ℝ}
    (c_pos : 0 < c) : ∀ᶠ N : ℕ in atTop, LPNIsHardInRange γ N (c * lg N) := by
  obtain ⟨κ, κ_pos, inherits⟩ := reduction.at_scale hardness γ_pos γ_lt
  have root_pos : 0 < √κ := Real.sqrt_pos.2 κ_pos
  have grows : Tendsto (fun N => functionSize κ N) atTop atTop := by growth
  have large : ∀ᶠ N : ℕ in atTop, 0 < lg N ∧ c * lg N + 3 * lg N ≤ lg N ^ 2 := by growth
  filter_upwards [inherits, large, lg_le_sqrt_at_scale κ_pos, grows.eventually (fast.eventually_ge_atTop ((c + 3) / √κ))]
  intro N inherits ⟨s_pos, moderate⟩ root ratio
  refine inherits _ (by positivity) moderate ?_
  calc _ = (c + 3) / √κ * (√κ * lg N) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left root (by positivity)
    _ ≤ _ := (le_div_iff₀ ((mul_pos root_pos s_pos).trans_le root)).1 ratio

theorem ReductionToLPN.lessHardnessSuffices (reduction : ReductionToLPN) : LessHardnessSuffices := by
  intro L fast hardness
  have secure (c : ℝ) : ∀ᶠ N : ℕ in atTop, LPNIsHard N (h₀ N) (η₀ N) (c * lg N) ∧ SchemeIsSecure N (c * lg N) := by
    have range : ∀ᶠ N : ℕ in atTop, LPNIsHardInRange (1 / 5) N ((|c| + 3) * lg N) :=
      reduction.lpn_resists_polynomials hardness fast (by norm_num) (by norm_num) (by positivity)
    filter_upwards [eventually_large, range] with N sixty range
    have s_nonneg : 0 ≤ lg N := Real.logb_two_natCast_nonneg N
    exact scheme_secure_of_range sixty _ _ (by nlinarith only [s_nonneg, abs_nonneg c])
      (by nlinarith only [s_nonneg, le_abs_self c]) range
  exact ⟨secure, encryptionExists_of_secure fun c => (secure c).mono fun _ => And.right⟩

end VariableDensity
