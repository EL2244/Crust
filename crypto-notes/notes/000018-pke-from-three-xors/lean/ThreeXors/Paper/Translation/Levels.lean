import ThreeXors.Paper.Definitions
import ThreeXors.Statements.InFull

/-! # From real exponents to powers of two

The statements have n^σ outputs and attackers of size n^j or 2^(n^δ). The proof rounds all of these to powers of two, and says by a
relation `allowed u j` that the size 2^j is allowed at the key length 2^u. -/

namespace ThreeXors.Paper
open Filter Cryptography

/-- For n = 2^u and a large enough s, the number 2^⌊u/s⌋ is at most n^δ. -/
theorem exists_root_le {δ : ℝ} (hδ : 0 < δ) : ∃ s : ℕ, 0 < s ∧ ∀ u : ℕ, ((2 ^ (u / s) : ℕ) : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) ^ δ := by
  obtain ⟨s, large⟩ := exists_nat_gt (1 / δ)
  have pos : (0 : ℝ) < s := (one_div_pos.2 hδ).trans large
  refine ⟨s, Nat.cast_pos.1 pos, fun u => ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg 2), ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_div_le.trans ?_)
  rw [div_lt_iff₀ hδ] at large
  rw [div_le_iff₀ pos]
  nlinarith [u.cast_nonneg (α := ℝ)]

/-! ## The number of outputs -/

theorem outputs_two_pow (d u : ℕ) : outputs d (2 ^ u) = 2 ^ (u + u / d) := by rw [outputs, Nat.log_pow one_lt_two]

theorem outputs_le_sq (d u : ℕ) : outputs d (2 ^ u) ≤ (2 ^ u) ^ 2 := by
  rw [outputs_two_pow, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by have := Nat.div_le_self u d; omega)

theorem outputs_has_polynomial_stretch {d : ℕ} (hd : 0 < d) : HasPolynomialStretch (outputs d) := by
  refine ⟨(2 * d + 1 : ℕ) * ((2 * d : ℕ) : ℝ)⁻¹, 2, ?_, ?_⟩
  · exact (lt_mul_inv_iff₀ (by positivity)).2 (by simp)
  filter_upwards [eventually_ge_atTop (2 ^ (4 * d + 1)), eventually_ne_atTop 0] with n large pos
  replace large := Nat.le_log_of_pow_le one_lt_two large
  constructor
  · rw [Real.rpow_natCast_mul n.cast_nonneg, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]
    norm_cast
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le _).trans ?_
    rw [outputs, ← pow_mul, ← pow_mul, Nat.succ_eq_add_one]
    exact Nat.pow_le_pow_right two_pos (by linarith [Nat.lt_mul_div_succ (Nat.log 2 n) hd])
  · calc outputs d n ≤ 2 ^ (Nat.log 2 n * 2) :=
          Nat.pow_le_pow_right two_pos (by have := Nat.div_le_self (Nat.log 2 n) d; omega)
      _ ≤ n ^ 2 := pow_mul 2 _ 2 ▸ Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos) 2

theorem HasPolynomialStretch.at_powers_of_two {m : ℕ → ℕ} (h : HasPolynomialStretch m) :
    InFull.PolynomialStretch fun u => m (2 ^ u) := by
  obtain ⟨σ, c, hσ, h⟩ := h
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  obtain ⟨d, hd, root⟩ := exists_root_le (sub_pos.2 hσ)
  refine ⟨d, c, N, hd, fun u large => ?_⟩
  obtain ⟨many, few⟩ := h (2 ^ u) (le_trans large Nat.lt_two_pow_self.le)
  have pos : (0 : ℝ) < (2 ^ u : ℕ) := Nat.cast_pos.2 (Nat.two_pow_pos u)
  refine ⟨(Nat.cast_le (α := ℝ)).1 (le_trans ?_ many), few.trans_eq (pow_mul' 2 c u).symm⟩
  calc ((2 ^ (u + u / d) : ℕ) : ℝ) = (2 ^ u : ℕ) * (2 ^ (u / d) : ℕ) := by rw [pow_add, Nat.cast_mul]
    _ ≤ ((2 ^ u : ℕ) : ℝ) ^ (1 : ℝ) * ((2 ^ u : ℕ) : ℝ) ^ (σ - 1) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (root u) pos.le
    _ = ((2 ^ u : ℕ) : ℝ) ^ σ := by rw [← Real.rpow_add pos, add_sub_cancel]

/-! ## The size of the attackers -/

/-- For all large n = 2^u, the claim holds at some size that is above all the allowed ones. -/
def Above (allowed : ℕ → ℕ → Prop) : Level := fun claim =>
  ∀ᶠ u in atTop, ∃ S ε, claim (2 ^ u) S ε ∧ ∀ j, allowed u j → 2 ^ j ≤ S

theorem above_polynomialSize {claim : ℕ → ℕ → ℝ → Prop} (h : Polynomially claim) (a : ℕ) :
    Above (polynomialSize a) claim :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (h a)).mono fun u holds =>
    ⟨_, _, holds, fun _ allowed => (Nat.pow_le_pow_right two_pos allowed).trans_eq (pow_mul' 2 a u)⟩

theorem above_subexponentialSize {claim : ℕ → ℕ → ℝ → Prop} (h : Subexponentially claim) :
    ∃ s, 0 < s ∧ Above (subexponentialSize s) claim := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨s, hs, root⟩ := exists_root_le hδ
  exact ⟨s, hs, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually h).mono fun u holds =>
    ⟨_, _, holds, fun j (allowed : j ≤ 2 ^ (u / s)) => Nat.pow_le_pow_right two_pos (allowed.trans (Nat.le_floor (root u)))⟩⟩

variable {P X : Prop} {claim : ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop} {H : (ℕ → ℕ → Prop) → Prop}

/-- A theorem about both cases of the assumption H is one about the two levels of any claim that gives H. -/
theorem _root_.ThreeXors.InBothCases.at_levels (h : InBothCases P X H)
    (gives : ∀ {allowed}, AtPowersOfTwo (Above allowed) claim → H allowed) :
    (AtPowersOfTwo Polynomially claim → P) ∧ (AtPowersOfTwo Subexponentially claim → X) :=
  ⟨fun holds => h.1 fun a => gives (above_polynomialSize holds a), fun holds =>
    let ⟨s, hs, above⟩ := above_subexponentialSize holds
    h.2 s hs (gives above)⟩

/-- The same for two assumptions, the first of which has a parameter. -/
theorem _root_.ThreeXors.InFull.BothGive.at_levels {T : ℕ → (ℕ → ℕ → Prop) → Prop}
    {first : ℕ → ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop} (h : ∀ c, InFull.BothGive P X (T c) H)
    (gives : ∀ c, ∃ c', ∀ allowed, AtPowersOfTwo (Above allowed) (first c) → T c' allowed)
    (gives' : ∀ {allowed}, AtPowersOfTwo (Above allowed) claim → H allowed) :
    ((∃ c, AtPowersOfTwo Polynomially (first c)) ∧ AtPowersOfTwo Polynomially claim → P) ∧
      ((∃ c, AtPowersOfTwo Subexponentially (first c)) ∧ AtPowersOfTwo Subexponentially claim → X) := by
  choose c' gives using gives
  refine ⟨fun ⟨⟨c, holds⟩, holds'⟩ => ?_, fun ⟨⟨c, holds⟩, holds'⟩ => ?_⟩
  · exact (h (c' c)).1 (fun a => gives c _ (above_polynomialSize holds a))
      fun a => gives' (above_polynomialSize holds' a)
  · obtain ⟨s, hs, above⟩ := above_subexponentialSize holds
    obtain ⟨s', hs', above'⟩ := above_subexponentialSize holds'
    exact (h (c' c)).2 s s' hs hs' (gives c _ above) (gives' above')

end ThreeXors.Paper
