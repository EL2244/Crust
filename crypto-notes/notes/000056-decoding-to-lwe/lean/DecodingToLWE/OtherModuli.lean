import DecodingToLWE.GaussianErrors
import DecodingToLWE.OtherModuli.Reduction

/-! # Other moduli (Section 11.4)

Start from the largest power of two that Theorem 6.4 (b) allows, and switch the modulus while the secret is still sparse. Each
of its ones contributes a rounding error, which is why other moduli need the width n ^ ε. Then make the secret uniform. -/

namespace DecodingToLWE
open Cryptography Filter Real

/-- **The parameters.** There is a power of two `2 ^ J` and a relative width `t` from which switching leads exactly to the width
`s`, with ⌈n ^ θ⌉ ones in the secret. Both roundings then have a width of at least n ^ θ. -/
theorem exists_switching_parameters {ε θ : ℝ} (hθ : 0 < θ) (smaller : 3 * θ < ε) (small : θ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℝ, 0 < q → q / s ≤ (n : ℝ) ^ (1 / 2 - ε) → (n : ℝ) ^ ε ≤ s →
      ∃ (J : ℕ) (t : ℝ), 2 ^ J ≤ (n : ℝ) ^ (1 / 2 - θ) ∧ q * t * √(⌈(n : ℝ) ^ θ⌉₊ + 2) = s ∧
        (n : ℝ) ^ θ ≤ q * t ∧ 2 * (n : ℝ) ^ θ ≤ (2 ^ J : ℕ) * t := by
  have new_room : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ * √(⌈(n : ℝ) ^ θ⌉₊ + 2) ≤ (n : ℝ) ^ ε := by growth
  have old_room : ∀ᶠ n : ℕ in atTop,
      4 * (n : ℝ) ^ θ * √(⌈(n : ℝ) ^ θ⌉₊ + 2) * (n : ℝ) ^ (1 / 2 - ε) ≤ (n : ℝ) ^ (1 / 2 - θ) := by growth
  filter_upwards [new_room, old_room, eventually_gt_atTop 0] with n new_room old_room pos q s q0 ratio wide
  have s0 : 0 < s := (rpow_pos_of_pos (Nat.cast_pos.2 pos) ε).trans_le wide
  have root : 0 < √(⌈(n : ℝ) ^ θ⌉₊ + 2) := by positivity
  generalize √(⌈(n : ℝ) ^ θ⌉₊ + 2) = r at new_room old_room root
  obtain ⟨J, below, above⟩ :=
    exists_nat_pow_near (one_le_rpow (Nat.one_le_cast.2 pos) (sub_nonneg.2 small.le)) one_lt_two
  refine ⟨J, s / q / r, below, by field_simp, ?_, ?_⟩ <;> rw [← mul_div_assoc, le_div_iff₀ root]
  · rw [mul_div_cancel₀ _ q0.ne']
    exact new_room.trans wide
  · rw [pow_succ (2 : ℝ)] at above
    rw [← mul_div_assoc, le_div_iff₀ q0, ← div_le_iff₀ s0, mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left ratio (by positivity)).trans (by linarith)

/-- **Theorem 6.4 (c).** -/
theorem lwe_with_any_modulus {𝒜 : Attackers} (h : SmallErrorsAreHard 𝒜) : LWEWithAnyModulus 𝒜 := fun ε hε c => by
  obtain ⟨θ, hθ, between⟩ := exists_between (show 0 < min (ε / 3) (1 / 2) by positivity)
  obtain ⟨smaller, small⟩ := lt_min_iff.1 between
  have smooth : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ θ := by growth
  have negligible : ForPolynomials fun n K => (n + (⌈(n : ℝ) ^ θ⌉₊ + 1)) * (2 * exp (-((n : ℝ) ^ θ) ^ 2)) ≤ 1 / K :=
    .of_negligible fun _ => by growth
  have sparse := h.gaussian_sparse_secret hθ (by linarith)
  have parameters := exists_switching_parameters (ε := ε) hθ (by linarith) small
  refine ForPolynomials.polynomially ?_
  for_polynomials [(sparse.pow 50).pow 50, (negligible.pow 4).pow 50, .small_modulus (1 / 2 - θ), .large_modulus c, .pow_le c,
    .few_blocks hθ (by linarith), .of_eventually smooth, .of_eventually parameters]
    with n K sparse negligible old new samples few smooth parameters S δ size advantage q m _ s hq hm ratio wide
  obtain ⟨J, t, hJ, rfl, new_wide, old_wide⟩ := parameters q s (Nat.cast_pos.2 (NeZero.pos q)) ratio wide
  have power_of_two := sparse J ((2 ^ J : ℕ) * t) hJ (by linarith)
  obtain ⟨secret, switched⟩ := power_of_two.switch_modulus (new q hq).pow ((old J hJ).1.trans (Nat.le_self_pow (by omega) K))
    (Nat.ceil_pos.2 (by linarith)) (by omega) smooth new_wide old_wide negligible
  exact Attackers.Indist.mono ((switched.uniform_secret (new q hq)).decisionHard (hm.trans samples)) size advantage

end DecodingToLWE
