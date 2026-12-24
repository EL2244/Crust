import ThreeXors.Paper.OtherAssumptions

/-! # Both levels absorb a linear loss

To give L bits of security at the length 2^z, a reduction may need F (L + z) bits, for a constant F. This matters
neither against polynomial size nor, once the exponent is halved, against subexponential size. -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography

theorem eventually_linear_le_two_pow (F : ℕ) {r : ℕ} (pos : 0 < r) : ∀ᶠ z in atTop, F * (z + 1) ≤ 2 ^ (z / r) := by
  have exponential : ∀ᶠ y : ℕ in atTop, F * (r * (y + 1)) ≤ 2 ^ y := by growth
  filter_upwards [(Nat.tendsto_div_const_atTop pos.ne').eventually exponential] with z h
  exact (Nat.mul_le_mul_left F (Nat.lt_mul_div_succ z pos)).trans h

/-- Halving the exponent pays for the loss. -/
theorem eventually_loss_le (F : ℕ) {r : ℕ} (pos : 0 < r) :
    ∀ᶠ z in atTop, ∀ L ≤ 2 ^ (z / (r * 2)), F * (L + z) ≤ 2 ^ (z / r) := by
  filter_upwards [eventually_linear_le_two_pow F (r := r * 2) (by omega)] with z linear L small
  rw [← Nat.div_div_eq_div_mul] at linear small
  calc F * (L + z) ≤ F * ((z + 1) * 2 ^ (z / r / 2)) :=
        Nat.mul_le_mul_left F (by nlinarith [Nat.two_pow_pos (z / r / 2)])
    _ ≤ 2 ^ (z / r / 2 + z / r / 2) := by rw [← mul_assoc, pow_add]; exact Nat.mul_le_mul_right _ linear
    _ ≤ 2 ^ (z / r) := Nat.pow_le_pow_right two_pos (by omega)

theorem Above.larger_root {claim : ℕ → ℕ → ℝ → Prop} {r r' : ℕ} (h : Above (subexponentialSize r) claim) (pos : 0 < r)
    (le : r ≤ r') : Above (subexponentialSize r') claim :=
  Eventually.mono h fun _ ⟨S, ε, holds, above⟩ => ⟨S, ε, holds, fun j small =>
    above j (Nat.le_trans small (Nat.pow_le_pow_right two_pos (Nat.div_le_div_left le pos)))⟩

/-- Let `H v L` say that two assumptions have L bits of security at the length 2^v. Suppose that a claim has L bits at
the length 2^z as soon as the assumptions have F (L + z) bits from that length on. Then the claim holds polynomially, or
subexponentially, if they do. -/
theorem at_level_of_linear_loss {level : Level} (either : level ∈ ({Polynomially, Subexponentially} : Set Level))
    {first second claim : ∀ (n : ℕ) [NeZero n] (S : ℕ), Prop} (h : AtPowersOfTwo level first)
    (h' : AtPowersOfTwo level second) (F : ℕ) (H : ℕ → ℕ → Prop)
    (inBits : ∀ {allowed}, AtPowersOfTwo (Above allowed) first → AtPowersOfTwo (Above allowed) second →
      ∀ᶠ v in atTop, ∀ L, allowed v L → H v L)
    (step : ∀ᶠ z in atTop, ∀ L, F * (L + z) ≤ 2 ^ z → (∀ v ≥ z, H v (F * (L + z))) →
      ∀ S, 0 < S → S ≤ 2 ^ L → claim (2 ^ z) S) : AtPowersOfTwo level claim := by
  rcases either with rfl | rfl
  · refine UpTo.polynomially fun q => eventually_atTop.1 ?_
    have assumed := inBits (above_polynomialSize h (F * (q + 1))) (above_polynomialSize h' (F * (q + 1)))
    filter_upwards [step, eventually_forall_ge_atTop.2 assumed, eventually_linear_le_two_pow (F * (q + 1)) one_pos]
      with z step assumed linear L (small : L ≤ q * z)
    have loss : F * (L + z) ≤ F * (q + 1) * z := by nlinarith
    rw [Nat.div_one, mul_add] at linear
    exact step L (by omega) fun v longer => assumed v longer _ (loss.trans (Nat.mul_le_mul_left _ longer))
  · obtain ⟨r, pos, h⟩ := above_subexponentialSize h
    obtain ⟨r', pos', h'⟩ := above_subexponentialSize h'
    refine UpTo.subexponentially (s := (r + r') * 2) (eventually_atTop.1 ?_) (by omega)
    have assumed := inBits (h.larger_root pos (r.le_add_right r')) (h'.larger_root pos' (r'.le_add_left r))
    filter_upwards [step, eventually_forall_ge_atTop.2 assumed, eventually_loss_le F (r := r + r') (by omega)]
      with z step assumed loss L small
    exact step L ((loss L small).trans (Nat.pow_le_pow_right two_pos (z.div_le_self _))) fun v longer =>
      assumed v longer _ ((loss L small).trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right longer)))

end ThreeXors.Paper
