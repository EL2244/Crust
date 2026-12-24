import PlainMinRank.Rules.Pads

/-!
# Ignoring polynomial losses

The paper's relation ≈ ignores polynomial factors in the advantage. Here that is expressed by a filter. All sizes are powers,
with constant exponents, of one large number `q`, which will be a very small power of the size of the final instance. Then
`∀ᶠ s in l, s.tests.Near s.ε μ ν` is read as "for large `q`, the advantage is negligible". With sizes of this form nothing has to
be rounded, and a spare factor `q` pays for any constant.
-/

noncomputable section
namespace PlainMinRank

/-- The attackers, the unit of size, and the advantage that is allowed. -/
structure Scale where
  tests : Tests
  q : ℕ
  ε : ℝ

/-- A meaning of "for large `q`, and with negligible advantage". -/
class Regime (l : Filter Scale) : Prop where
  large (n : ℕ) : ∀ᶠ s in l, n ≤ s.q
  power_of_two : ∀ᶠ s in l, ∃ N, s.q = 2 ^ N
  /-- Exponentially small probabilities are negligible. -/
  small : ∀ᶠ s in l, 1 / 2 ^ s.q ≤ s.ε
  /-- A factor `q` in the advantage does not matter. -/
  absorb_one {P : Scale → Prop} : (∀ᶠ s in l, P ⟨s.tests, s.q, s.q * s.ε⟩) → ∀ᶠ s in l, P s

namespace Regime
variable {l : Filter Scale} [Regime l]

/-- It suffices to prove a claim with a polynomially larger advantage. -/
theorem absorb (c : ℕ) {P : Scale → Prop} (h : ∀ᶠ s in l, P ⟨s.tests, s.q, (s.q ^ c : ℕ) * s.ε⟩) : ∀ᶠ s in l, P s := by
  induction c with
  | zero => simpa using h
  | succ c ih => exact ih (absorb_one (by simpa only [pow_succ, Nat.cast_mul, mul_assoc] using h))

theorem pos (l : Filter Scale) [Regime l] : ∀ᶠ s in l, 0 < s.ε := small.mono fun _ h => lt_of_lt_of_le (by positivity) h

/-- Every probability `2⁻ⁿ` with `n ≥ q` is negligible. -/
theorem small_of_le (l : Filter Scale) [Regime l] : ∀ᶠ s in l, ∀ n, s.q ≤ n → 1 / 2 ^ n ≤ s.ε :=
  small.mono fun _ h _ hn => le_trans (by gcongr; norm_num) h

end Regime
end PlainMinRank
