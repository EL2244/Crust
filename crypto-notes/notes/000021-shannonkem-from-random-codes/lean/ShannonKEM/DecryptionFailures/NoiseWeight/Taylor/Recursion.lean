import ShannonKEM.DecryptionFailures.Steps.Ranges
/-! This file defines a recursion `Bd` for bounding the probability that the noise from one secret
vector of the sender has a given weight, scaled by `n.descFactorial t`. The proposition `Noise`,
which is stated but not proved here, says that such a bound holds for every key in a range of total
overlap. The only theorem, `Bd.more`, shows that a bound in `Bd` may be replaced by any larger
one. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Classical Counting Scheme
/-- The sign 1 or -1. -/
def sgn (s : Bool) : ℚ := if s then 1 else -1
/-- The value `g n l t v i u` is `n (n - 1) ... (n - i + 1)` times the probability that the noise
has weight `v`, after taking `u` differences. Here the sender's vector has weight `i`, and the
vectors of the key have weight `t` and disjoint supports. -/
def g (n l t v : ℕ) : ℕ → ℕ → ℚ
  | 0, u => (-1) ^ (u + v) * Nat.choose u v
  | i + 1, u => (n - 2 * t * u) * g n l t v i u + t * (l - u) * g n l t v i (u + 1) - i * (n - i + 1) * g n l t v (i - 1) u
/-- The value `far W p` is the sum of `p.choose k * W k` over `2 ≤ k ≤ 5`. -/
def far (W : ℕ → ℚ) (p : ℕ) : ℚ := Nat.choose p 2 * W 2 + Nat.choose p 3 * W 3 + Nat.choose p 4 * W 4 + Nat.choose p 5 * W 5
/-- The value `spot W W' p k` accounts for one position in which `p` vectors of the key outside a
given set and `k` vectors inside it have a one. Here `W` gives the bounds for the same sign, and
`W'` those for the opposite sign. -/
def spot (W W' : ℕ → ℚ) (p k : ℕ) : ℚ := if k % 2 = 0 then 2 * k * W 0 + far W p else (2 * k - 2) * W 0 + 2 * p * W' 1 + far W' p
/-- This condition ensures that `r` bounds the sum of `spot` over all positions, for a set of `u`
vectors of the key. -/
def Rule (l Q o c a z u : ℕ) (W W' : ℕ → ℚ) (r : ℚ) : Prop := ∃ a0 a1 a2 a3 : ℚ, (0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3) ∧
  (a0 * a + a1 * Q + a2 * (o * u) + a3 * (c * Nat.choose u 2) ≤ r ∧ a0 * z + a1 * Q + a2 * (o * u) + a3 * (c * Nat.choose u 2) ≤ r) ∧
  ∀ p k, p + u ≤ l → k ≤ u → 2 ≤ p + k → p + k ≤ 5 → spot W W' p k ≤ a0 * Nat.choose (p + k) 2 + a1 * bend (p + k) + a2 * k + a3 * Nat.choose k 2
/-- The relation `Bd n l ta t v Q o c a z j s u w` expresses that, on every set of `u` vectors of
the key, `w` bounds `sgn s` times the sum of the first `j - 1` terms in the recursion. -/
inductive Bd (n l ta t v Q o c a z : ℕ) : ℕ → Bool → ℕ → ℚ → Prop
  | start {j s u w} : j ≤ 1 → 0 ≤ w → Bd n l ta t v Q o c a z j s u w
  | void {j s u w} : l < u → Bd n l ta t v Q o c a z j s u w
  | step {i s u w w' r} (W : Bool → ℕ → ℚ) : i ≤ t → (∀ s' k, k ≤ 5 → Bd n l ta t v Q o c a z (i + 1) s' (u + k) (W s' k)) → Bd n l ta t v Q o c a z i s u w →
      Rule l Q o c a z u (W s) (W !s) r → sgn s * (Nat.choose t i * g n l ta v i u) + r + (t - i) * (t - i + 1) * w ≤ w' → Bd n l ta t v Q o c a z (i + 2) s u w'
/-- A bound that `Bd` derives for all terms and the empty set holds for `n.descFactorial t` times
the probability of the noise weight `v`, for every key in the range. -/
def Noise : Prop := ∀ (n l ta t v Q a z : ℕ) (K : OverlapBounds) w, t ≤ n → K.B1 ≤ n + l * ta + Q → Bd n l ta t v Q K.B2 K.B3 a z (t + 2) true 0 w →
  ∀ (κ : Type) [Fintype κ], Nat.card κ = n → ∀ u : Table (Fin l) κ, (∀ i, (cn fun x => u i x = 1) = ta) → InRange K a z u → (Pr fun f : OfWeight κ t => Basic.noiseWeight u f.1 = v) * n.descFactorial t ≤ w
/-- A bound may be raised. -/
theorem Bd.more {n l ta t v Q o c a z j s u w w'} (h : Bd n l ta t v Q o c a z j s u w) (e : w ≤ w') : Bd n l ta t v Q o c a z j s u w' := by
  cases h with
  | start p q => exact .start p (Rat.le_trans q e)
  | void p => exact .void p
  | step W p q r s t => exact .step W p q r s (Rat.le_trans t e)
end ShannonKEM.Slots.Taylor
