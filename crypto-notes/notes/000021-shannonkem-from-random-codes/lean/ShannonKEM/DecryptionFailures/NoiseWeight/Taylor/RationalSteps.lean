import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.Recursion
/-! One step of the Taylor computation, in rational numbers. `Rule` comes down to a short list of
linear inequalities (`cased`), a bound follows from those of the two preceding weights (`put`), and
rounding errors obey a recurrence of their own (`err`). `OneCell.lean` applies these to the packed
digits. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Counting Scheme
variable {n l ta t v Q o c a z u i : ℕ} {W W' : ℕ → ℚ} {r : ℚ}
/-- The listed inequalities cover the possible cases for a position, and so give `Rule` for the
bounds `2 ^ k * W k` and `2 ^ k * W' k`. -/
theorem cased (a0 a1 a2 a3 : ℚ) (p : 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3) (q : ∀ y : ℕ, y = a ∨ y = z → a0 * y + a1 * Q + a2 * (o * u) + a3 * (c * Nat.choose u 2) ≤ r)
    (h0 : 4 * W 2 ≤ a0 + a1 ∧ 12 * W 2 + 8 * W 3 ≤ 3 * a0 + 4 * a1 ∧ 24 * W 2 + 32 * W 3 + 16 * W 4 ≤ 6 * a0 + 11 * a1 ∧ 40 * W 2 + 80 * W 3 + 80 * W 4 + 32 * W 5 ≤ 10 * a0 + 26 * a1)
    (h1 : 1 ≤ u → 4 * W' 1 ≤ a0 + a1 + a2 ∧ 8 * W' 1 + 4 * W' 2 ≤ 3 * a0 + 4 * a1 + a2 ∧ 12 * W' 1 + 12 * W' 2 + 8 * W' 3 ≤ 6 * a0 + 11 * a1 + a2 ∧ 16 * W' 1 + 24 * W' 2 + 32 * W' 3 + 16 * W' 4 ≤ 10 * a0 + 26 * a1 + a2)
    (h2 : 2 ≤ u → 4 * W 0 ≤ a0 + a1 + 2 * a2 + a3 ∧ 4 * W 0 ≤ 3 * a0 + 4 * a1 + 2 * a2 + a3 ∧ 4 * W 0 + 4 * W 2 ≤ 6 * a0 + 11 * a1 + 2 * a2 + a3 ∧ 4 * W 0 + 12 * W 2 + 8 * W 3 ≤ 10 * a0 + 26 * a1 + 2 * a2 + a3)
    (h3 : 3 ≤ u → 4 * W 0 + 4 * W' 1 ≤ 6 * a0 + 11 * a1 + 3 * a2 + 3 * a3 ∧ 4 * W 0 + 8 * W' 1 + 4 * W' 2 ≤ 10 * a0 + 26 * a1 + 3 * a2 + 3 * a3)
    (h4 : 4 ≤ u → 8 * W 0 ≤ 6 * a0 + 11 * a1 + 4 * a2 + 6 * a3 ∧ 8 * W 0 ≤ 10 * a0 + 26 * a1 + 4 * a2 + 6 * a3) :
    Rule l Q o c a z u (fun k => 2 ^ k * W k) (fun k => 2 ^ k * W' k) r := ⟨a0, a1, a2, a3, p, ⟨q a (.inl rfl), q z (.inr rfl)⟩, fun p k _ e x y => by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  all_goals
    (try replace h1 := h1 (by omega)); (try replace h2 := h2 (by omega)); (try replace h3 := h3 (by omega)); (try replace h4 := h4 (by omega))
    obtain rfl | rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    all_goals first | omega | (simp +decide only [spot, far, Nat.choose, bend, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.min_def, ite_true, ite_false, Rat.natCast_ofNat]; clear q; lin)⟩
/-- The rule can be scaled. -/
theorem Rule.mul {x : ℚ} (e : 0 ≤ x) : Rule l Q o c a z u W W' r → Rule l Q o c a z u (fun k => x * W k) (fun k => x * W' k) (x * r)
  | ⟨a0, a1, a2, a3, p, q, h⟩ => ⟨x * a0, x * a1, x * a2, x * a3, ⟨Rat.mul_nonneg e p.1, Rat.mul_nonneg e p.2.1, Rat.mul_nonneg e p.2.2⟩,
    ⟨by have := mul_le_mul_of_nonneg_left q.1 e; keep this; lin, by have := mul_le_mul_of_nonneg_left q.2 e; keep this; lin⟩, fun p k b c d f => by
      have := mul_le_mul_of_nonneg_left (h p k b c d f) e
      simp only [spot, far] at this ⊢
      split <;> rename_i w <;> simp only [w, ite_true, ite_false] at this <;> keep this <;> lin⟩
/-- The number `γ n l ta t v j u` is the term of weight `j - 1`, and is zero for `j = 0`. -/
def γ (n l ta t v : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | i + 1, u => Nat.choose t i * g n l ta v i u
/-- The recurrence for these terms. -/
theorem γ_step : γ n l ta t v (i + 2) u * (i + 1) = (t - i) * ((n - 2 * ta * u) * γ n l ta t v (i + 1) u + ta * (l - u) * γ n l ta t v (i + 1) (u + 1) - (n - i + 1) * (t - i + 1) * γ n l ta t v i u) := by
  have e := cast_choose_succ t i
  rw [γ, γ, γ, g]
  cases i with
  | zero => rw [γ]; simp only [Rat.natCast_ofNat] at *; grind
  | succ i => have e' := cast_choose_succ t i; rw [γ, Nat.add_sub_cancel]; rw [Nat.cast_succ] at *; grind
/-- This is one step of the recurrence for the bounds `Bd`, in units of `ν * 2 ^ u`. -/
theorem put {ν al be τ y w x : ℚ} {s} (X : Bool → ℕ → ℚ) (p : 0 ≤ ν ∧ 0 ≤ al ∧ i < t ∧ be = (t - i - 1) * (t - i) * ((i + 1) * i))
    (h : ∀ s k, k ≤ 5 → Bd n l ta t v Q o c a z (i + 2) s (u + k) (al * ν * 2 ^ (u + k) * X s k)) (h' : Bd n l ta t v Q o c a z (i + 1) s u (i * (i + 1) * ν * 2 ^ u * y))
    (R : Rule l Q o c a z u (fun k => 2 ^ k * X s k) (fun k => 2 ^ k * X (!s) k) r) (G : sgn s * γ n l ta t v (i + 2) u ≤ τ * ν * 2 ^ u * x) (e : τ * x + al * r + be * y ≤ τ * w) :
    Bd n l ta t v Q o c a z (i + 3) s u (τ * ν * 2 ^ u * w) := by
  have q : 0 ≤ ν * 2 ^ u := Rat.mul_nonneg p.1 (pow_nonneg (by decide) _)
  refine .step (fun s k => al * (ν * 2 ^ u) * (2 ^ k * X s k)) p.2.2.1 (fun s k b => (h s k b).more (le_of_eq (by rw [pow_add]; keep; grind))) h' (R.mul (Rat.mul_nonneg p.2.1 q)) ?_
  have := mul_le_mul_of_nonneg_left e q
  rw [p.2.2.2] at this
  rw [γ] at G; rw [Nat.cast_succ]
  generalize sgn s * _ = y at *; generalize (2 : ℚ) ^ u = y at *
  keep this G; lin
/-- This bounds the error made in replacing the term `g` by its rounded value `τ * ω * z`. -/
theorem err {ω x τ ε j m A B C g g0 g1 g2 z z0 z1 z2 e e0 e1 e2 : ℚ} (p : 0 ≤ ω ∧ 0 < j + 1 ∧ 0 ≤ m ∧ 0 ≤ A ∧ 0 ≤ C) (q : g * (j + 1) = m * (A * g0 + B * g1 - C * g2))
    (h0 : ε * (g0 - (j + 1) * x * ω * z0) ≤ (j + 1) * x * ω * e0) (h1 : B * (ε * (g1 - (j + 1) * x * ω * 2 * z1)) ≤ B * ((j + 1) * x * ω * 2 * e1)) (h2 : -ε * (g2 - j * (j + 1) * ω * z2) ≤ j * (j + 1) * ω * e2)
    (h : ε * (m * x * A * z0 + m * x * (2 * B) * z1 - m * j * C * z2 - τ * z) + (m * x * A * e0 + m * x * (2 * B) * e1 + m * j * C * e2) ≤ τ * e) : ε * (g - τ * ω * z) ≤ τ * ω * e := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p
  refine Rat.le_of_mul_le_mul_right ?_ p2
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 p4) p3; have b := mul_le_mul_of_nonneg_left h1 p3; have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 p5) p3; have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h p1) (Rat.le_of_lt p2)
  have e := le_of_eq (congrArg (ε * ·) q)
  keep a b c d e; lin
end ShannonKEM.Slots.Taylor
