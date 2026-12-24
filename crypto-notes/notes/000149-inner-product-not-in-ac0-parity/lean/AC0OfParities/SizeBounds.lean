import AC0OfParities.ExplicitBounds
import AC0OfParities.Asymptotics

/-!
# The size of a circuit that computes inner product (Theorem 1.2(a))

A circuit of size `2 ^ ℓ` and depth `h + 1` equals a polynomial in parities of degree `O(ℓ) ^ (2h)` on three quarters of the
inputs. For inner product this takes degree `Ω(√m)`, so `ℓ = Ω(m ^ (1 / (4h)))`. That is the sharper exponent of Section 5, and
the exponent of Theorem 1.2(a) follows by giving up one level.
-/

namespace AC0OfParities

open Filter

variable {m ℓ h : ℕ}

/-- Bound (c) of Theorem 6.1 holds for one more level, if `w` is multiplied by 3. -/
theorem sharper_advantage_bound {C : (Fin m ⊕ Fin m → ZMod 2) → ZMod 2} {w t : ℕ} (hm : 1 ≤ m) (hℓ : 3 ≤ ℓ)
    (hw : w = 3 * (10 * ℓ ^ 2) ^ h) (circuit : HasCircuit (parities _) C (2 ^ ℓ) (h + 1)) (ht : 100 * t ^ 3 * w ^ 2 ≤ 2 * m) :
    advantage C (IP m) ≤ 2 * Real.exp (-t / 8) :=
  (farFromPolynomials_parities hm).advantage_le_exp (w := w)
    (hw ▸ circuit.hasProbabilisticPolynomial_quarter (sumClosed_polynomials _ 1) hℓ)
    (Nat.succ_le_of_lt (by rw [hw]; positivity)) (by exact_mod_cast ht)

/-- If a circuit of size `2 ^ ℓ` and depth `h + 1` computes inner product, then `m ≤ (10ℓ) ^ (4h)`. -/
theorem le_of_computes_IP (circuit : HasCircuit (parities _) (IP m) (2 ^ ℓ) (h + 1)) (hm : 1 ≤ m) (hℓ : 3 ≤ ℓ) (hh : 1 ≤ h) :
    m ≤ (10 * ℓ) ^ (4 * h) := by
  have close := circuit.hasProbabilisticPolynomial_quarter (sumClosed_polynomials _ 1) hℓ
  have pos : 0 < 3 * (10 * ℓ ^ 2) ^ h := by positivity
  generalize hw : 3 * (10 * ℓ ^ 2) ^ h = w at close pos
  have half : 1 / 2 ≤ 1 / 4 + w / √(2 * m) :=
    (advantage_self _).ge.trans (close.advantage_le fun P => (farFromPolynomials_parities hm).mask P w pos)
  have square : (m : ℝ) ≤ 8 * w ^ 2 := by linarith [le_of_half_le half]
  calc m ≤ 8 * w ^ 2 := by exact_mod_cast square
    _ = 72 * ((10 * ℓ ^ 2) ^ 2) ^ h := by rw [← hw, mul_pow, pow_right_comm _ h, ← mul_assoc]; rfl
    _ ≤ 100 ^ h * ((10 * ℓ ^ 2) ^ 2) ^ h := Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by omega) 100))
    _ = (10 * ℓ) ^ (4 * h) := by rw [← mul_pow, pow_mul]; congr 1; ring

/-- So in depth `h + 1`, the size is at least `2 ^ (m ^ (1 / (4h)) / 20)`. -/
theorem eventually_le_size (hh : 1 ≤ h) : ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    HasCircuit (parities _) (IP m) s (h + 1) → (2 : ℝ) ^ (1 / 20 * (m : ℝ) ^ (1 / (4 * h) : ℝ)) ≤ s := by
  have exponent : (0 : ℝ) < 1 / (4 * h) := by positivity
  have large : ∀ᶠ m : ℕ in atTop, 60 ≤ (m : ℝ) ^ (1 / (4 * h) : ℝ) := by
    generalize (1 / (4 * h) : ℝ) = α at exponent
    growth
  filter_upwards [large, eventually_ge_atTop 1] with m large hm s circuit
  have root (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (size : s ≤ 2 ^ ℓ) : (m : ℝ) ^ (1 / (4 * h) : ℝ) ≤ 10 * ℓ := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)]
    exact_mod_cast le_of_computes_IP (circuit.mono size le_rfl) hm hℓ hh
  generalize (m : ℝ) ^ (1 / (4 * h) : ℝ) = x at large root ⊢
  by_contra! small
  have lower := Nat.le_ceil (1 / 20 * x)
  have upper := Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 / 20 * x)
  have := root ⌈1 / 20 * x⌉₊ (by exact_mod_cast (by linarith : (3 : ℝ) ≤ ⌈1 / 20 * x⌉₊))
    (by exact_mod_cast small.le.trans (Real.rpow_le_rpow_of_exponent_le one_le_two lower))
  linarith

/-- **Theorem 1.2(a).** -/
theorem size_lower_bound : SizeLowerBound := fun h hh =>
  ⟨1 / 20, by norm_num, (eventually_le_size hh).mono fun _ bound s circuit => bound s (circuit.mono le_rfl h.le_succ)⟩

/-- The exponent `1 / (4h - 4)` of Section 5. -/
theorem sharper_size_lower_bound : SharperSizeLowerBound := by
  intro h two
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [show (4 * (h + 1 : ℕ) - 4 : ℝ) = 4 * h by push_cast; ring]
  exact ⟨1 / 20, by norm_num, eventually_le_size (by omega)⟩

end AC0OfParities
