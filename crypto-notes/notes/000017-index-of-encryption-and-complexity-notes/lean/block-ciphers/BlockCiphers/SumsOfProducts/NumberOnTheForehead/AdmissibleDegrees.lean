import Mathlib
import Foundations.Extra

/-! The invariant `Admissible` keeps track of the degrees along a chain of masked vectors. It holds at the start and
is preserved by each step. After sufficiently many steps the bound on the degree in the current vector is halved,
which allows the exponent to be doubled (`Admissible.double`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

/-- Admissibility of the triple `(e, i, p)` after `u` steps taken with the exponent `2 ^ s ρ₀`. -/
structure Admissible (κ ρ₀ D s u e i p : ℕ) : Prop where
  degree : e + p ≤ D
  halved : 2 ^ s * i ≤ κ
  spent : p + 2 ^ s * ρ₀ * i ≤ (s + 1) * (ρ₀ * κ)
  progress : 2 ^ (s + 1) * i ≤ κ ∨ 2 * e + u * (ρ₀ * κ) ≤ 2 * D

namespace Admissible

variable {κ ρ₀ D L s u e i p : ℕ}

theorem start (κ ρ₀ D : ℕ) : Admissible κ ρ₀ D 0 0 D κ 0 := ⟨by simp, by simp, by simp, by simp⟩

theorem cost_le (h : Admissible κ ρ₀ D s u e i p) : 2 ^ s * ρ₀ * i ≤ ρ₀ * κ :=
  calc 2 ^ s * ρ₀ * i = ρ₀ * (2 ^ s * i) := by ring
    _ ≤ ρ₀ * κ := Nat.mul_le_mul_left _ h.halved

theorem exponent_le (h : Admissible κ ρ₀ D s u e i p) (hi : 0 < i) (hκ : κ ≤ 2 ^ L) : s ≤ L :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 ((Nat.le_mul_of_pos_right _ hi).trans (h.halved.trans hκ))

theorem degree_le_half (h : Admissible κ ρ₀ D s u e i p) (hs : s ≤ L) (hD : 6 * (L + 1) * (ρ₀ * κ) ≤ D)
    (he : e < 2 * (ρ₀ * κ)) : e + p ≤ D / 2 := by
  have hp : p ≤ (L + 1) * (ρ₀ * κ) :=
    (Nat.le_add_right ..).trans (h.spent.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)))
  have hδ : ρ₀ * κ ≤ (L + 1) * (ρ₀ * κ) := Nat.le_mul_of_pos_left _ L.succ_pos
  rw [mul_assoc] at hD
  omega

/-- A single step: each of the `i + k` factors costs `2 ^ s ρ₀`, and masks replace `k` of them. -/
theorem step {k : ℕ} (h : Admissible κ ρ₀ D s u e (i + k) p) (he : 2 ^ s * ρ₀ * (i + k) ≤ e) :
    Admissible κ ρ₀ D s (u + 1) (e - 2 ^ s * ρ₀ * (i + k)) i (p + 2 ^ s * ρ₀ * k) := by
  have hmul := mul_add (2 ^ s * ρ₀) i k
  refine ⟨by have := h.degree; omega, (Nat.mul_le_mul_left _ (i.le_add_right k)).trans h.halved,
    by have := h.spent; omega, or_iff_not_imp_left.2 fun hi => ?_⟩
  have hik : κ < 2 ^ (s + 1) * (i + k) := (not_le.1 hi).trans_le (Nat.mul_le_mul_left _ (i.le_add_right k))
  have hprogress := h.progress.resolve_left hik.not_ge
  have hδ : ρ₀ * κ ≤ 2 * (2 ^ s * ρ₀ * (i + k)) :=
    calc ρ₀ * κ ≤ ρ₀ * (2 ^ (s + 1) * (i + k)) := Nat.mul_le_mul_left _ hik.le
      _ = 2 * (2 ^ s * ρ₀ * (i + k)) := by ring
  rw [add_mul u, one_mul]
  omega

/-- After sufficiently many steps `i` is halved, which allows doubling the exponent. -/
theorem double (h : Admissible κ ρ₀ D s u e i p) (hu : 2 * D < u * (ρ₀ * κ)) :
    Admissible κ ρ₀ D (s + 1) 0 e i p := by
  refine ⟨h.degree, h.progress.resolve_right (by omega), ?_, .inr (by have := h.degree; omega)⟩
  calc p + 2 ^ (s + 1) * ρ₀ * i = p + 2 ^ s * ρ₀ * i + 2 ^ s * ρ₀ * i := by ring
    _ ≤ (s + 1) * (ρ₀ * κ) + ρ₀ * κ := add_le_add h.spent h.cost_le
    _ = (s + 1 + 1) * (ρ₀ * κ) := by ring

/-- Taking `(s, u)` to be the quotient and the remainder of the number of steps on division by `N`. -/
theorem succ_div_mod {τ N : ℕ} (h : Admissible κ ρ₀ D (τ / N) (τ % N + 1) e i p) (hN : 2 * D < N * (ρ₀ * κ)) :
    Admissible κ ρ₀ D ((τ + 1) / N) ((τ + 1) % N) e i p := by
  have hpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  rw [← Nat.mod_add_mod]
  rcases (Nat.succ_le_of_lt (Nat.mod_lt τ hpos)).eq_or_lt with hlast | hlt
  · have hmod : (τ + 1) % N = 0 := by rw [← Nat.mod_add_mod, ← Nat.succ_eq_add_one, hlast, Nat.mod_self]
    rw [Nat.succ_div_of_mod_eq_zero hmod, Nat.mod_add_mod, hmod]
    exact h.double (by rwa [← Nat.succ_eq_add_one, hlast])
  · have hmod : (τ % N + 1) % N = τ % N + 1 := Nat.mod_eq_of_lt hlt
    rwa [Nat.succ_div_of_mod_ne_zero (by rw [← Nat.mod_add_mod, hmod]; omega), hmod]

end Admissible

end Pke.Keys.Forehead
