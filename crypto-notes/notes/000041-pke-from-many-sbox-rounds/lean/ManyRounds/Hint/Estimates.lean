import Foundations.Math.Growth
import ManyRounds.Hint.Parameters

/-! # Inequalities between the parameters -/

namespace ManyRounds
open Pke Filter

variable {R D u : ℕ}

theorem gap_ge : 100 ≤ gap R D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem gap_pos : 0 < gap R D := lt_of_lt_of_le (by decide) gap_ge

theorem seedLength_le_repeats (j : ℕ) : seedLength R D u ≤ repeats R D u j :=
  Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos gap_pos)) _

theorem repeats_antitone {i j : ℕ} (h : i ≤ j) : repeats R D u j ≤ repeats R D u i :=
  Nat.pow_le_pow_right (seedLength_pos R D u) (Nat.pow_le_pow_right gap_pos (by omega))

theorem repeats_eq_pow_succ {j : ℕ} (h : j < R) : repeats R D u j = repeats R D u (j + 1) ^ gap R D := by
  unfold repeats
  rw [← pow_mul, ← pow_succ, show R - (j + 1) + 1 = R - j by omega]

theorem seedLength_pow_le_repeats {j : ℕ} (h : j < R) : seedLength R D u ^ gap R D ≤ repeats R D u j := by
  rw [repeats_eq_pow_succ h]
  exact Nat.pow_le_pow_left (seedLength_le_repeats _) _

/-- Even a high power of the number of repetitions is below the size of the field. -/
theorem repeats_pow_le (j : ℕ) {k : ℕ} (hk : k ≤ 100 * gap R D) : repeats R D u j ^ k ≤ 2 ^ u := by
  refine (Nat.pow_le_pow_left (repeats_antitone (Nat.zero_le j)) k).trans
    ((Nat.pow_le_pow_right (repeats_pos R D u 0) hk).trans ?_)
  unfold repeats seedLength
  rw [← pow_mul, ← pow_mul, show gap R D ^ (R - 0) * (100 * gap R D) = 100 * gap R D ^ (R + 1) by
    rw [Nat.sub_zero]; ring]
  exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)

/-- The seeds are eventually longer than any multiple of u². -/
theorem eventually_mul_sq_le_seedLength (R D c : ℕ) : ∀ᶠ u in atTop, c * u ^ 2 ≤ seedLength R D u := by
  obtain ⟨M, hM⟩ : ∃ M, M = 100 * gap R D ^ (R + 1) := ⟨_, rfl⟩
  have pos : 0 < M := hM ▸ Nat.mul_pos (by decide) (Nat.pow_pos gap_pos)
  have ev : ∀ᶠ v : ℕ in atTop, c * (M * (v + 1)) ^ 2 ≤ 2 ^ v := by growth
  obtain ⟨v, ev⟩ := eventually_atTop.1 ev
  refine eventually_atTop.2 ⟨v * M, fun u hu => ?_⟩
  rw [seedLength, ← hM]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_mul_div_succ u pos).le 2)).trans
    (ev _ ((Nat.le_div_iff_mul_le pos).2 hu))

theorem eventually_le_seedLength (R D c : ℕ) : ∀ᶠ u in atTop, c ≤ seedLength R D u := by
  filter_upwards [eventually_mul_sq_le_seedLength R D c, eventually_ge_atTop 1] with u h hu
  exact (Nat.le_mul_of_pos_right c (Nat.pow_pos hu)).trans h

theorem eventually_large (wide : 300 * (R + 1) ≤ D) : ∀ᶠ u in atTop, Large R D u := by
  filter_upwards [eventually_le_seedLength R D (2 ^ gap R D ^ 2), eventually_mul_sq_le_seedLength R D (gap R D ^ 2)]
    with u h h'
  exact ⟨wide, h, by rwa [mul_pow]⟩

theorem Large.gap_sq_le (large : Large R D u) : gap R D ^ 2 ≤ seedLength R D u :=
  Nat.lt_two_pow_self.le.trans large.constants

theorem Large.gap_le (large : Large R D u) : gap R D ≤ seedLength R D u :=
  (Nat.le_self_pow (by decide) _).trans large.gap_sq_le

theorem Large.u_pos (large : Large R D u) : 0 < u := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := gap_ge.trans large.gap_le
  rw [h, seedLength, Nat.zero_div] at this
  omega

/-- The sizes in the four steps of the proof, composed, are still polynomial in N. -/
theorem sizes_are_polynomial (c₁ c₂ c₃ : ℕ) : ∃ c, ∀ u K E, 0 < u → K + c * u ≤ E → ∃ T, 2 ≤ T ∧ 4 ^ u ≤ T ∧
    (4 ^ u) ^ c₁ ≤ T ∧ T ≤ 2 ^ (c * u) ∧ T ^ c₂ ≤ 2 ^ (c * u) ∧ (2 ^ K + 1) * T ^ c₂ ≤ 2 ^ E ∧
    (2 ^ K + T ^ c₂ + 1) * (4 ^ u) ^ c₃ ≤ 2 ^ E := by
  obtain ⟨e, he⟩ : ∃ e, e = (c₁ + 1) * c₂ + c₃ + (c₁ + 1) := ⟨_, rfl⟩
  refine ⟨2 * e, fun u K E pos level => ?_⟩
  have four : 4 ≤ 4 ^ u := Nat.le_self_pow pos.ne' 4
  have power : 2 ^ (2 * e * u) = (4 ^ u) ^ e := by rw [Nat.mul_right_comm, pow_mul, pow_mul]; rfl
  replace level := Nat.pow_le_pow_right two_pos level
  rw [pow_add, power] at level
  rw [power]
  have one := Nat.two_pow_pos K
  clear power
  generalize 4 ^ u = N, 2 ^ K = Z at *
  have up {a b : ℕ} (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right (by omega) h
  have words : N ≤ N ^ (c₁ + 1) := Nat.le_self_pow c₁.succ_ne_zero _
  have size : Z * 4 * (N ^ (c₁ + 1)) ^ c₂ * N ^ c₃ ≤ 2 ^ E :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Z (four.trans words)))).trans
      (le_trans (le_of_eq (by rw [he]; ring)) level)
  refine ⟨N ^ (c₁ + 1), by omega, words, up (by omega), up (by omega), by rw [← pow_mul]; exact up (by omega),
    ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))).trans size,
    le_trans (Nat.mul_le_mul_right _ ?_) size⟩
  have : 0 < (N ^ (c₁ + 1)) ^ c₂ := Nat.pow_pos (by omega)
  generalize (N ^ (c₁ + 1)) ^ c₂ = S at *
  nlinarith only [one, this]

end ManyRounds
