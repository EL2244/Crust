import Shared.LinearAlgebra.Logb

/-!
# The sizes of the attacks

The quantum attack holds `s` targets and makes `u` rounds of Grover's search. The classical attack with long messages takes `u`
steps toward `s` chains of length `u`. Both succeed with probability about `s u² / N`, as long as that is small.
-/

namespace AdviceCollisions.Attacks
variable {N s u : ℕ}

/-- `S` bits have room for about `S / (3 lg N)` targets, each with its pair of blocks. -/
theorem exists_room (hN : 2 ≤ N) (S : ℕ) : ∃ s : ℕ, (∀ s' ≤ s, (N ^ 3) ^ s' ≤ 2 ^ S) ∧ S / Real.logb 2 N ≤ 3 * (s + 1) := by
  refine ⟨Nat.log (N ^ 3) (2 ^ S), fun _ => Nat.pow_le_of_le_log (Nat.two_pow_pos S).ne', ?_⟩
  have full : (2 : ℝ) ^ S ≤ (N ^ 3) ^ (Nat.log (N ^ 3) (2 ^ S) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (Nat.one_lt_pow (n := 3) (by decide) hN) (2 ^ S)).le
  have logs := Real.logb_le_logb_of_le one_lt_two (by positivity) full
  rw [Real.logb_two_two_pow, Real.logb_pow, Real.logb_pow] at logs
  rw [div_le_iff₀ (Real.logb_pos one_lt_two (by exact_mod_cast hN))]
  push_cast at logs
  linarith

/-- The sizes are positive, and `s u² / N` is small. -/
structure Modest (N s u : ℕ) : Prop where
  one_le_s : 1 ≤ s
  one_le_u : 1 ≤ u
  small : 16 * (s * u ^ 2) ≤ N

namespace Modest

theorem one_le (h : Modest N s u) : 1 ≤ s * u ^ 2 := Nat.mul_pos h.one_le_s (Nat.pow_pos h.one_le_u)

theorem sixteen_le (h : Modest N s u) : 16 ≤ N := (Nat.mul_le_mul_left 16 h.one_le).trans h.small

theorem add_le (h : Modest N s u) : s + 8 * u ^ 2 ≤ N := by
  have : s ≤ s * u ^ 2 := Nat.le_mul_of_pos_right s (Nat.pow_pos h.one_le_u)
  have : u ^ 2 ≤ s * u ^ 2 := Nat.le_mul_of_pos_left _ h.one_le_s
  have := h.small
  omega

theorem one_div_le (h : Modest N s u) : (1 / (32 * N) : ℝ) ≤ s * u ^ 2 / (32 * N) :=
  div_le_div_of_nonneg_right (by exact_mod_cast h.one_le) (by positivity)

end Modest

/-- Sizes that are too large can be cut down so that `s u² / N` is a constant. -/
theorem exists_modest_of_lt (hN : 16 ≤ N) (hs : 1 ≤ s) (hu : 1 ≤ u) (large : N < 16 * (s * u ^ 2)) :
    ∃ s' ≤ s, ∃ u' ≤ u, Modest N s' u' ∧ N ≤ 64 * (s' * u' ^ 2) := by
  rcases Nat.lt_or_ge N (16 * u ^ 2) with long | short
  · obtain ⟨v, below, above⟩ : ∃ v, v ^ 2 ≤ N / 16 ∧ N / 16 < (v + 1) ^ 2 := ⟨_, Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
    have one_le : 1 ≤ v := Nat.pos_of_ne_zero fun zero => by rw [zero] at above; omega
    have double : (v + 1) ^ 2 ≤ 4 * v ^ 2 := (Nat.pow_le_pow_left (by omega : v + 1 ≤ 2 * v) 2).trans_eq (by ring)
    exact ⟨1, hs, v, (Nat.pow_le_pow_iff_left (n := 2) (by decide)).1 (by omega), ⟨le_rfl, one_le, by omega⟩, by omega⟩
  · have pos : 0 < 16 * u ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hu)
    have one_le : 1 ≤ N / (16 * u ^ 2) := Nat.div_pos short pos
    have below := Nat.div_mul_le_self N (16 * u ^ 2)
    have above := Nat.lt_mul_div_succ N pos
    refine ⟨N / (16 * u ^ 2), Nat.div_le_of_le_mul (by linarith), u, le_rfl, ?_⟩
    generalize N / (16 * u ^ 2) = s' at one_le below above
    exact ⟨⟨one_le, hu, by linarith⟩, by linarith [Nat.mul_le_mul_right (u ^ 2) one_le]⟩

/-- So it is enough to analyze an attack for modest sizes. -/
theorem exists_modest (hN : 16 ≤ N) (hs : 1 ≤ s) (hu : 1 ≤ u) {x : ℝ} (hx : x ≤ 256 * (s * u ^ 2)) :
    ∃ s' ≤ s, ∃ u' ≤ u, Modest N s' u' ∧ 1 / 8192 * min 1 (x / N) ≤ s' * u' ^ 2 / (32 * N) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rcases Nat.lt_or_ge N (16 * (s * u ^ 2)) with large | small
  · obtain ⟨s', s_le, u', u_le, modest, constant⟩ := exists_modest_of_lt hN hs hu large
    have : (N : ℝ) ≤ 64 * (s' * u' ^ 2) := by exact_mod_cast constant
    refine ⟨s', s_le, u', u_le, modest, (le_div_iff₀ (by positivity)).2 ?_⟩
    linarith [mul_le_mul_of_nonneg_right (min_le_left 1 (x / N)) pos.le]
  · refine ⟨s, le_rfl, u, le_rfl, ⟨hs, hu, small⟩, (le_div_iff₀ (by positivity)).2 ?_⟩
    linarith [(le_div_iff₀ pos).1 (min_le_right 1 (x / N))]

end AdviceCollisions.Attacks
