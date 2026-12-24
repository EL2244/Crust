import GraphIsomorphism.Groups.CameronGroups
import Shared.LinearAlgebra.GrowthTactic

/-!
# Thick primitive groups are giants (Corollary 5.6(b))

A primitive group of degree at most `m` that is not a giant has at most `O(√m)!` elements, and so has thickness `O(√m)`.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Filter MulAction Nat

/-- On at most `m` points, a primitive group of thickness above `t` is a giant, and there is no room for one such group
inside the blocks of another. The paper takes `t = m ^ (3/4)`. -/
structure Threshold (m t : ℕ) : Prop where
  eight_le : 8 ≤ t
  le_sq : m ≤ t * t
  giant : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (P : Subgroup (Perm Y)), IsPreprimitive P Y → Nat.card Y ≤ m →
    t < thickness P → alternatingGroup Y ≤ P

variable {Y : Type} {P : Subgroup (Perm Y)} {k j r : ℕ}

theorem IsCameron.card_le_factorial (h : IsCameron k j r P) : Nat.card P ≤ (k * r)! := by
  obtain ⟨Q, -, le⟩ := h.exists_top
  calc Nat.card P
    _ ≤ k ! ^ r * r ! := le.trans (Nat.mul_le_mul_left _ (by simpa using GraphIsomorphism.card_le_factorial Q))
    _ ≤ (k * r)! := Nat.le_of_dvd (factorial_pos _) <| Dvd.intro_left (uniformBell r k) <| by
      rw [← mul_assoc, uniformBell_mul_eq r (Nat.ne_zero_of_lt h.two_le), mul_comm]

/-- A Cameron group that is not a giant has `k r = O(√m)`. -/
theorem IsCameron.sq_le_degree (h : IsCameron k j r P) (other : ¬(j = 1 ∧ r = 1)) :
    k * r * (k * r) ≤ 8 * Nat.card Y := by
  have ⟨one_le, pos, half, _⟩ := h
  obtain rfl | ⟨s, rfl⟩ : r = 1 ∨ ∃ s, r = s + 2 := or_iff_not_imp_left.2 fun _ => ⟨r - 2, by omega⟩
  · have pairs := choose_mono_of_le_half (i := 2) (by omega) half
    rw [choose_two_right, Nat.mul_sub_one] at pairs
    have := Nat.mul_le_mul_right k (by omega : 2 ≤ k)
    rw [h.degree_eq, pow_one, Nat.mul_one]
    omega
  · calc k * (s + 2) * (k * (s + 2))
      _ = k ^ 2 * ((s + 2) * (s + 2)) := by ring
      _ ≤ k ^ 2 * (2 * 2 ^ (s + 2)) := Nat.mul_le_mul_left _ (mul_self_le_two_pow _)
      _ = 8 * (2 ^ s * k ^ 2) := by ring
      _ ≤ 8 * (k ^ s * k ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s))
      _ ≤ _ := Nat.mul_le_mul_left _ ((pow_add ..).ge.trans h.pow_le_degree)

/-- **Corollary 5.6(b).** -/
theorem Cameron.threshold_sqrt (h : Cameron) : ∀ᶠ m in atTop, ∀ t, 8 * m ≤ t * t → Threshold m t := by
  obtain ⟨c, h⟩ := h
  have polylog : ∀ᶠ m : ℕ in atTop, (c * (Nat.log 2 m + 1) ^ 2) ^ 2 < m := by growth
  filter_upwards [polylog, eventually_ge_atTop 8] with m polylog large t root
  have eight : 8 ≤ t := Nat.mul_self_le_mul_self_iff.1 (by omega)
  refine ⟨eight, by omega, fun Y _ _ P primitive small thick => ?_⟩
  have big : ¬Nat.card P ≤ t ! := fun le => absurd (thickness_le_of_card_le (by omega) le) (not_le.2 thick)
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.1
    (not_le.1 fun le => big ((card_le_factorial P).trans (Nat.factorial_le (by omega))))
  rcases h Y P primitive with ⟨k, j, r, cameron⟩ | le
  · by_cases giant : j = 1 ∧ r = 1
    · obtain ⟨rfl, rfl⟩ := giant
      exact cameron.alternatingGroup_le
    have := cameron.sq_le_degree giant
    exact absurd (cameron.card_le_factorial.trans (Nat.factorial_le (Nat.mul_self_le_mul_self_iff.1 (by omega)))) big
  · have lt : c * (Nat.log 2 m + 1) ^ 2 < t := lt_of_pow_lt_pow_left' 2 (by rw [sq t]; omega)
    refine absurd (le.trans ?_) big
    calc Nat.card Y ^ (c * Nat.log 2 (Nat.card Y))
      _ ≤ (2 ^ (Nat.log 2 m + 1)) ^ (c * (Nat.log 2 m + 1)) :=
        (Nat.pow_le_pow_left (small.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le) _).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos _)
            (Nat.mul_le_mul_left c (Nat.le_succ_of_le (Nat.log_mono_right small))))
      _ = (1)! * (1 + 1) ^ (c * (Nat.log 2 m + 1) ^ 2) := by rw [factorial_one, Nat.one_mul, ← pow_mul]; congr 1; ring
      _ ≤ t ! := factorial_mul_pow_le_factorial.trans (Nat.factorial_le (by omega))

/-- For large `m`, anything from `m ^ (3/4)` on is a threshold. -/
theorem Cameron.threshold (h : Cameron) : ∀ᶠ m in atTop, ∀ t, m ^ 3 ≤ t ^ 4 → Threshold m t := by
  filter_upwards [h.threshold_sqrt, eventually_ge_atTop 64] with m h large t root
  refine h t <| (Nat.pow_le_pow_iff_left two_ne_zero).1 <| calc
    (8 * m) ^ 2 = m ^ 2 * 64 := by ring
    _ ≤ m ^ 3 := Nat.mul_le_mul_left _ large
    _ ≤ (t * t) ^ 2 := root.trans_eq (by ring)

end GraphIsomorphism
