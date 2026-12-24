import Theorems.BinaryField

/-! The trace, the half-trace and quadratic equations in a field with `2^m` elements. -/
namespace Standards.GF2
open Finset
variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))]

noncomputable def trace (w : GF2 m r) : GF2 m r := ∑ i ∈ range m, w ^ 2 ^ i
noncomputable def halfTrace (w : GF2 m r) : GF2 m r := ∑ i ∈ range m with i % 2 = 0, w ^ 2 ^ i

theorem trace_add (v w : GF2 m r) : trace (v + w) = trace v + trace w := by
  simp [trace, add_pow_char_pow, sum_add_distrib]

theorem trace_sq (w : GF2 m r) : trace (w ^ 2) = trace w := by
  have := (sum_range_succ (fun i => w ^ 2 ^ i) m).symm.trans (sum_range_succ' ..)
  simp only [pow_card, pow_zero, pow_one, add_left_inj] at this
  rw [trace, trace, this]
  exact sum_congr rfl fun i _ => by rw [← pow_mul, pow_succ']

theorem trace_eq (w : GF2 m r) : trace w = 0 ∨ trace w = 1 := by
  have : trace w ^ 2 = trace w := by
    rw [trace, sum_pow_char]
    exact (sum_congr rfl fun i _ => pow_right_comm ..).trans (trace_sq w)
  grind

theorem trace_one (odd : m % 2 = 1) : trace (1 : GF2 m r) = 1 := by
  simp only [trace, one_pow, sum_const, card_range, nsmul_one]
  rw [CharP.cast_eq_mod _ 2, odd, Nat.cast_one]

theorem halfTrace_sq_add (odd : m % 2 = 1) (w : GF2 m r) : halfTrace w ^ 2 + halfTrace w = w + trace w := by
  have key (k : ℕ) : (∑ i ∈ range (2 * k + 1) with i % 2 = 0, w ^ 2 ^ i) ^ 2 + ∑ i ∈ range (2 * k + 1) with i % 2 = 0, w ^ 2 ^ i =
      w ^ 2 ^ (2 * k + 1) + ∑ i ∈ range (2 * k + 1), w ^ 2 ^ i := by
    simp only [sum_filter]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
      simp only [sum_range_succ _ (2 * k + 1 + 1), sum_range_succ _ (2 * k + 1), pow_succ 2 (2 * k + 1 + 1), pow_mul]
      rw [if_no (by omega), if_yes (by omega)]
      grind
  have := key (m / 2)
  rwa [show 2 * (m / 2) + 1 = m by omega, pow_card] at this

/-- `α² + α = w` has a solution exactly if the trace of `w` is 0. -/
theorem exists_sq_add_iff (odd : m % 2 = 1) (w : GF2 m r) : (∃ α, α ^ 2 + α = w) ↔ trace w = 0 :=
  ⟨by rintro ⟨α, rfl⟩; rw [trace_add, trace_sq, CharTwo.add_self_eq_zero],
   fun h => ⟨_, by rw [halfTrace_sq_add odd, h, add_zero]⟩⟩

theorem sq_pow (w : GF2 m r) : (w ^ 2 ^ (m - 1)) ^ 2 = w := by
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (pos r), pow_card]

/-- Adding 1 changes the constant term. -/
theorem val_add_one (a : GF2 m r) : (a + 1).val % 2 ≠ a.val % 2 := by
  have := pos r
  change (BitVec.toNat (a : BitVec m) ^^^ (1#m).toNat) % 2 ≠ BitVec.toNat (a : BitVec m) % 2
  rw [BitVec.toNat_one this, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod, Nat.and_xor_distrib_right, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (BitVec.toNat (a : BitVec m)) with h | h <;> rw [h] <;> decide

end Standards.GF2
