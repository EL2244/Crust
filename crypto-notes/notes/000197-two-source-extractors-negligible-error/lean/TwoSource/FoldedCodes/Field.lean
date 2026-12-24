import Mathlib

/-!
# A prime field and a generator, by exhaustive search (Section 11.1)
-/

noncomputable section

namespace TwoSource

theorem exists_prime_above (n : ℕ) : ∃ q, q.Prime ∧ n < q ∧ q ≤ 2 * n + 2 :=
  let ⟨q, prime, gt, le⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) n.succ_ne_zero
  ⟨q, prime, by omega, by omega⟩

open Classical in
/-- The least prime above `n`. -/
@[irreducible] def fieldSize (n : ℕ) : ℕ := Nat.find (exists_prime_above n)

theorem fieldSize_spec (n : ℕ) : (fieldSize n).Prime ∧ n < fieldSize n ∧ fieldSize n ≤ 2 * n + 2 := by
  classical
  unfold fieldSize
  exact Nat.find_spec (exists_prime_above n)

theorem lt_fieldSize (n : ℕ) : n < fieldSize n := (fieldSize_spec n).2.1

theorem fieldSize_le (n : ℕ) : fieldSize n ≤ 2 * n + 2 := (fieldSize_spec n).2.2

instance (n : ℕ) : Fact (fieldSize n).Prime := ⟨(fieldSize_spec n).1⟩

theorem exists_primitiveRoot (n : ℕ) : ∃ a : ℕ, IsPrimitiveRoot (a : ZMod (fieldSize n)) (fieldSize n - 1) :=
  let ⟨γ, primitive⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod (fieldSize n)) (fieldSize n - 1)
  ⟨γ.val, by rwa [ZMod.natCast_zmod_val]⟩

open Classical in
/-- The least primitive root modulo that prime. -/
@[irreducible] def generator (n : ℕ) : ZMod (fieldSize n) := (Nat.find (exists_primitiveRoot n) : ℕ)

theorem isPrimitiveRoot_generator (n : ℕ) : IsPrimitiveRoot (generator n) (Fintype.card (ZMod (fieldSize n)) - 1) := by
  classical
  rw [ZMod.card, generator]
  exact Nat.find_spec (exists_primitiveRoot n)

end TwoSource
