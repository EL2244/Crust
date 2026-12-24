import Plants.CipherCounting
import Proof.DistinctDigests
/-! Digests of logged calls rarely collide over an ideal cipher. -/
namespace ReadStatement.Planted
theorem inj {n} (l : n ≤ 126) : Inj n := fun P Q => by
  by_cases q : Q ≤ 2 ^ 120
  · exact (world.2.1 P Q q).trans (by rw [mul_one_div, mul_one_div]; gcongr <;> norm_num)
  · have : (2 : ℝ) ^ 120 ≤ Q := by exact_mod_cast (not_le.1 q).le
    exact (Nat.cast_le.2 (Finite.card_subtype_le _)).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).2 (by rw [show 240 = 120 * 2 from rfl, pow_mul]; gcongr))))
theorem inj121 : Inj 121 := inj (by omega)
theorem inj120 : Inj 120 := inj (by omega)
#print axioms inj121
#print axioms inj120
end ReadStatement.Planted
