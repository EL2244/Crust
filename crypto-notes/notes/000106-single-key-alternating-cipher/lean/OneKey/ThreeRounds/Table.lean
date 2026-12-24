import OneKey.ThreeRounds.ExplicitBound

/-!
# The explicit bound at real block sizes

More queries can only help, so each entry of the table follows from Theorem 1.2 at one convenient number of queries, a little
above the printed one.
-/

namespace OneKey
open Real

/-- The bound of Theorem 1.2 for three rounds and `Q` queries holds for fewer queries too. -/
theorem withstands_of_bound {n : ℕ} (Q : ℕ) {bits ε : ℝ} {γ : Fin (3 + 1) → Equiv.Perm (Block n)}
    (range : 64 ≤ n ∧ 1 ≤ Q ∧ Q ≤ 2 ^ n) (enough : (2 : ℝ) ^ bits ≤ Q)
    (small : (3 + 1) * log (6 * 2 ^ n / Q) * (5 * Q ^ 2 / (2 * (2 ^ n) ^ (3 / 2 : ℝ)) + 2 ^ 12 * n * Q / 2 ^ n) ≤ ε) :
    Withstands (bijectiveSchedule γ) bits ε := fun q hq =>
  have fewer : q ≤ Q := Nat.cast_le.1 (hq.trans enough)
  (Adv_mono fewer fewer).trans ((explicit_bound n 3 Q γ range.1 le_rfl range.2.1 range.2.2).trans small)

/-- **Table 1.** -/
theorem real_block_sizes : RealBlockSizes :=
  ⟨fun _ => ⟨withstands_of_bound (169 * 2 ^ 84) (by norm_num) (by numerical) (by numerical),
      withstands_of_bound (91 * 2 ^ 63) (by norm_num) (by numerical) (by numerical)⟩,
    fun _ => ⟨withstands_of_bound (129 * 2 ^ 180) (by norm_num) (by numerical) (by numerical),
      withstands_of_bound (5 * 2 ^ 169) (by norm_num) (by numerical) (by numerical)⟩⟩

end OneKey
