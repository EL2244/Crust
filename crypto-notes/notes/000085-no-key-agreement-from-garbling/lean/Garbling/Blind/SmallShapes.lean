import Garbling.Common.Guessing

/-!
# The threshold between small and large shapes

In the blind attack a shape is large if `2 ^ u > (n ^ 100) ^ 6`. For large `n`, the garblings of large shape hardly ever
collide, and those of small shape are few and short, so that Eve can ask them all at the start.
-/

namespace Garbling.Blind
open Classical Filter

theorem eventually_collisionFree :
    ∀ᶠ n : ℕ in atTop, ∀ s, (tableOn .blind s).pr (¬CollisionFree (n ^ 100) ·) ≤ 1 / (n : ℝ) ^ 900 := by
  obtain ⟨c, collision⟩ := pr_collision_le
  filter_upwards [eventually_gt_atTop c] with n large s
  have pos : 0 < n := by omega
  have : c * n ^ 900 ≤ 1 * (n ^ 100) ^ 10 :=
    calc _ ≤ n ^ 100 * n ^ 900 := Nat.mul_le_mul_right _ (large.le.trans (Nat.le_self_pow (by omega) n))
      _ = _ := by ring
  refine (collision _ s _ (Nat.pow_pos pos)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast this

theorem eventually_few : ∀ᶠ n : ℕ in atTop, (smallQueries (n ^ 100)).card ≤ n ^ 815 := by
  obtain ⟨c, small⟩ := cost_smallQueries
  filter_upwards [eventually_gt_atTop c] with n large
  calc _ ≤ ∑ q ∈ smallQueries (n ^ 100), q.length := by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun q _ => le_trans (by omega) q.four_le_length
    _ ≤ n * (n ^ 100) ^ 7 := (small _).trans (Nat.mul_le_mul_right _ large.le)
    _ = n ^ 701 := by ring
    _ ≤ _ := by gcongr <;> omega

theorem eventually_short : ∀ᶠ n : ℕ in atTop, ∀ q ∈ smallQueries (n ^ 100), q.length ≤ n := by
  have growth (k : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ k ≤ 2 ^ n :=
    ((tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).eventually (gt_mem_nhds one_pos)).mono fun n lt => by
      exact_mod_cast ((div_lt_one (by positivity)).1 lt).le
  filter_upwards [growth 2400] with n slow q mem
  obtain ⟨z, rfl, small⟩ := mem_smallQueries.1 mem
  refine (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (le_trans ?_ slow)
  calc 2 ^ (4 * z.shape.u) = (2 ^ z.shape.u) ^ 4 := by ring
    _ ≤ ((n ^ 100) ^ 6) ^ 4 := Nat.pow_le_pow_left (not_lt.1 small) 4
    _ = _ := by ring

end Garbling.Blind
