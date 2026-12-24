import CollisionMemory.Permutations.HybridStep

/-!
# Step 1: taking pairs out of a random function

Start from `n` pairs of positions, each with one random value, and free the first position of one pair after another. If two
of the free positions are then made to collide, the number of pairs goes back up by one. So each step is a hybrid step.
-/

noncomputable section
namespace CollisionMemory
open Finset
variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] {M T S : ℕ} {ζ : ℝ} {a : Multiset Y → ℝ}

theorem pairEffect_withPairs {Y : Type} (μ : Law Y) (a : Multiset Y → ℝ) (p r : ℕ) :
    pairEffect μ (withPairs μ a p r) 0 = withPairs μ a (p + 1) r 0 - withPairs μ a p (r + 2) 0 := by
  have free (r : ℕ) (m : Multiset Y) : withPairs μ a p (r + 1) m = μ.ex fun y => withPairs μ a p r (y ::ₘ m) := by
    simp only [withPairs, withFree_succ, Multiset.cons_add]
    exact Law.ex_comm _ _ _
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [withPairs, sample, Law.ex_bind, Law.ex_map, Multiset.cons_add, Multiset.add_cons]
  · rw [free, Law.ex_comm]
    simp only [free]

/-- A random function with `p` free pairs is like one with none. -/
theorem remove_pairs (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a) {p : ℕ}
    (hp : p < M / 2) : |withPairs (unif Y) a p (M - 2 * p) 0 - withFree (unif Y) M a 0| ≤ ζ / 25 * Real.logb 2 M := by
  have large := u.large.1
  let b (p : ℕ) : ℝ := withPairs (unif Y) a p (M - 2 * p) 0
  -- The coins hold the values at the second positions. If `M` is odd, one position is left over, and stays free.
  have same : IsEffectWithFree ((unif Y).iid (Fin (M / 2))) (fun second m => withFree (unif Y) (M % 2) a (m + bag second))
      (fun second => second) id ((unifOn (univ : Finset Y) univ_nonempty).map id)
      fun r => b (M / 2 - 1 - r) - b (M / 2 - 1 - (r + 1)) := by
    intro Q r total
    have rest := card_add_card_compl Q
    rw [Fintype.card_fin] at total rest
    have mean (m : Multiset Y) : ((unif Y).iid (Fin (M / 2))).ex (fun second => withFree (unif Y) r
        (fun m => withFree (unif Y) (M % 2) a (m + bag second)) (m + Q.val.map second)) =
          withPairs (unif Y) a #Q (M % 2 + r + #Qᶜ) m := by
      rw [← ex_repeat_on, ← withFree_withFree]
      exact Law.ex_congr _ fun second => Law.ex_congr _ fun v => congrArg _ (by abel)
    rw [Law.map_id', Law.map_id', ← unif_eq_unifOn, ex_pairEffect, funext mean, pairEffect_withPairs]
    refine congrArg₂ (· - ·) ?_ ?_ <;> exact congrArg₂ (withPairs (unif Y) a · · 0) (by omega) (by omega)
  have near {k : ℕ} (hk : k < M / 2) : |b (M / 2 - 1 - k) - b (M / 2 - 1 - 0)| ≤ ζ / 50 * Real.logb 2 M := by
    refine abs_sub_le_logb (x := fun r => b (M / 2 - 1 - r)) (by linarith [u.nonneg]) (by omega) (by omega) fun r hr => ?_
    have := same.le u (Fintype.card_fin _) (by omega) (by omega) card.le (r := r) (fun second =>
      (AcceptsBag.withFree (n := 2 * (M / 2)) (r := M % 2) (a := a) (by rwa [Nat.div_add_mod]) (by omega) (unif Y)).fix
        (by omega) (bag second) (by rw [bag, Multiset.card_map, card_val, card_univ, Fintype.card_fin]; omega)) (by omega)
    rwa [card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul, abs_sub_comm] at this
  have first := near (k := M / 2 - 1 - p) (by omega)
  have second := near (k := M / 2 - 1) (by omega)
  rw [show M / 2 - 1 - (M / 2 - 1 - p) = p by omega] at first
  rw [Nat.sub_self, abs_sub_comm] at second
  change |b p - b 0| ≤ _
  linarith [abs_sub_le (b p) (b (M / 2 - 1 - 0)) (b 0)]

end CollisionMemory
