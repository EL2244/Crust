import AdviceCollisions.Mean.Keeping
import AdviceCollisions.Mean.Symbols

/-!
# A zero of high order (Lemma 6.15)

A value is written at `n` given positions with probability about `(1/ξ) (ξ/N) ^ n`. These positions raise the collision number by
`n - 1`, and bring in equally many factors `ξ`. It does not matter whether the collisions are disjoint.

We say that `F` has a zero of order at least `k` by writing `F =O[𝓝 0] (· ^ k)`.
-/

noncomputable section
namespace AdviceCollisions
open Finset Asymptotics Topology CollisionMemory
variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty V] {k l : ℕ}

theorem isBigO_pow_of_le (le : l ≤ k) : (fun z : ℂ => z ^ k) =O[𝓝 0] (· ^ l) :=
  le.eq_or_lt.elim (· ▸ isBigO_refl _ _) fun lt => (isLittleO_pow_pow lt).isBigO

/-- A position that ends with a symbol with which it cannot start has received it. That brings a factor `t`. -/
theorem isBigO_factor {Γ : Type} [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] (c : Clusters Γ) (y x : Γ) :
    (factor c y · x) =O[𝓝 0] (· ^ if c.base.mass y = 0 ∧ x = y then 1 else 0) := by
  split_ifs with h
  · have starts : c.base.pr (· ≤ y) = c.base.pr (· < y) + c.base.mass y := by
      simp only [le_iff_lt_or_eq]
      exact c.base.pr_or_of_disjoint fun _ lt => lt.ne
    have origin : factor c y 0 x = 0 := by simp [factor, starts, h]
    simpa [origin] using (differentiable_factor c y x 0).isBigO_sub
  · simpa only [pow_zero] using ((differentiable_factor c y x).continuous.tendsto 0).isBigO_one ℂ

/-- A symbol is kept with probability `1/ξ`. That takes one factor away. -/
theorem isBigO_keep {F : ℂ → ℂ} (entire : Differentiable ℂ F) (zero : F =O[𝓝 0] (· ^ k)) :
    (keep · F) =O[𝓝 0] (· ^ (k - 1)) := by
  have continuous := (differentiable_keep entire).continuous
  cases k with
  | zero => simpa only [Nat.zero_sub, pow_zero] using (continuous.tendsto 0).isBigO_one ℂ
  | succ k =>
    have origin : F 0 = 0 := zero.eq_zero_imp.self_of_nhds (by simp)
    obtain ⟨C, bound⟩ := zero.bound
    have nearby : ∀ᶠ ξ in 𝓝[≠] 0, ‖keep ξ F‖ ≤ C * ‖ξ ^ k‖ := eventually_nhdsWithin_iff.2 <| bound.mono fun ξ le ne => by
      rwa [keep_eq ne, origin, zero_add, sub_zero, norm_div, div_le_iff₀ (norm_pos_iff.2 ne), mul_assoc, ← norm_mul, ← pow_succ]
    -- By continuity, the bound holds at the origin too.
    rw [← nhdsNE_sup_pure]
    exact .of_bound C ⟨nearby, le_of_tendsto_of_tendsto continuous.norm.continuousWithinAt
      (by fun_prop : Continuous fun ξ : ℂ => C * ‖ξ ^ k‖).continuousWithinAt nearby⟩

/-- **The probability of an input is divisible by `ξ` to the power of its collision number.** -/
theorem isBigO_density (g : X → Symbol V) :
    (density (symbols V) · g) =O[𝓝 0] (· ^ collisionNumber fun j => shown (g j)) := by
  have written (y : Symbol V) := IsBigO.finsetProd (s := univ) fun j _ => isBigO_factor (symbols V) y (g j)
  simp only [prod_pow_eq_pow_sum] at written
  have kept := IsBigO.finsetProd (s := univ) fun y _ => isBigO_keep (by fun_prop) (written y)
  simp only [prod_pow_eq_pow_sum] at kept
  refine kept.trans (isBigO_pow_of_le ?_)
  rw [← symbol.sum_comp, Fintype.sum_sum_type]
  refine le_add_left (le_of_eq (sum_congr rfl fun v _ => ?_))
  simp only [mass_base_value, true_and, shown_eq_some, card_filter]

/-- **Lemma 6.15.** If `φ` needs `k` collisions, then its mean has a zero of order `k` at `ξ = 0`. -/
theorem isBigO_dialMean [DecidableEq X] {φ : (X → Option V) → ℂ} (needs : ∀ f, collisionNumber f < k → φ f = 0) :
    (dialMean (symbols V) · fun g => φ fun j => shown (g j)) =O[𝓝 0] (· ^ k) := by
  refine IsBigO.fun_sum fun g _ => ?_
  rcases Nat.lt_or_ge (collisionNumber fun j => shown (g j)) k with few | many
  · simpa only [needs _ few, zero_mul] using isBigO_zero _ _
  · exact ((isBigO_density g).trans (isBigO_pow_of_le many)).const_mul_left _

end AdviceCollisions
