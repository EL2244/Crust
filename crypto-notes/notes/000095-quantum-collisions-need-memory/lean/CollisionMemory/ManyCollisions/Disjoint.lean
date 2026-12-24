import CollisionMemory.Tests.Probabilities
import Shared.LinearAlgebra.Logb
import Shared.Probability.Concentration.CountingEvents

/-!
# From distinct collisions to disjoint ones

A random function `[M] → [N]` with `M ≤ N` almost never takes a value `lg N` times. Then at most `lg² N` collisions share a
value, and collisions with different values are disjoint.
-/

noncomputable section
namespace CollisionMemory
open Finset
variable {X Y : Type} [Fintype X] {M N k K L : ℕ}

/-- The probability of outputting `k` distinct collisions of a uniformly random function. -/
def distinctCollisionsProb [Fintype Y] [Nonempty Y] (k : ℕ) (A : Algorithm X Y (Finset (X × X))) : ℝ :=
  (unif (X → Y)).ex fun f => A.prob f fun pairs => (∀ p ∈ pairs, IsCollision f p) ∧ k ≤ pairs.card

theorem areCollisions_of_card [DecidableEq Y] {f : X → Y} {pairs : Finset (X × X)} (few : ∀ y, #{x | f x = y} ≤ L)
    (collide : ∀ p ∈ pairs, IsCollision f p) (many : L ^ 2 * (k - 1) < pairs.card) : AreCollisions k f pairs := by
  have each (y : Y) : #{p ∈ pairs | f p.1 = y} ≤ L ^ 2 := by
    refine (card_le_card (t := univ.filter (f · = y) ×ˢ univ.filter (f · = y)) fun p hp => ?_).trans ?_
    · obtain ⟨mem, rfl⟩ := mem_filter.1 hp
      simp [(collide p mem).2]
    · rw [card_product, sq]
      exact Nat.mul_le_mul (few y) (few y)
  have values := Nat.lt_of_mul_lt_mul_left (many.trans_le (card_le_mul_card_image pairs _ fun y _ => each y))
  obtain ⟨value⟩ : Nonempty (Fin k ↪ pairs.image fun p => f p.1) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  choose pair mem eq using fun a => mem_image.1 (value a).2
  let position (z : Fin k × Bool) : X := if z.2 then (pair z.1).2 else (pair z.1).1
  have has_value (a : Fin k) (b : Bool) : f (position (a, b)) = value a := by
    cases b
    exacts [eq a, (collide _ (mem a)).2.symm.trans (eq a)]
  refine ⟨collide, position, ?_, mem⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩ same
  obtain rfl : a = a' := value.injective (Subtype.ext (by rw [← has_value a b, same, has_value]))
  cases b <;> cases b'
  exacts [rfl, absurd same (collide _ (mem a)).1, absurd same.symm (collide _ (mem a)).1, rfl]

/-- Some value is taken `lg N` times with probability at most `N / (lg N)! ≤ e⁴ / N`. -/
theorem pr_crowded_le [NeZero N] (le : M ≤ N) (log : N ≤ 2 ^ L) :
    (unif (Fin M → Fin N)).pr (fun f => ∃ y, L ≤ #{x | f x = y}) ≤ Real.exp 4 / N := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have each (y : Fin N) : (unif (Fin M → Fin N)).pr (fun f => L ≤ #{x | f x = y}) ≤ 1 / L.factorial := by
    rw [unif_fun]
    refine (Law.pr_le_card_le_pow_div_factorial (fun _ : Fin M => unif (Fin N)) univ (fun _ v => v = y) L).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ (sum_nonneg fun _ _ => Law.pr_nonneg _ _) ?_) (Nat.cast_nonneg _))
    rw [← Law.mass, mass_unif, sum_const, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact (div_le_one N_pos).2 (Nat.cast_le.2 le)
  refine ((Law.pr_exists_le _ _).trans (sum_le_sum fun y _ => each y)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_div_iff₀ N_pos, mul_one_div, div_mul_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Real.pow_div_factorial_le_exp 4 (by norm_num) L)
  exact_mod_cast (Nat.mul_le_mul log log).trans_eq (Nat.mul_pow 2 2 L).symm

/-- `k lg² N` distinct collisions almost always contain `k` disjoint ones. -/
theorem distinctCollisionsProb_le [NeZero N] (A : Algorithm (Fin M) (Fin N) (Finset (Fin M × Fin M))) (le : M ≤ N)
    (log : N ≤ 2 ^ L) (many : L ^ 2 * (k - 1) < K) :
    distinctCollisionsProb K A ≤ manyCollisionsProb k A + Real.exp 4 / N := by
  refine le_trans ?_ (add_le_add le_rfl (pr_crowded_le le log))
  rw [Law.pr_eq, manyCollisionsProb, ← Law.ex_add]
  refine Law.ex_mono _ fun f => ?_
  obtain ⟨μ, output⟩ := A.exists_law f
  rw [output, output]
  split_ifs with crowded
  · exact le_add_of_nonneg_of_le (μ.pr_nonneg _) (μ.pr_le_one _)
  · rw [add_zero]
    exact μ.pr_mono fun _ h => areCollisions_of_card (fun y => (not_le.1 (not_exists.1 crowded y)).le) h.1 (many.trans_le h.2)

theorem exists_bits (two_le : 2 ≤ N) : ∃ L : ℕ, N ≤ 2 ^ L ∧ 1 ≤ L ∧ L ≤ 2 * Real.logb 2 N := by
  have one_bit : 1 ≤ Real.logb 2 N := (one_le_div Real.log_two_pos).2 (Real.log_le_log two_pos (by exact_mod_cast two_le))
  exact ⟨_, Nat.le_pow_clog one_lt_two N, Nat.clog_pos one_lt_two two_le, by linarith [Real.clog_two_lt_logb_add_one N]⟩

end CollisionMemory
