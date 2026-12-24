import CollisionMemory.Iteration
import CollisionMemory.Loss
import CollisionMemory.Reaction.Slope
import CollisionMemory.Reaction.SecondOrder
import Shared.LinearAlgebra.Binomial

/-!
# An algorithm with little memory reacts little to collisions (Section 6.7)

We restate the bound `‖G_k‖ ≤ Υ^k / k!` as two bounds on the effect of planting collisions in a uniform function. The first
concerns the state, and bounds the probability of finding collisions. The second concerns the probability of accepting.
The rest of the proof builds on these two, and does not mention the dial.
-/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum Reaction
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype E] {M N T S h ℓ k : ℕ}

theorem Parameters.ten_mul_le_Υ (p : Parameters M N T S h ℓ) : 10 * S ≤ Υ T S h ℓ := by
  have le : (S : ℝ) ≤ T := by exact_mod_cast p.S_le_T
  have root : 1000 * T ≤ √(W T S h ℓ) := Real.le_sqrt_of_sq_le (by linarith [p.million_le_W])
  rw [Υ]
  linarith

/-- With `1000 M²` tiers of clusters, ties between tiers do not matter. -/
theorem Parameters.exists_tiers (p : Parameters M N T S h ℓ) : ∃ (B : ℕ) (_ : NeZero B), 1000 ≤ B ∧ B = 1000 * M ^ 2 := by
  have := Nat.one_le_pow 2 M (by linarith [p.two_le_M])
  exact ⟨1000 * M ^ 2, ⟨by omega⟩, by omega, rfl⟩

/-- **Lemma 6.17(a).** The reaction to `k ≤ 2S` collisions is at most `(Υ^k / k!)²`, up to a constant for each collision. -/
theorem FinalState.reactsAtMost {G : (X → Y) → Ket E} (final : FinalState T S G) (p : Parameters M N T S h ℓ)
    (hX : Fintype.card X ≤ M) (hY : Fintype.card Y ≤ N) (le : k ≤ 2 * S) :
    ReactsAtMost G k ((2.56 ^ k * (Υ T S h ℓ ^ k / k.factorial)) ^ 2) := by
  rcases lt_or_ge (Υ T S h ℓ) (8 * M * S) with nontrivial | trivial
  · obtain ⟨B, _, large, eq⟩ := p.exists_tiers
    exact reactsAtMost_of_coeffNorm large (final.coeffNorm_le p hX hY large eq.le nontrivial le)
  · obtain ⟨D, -, state⟩ := final
    refine (reactsAtMost_trivial (fun f => le_of_eq (state.isState f)) k).mono ?_
    have base : 4 * Fintype.card X * k ≤ 2.56 * Υ T S h ℓ := by
      have : (Fintype.card X * k : ℝ) ≤ M * (2 * S) := by exact_mod_cast Nat.mul_le_mul hX le
      linarith [Υ_nonneg T S h ℓ]
    rw [mul_one, show (16 * Fintype.card X ^ 2 : ℝ) = (4 * Fintype.card X) ^ 2 by ring, ← pow_mul, pow_mul']
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← mul_div_assoc, ← mul_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) base k)
    rw [mul_pow _ (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow k) (by positivity)

/-- A collision is found with probability at most `W / N`. -/
theorem FinalState.collision_le {G : (X → Y) → Ket E} (final : FinalState T S G) (p : Parameters M N T S h ℓ)
    (hX : Fintype.card X ≤ M) (hY : Fintype.card Y ≤ N) (out : E → X × X) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => IsCollision f (out e)) ≤ W T S h ℓ / Fintype.card Y := by
  have one_le : 1 ≤ Υ T S h ℓ := by linarith [p.ten_mul_le_Υ, show (1 : ℝ) ≤ S by exact_mod_cast p.one_le_S]
  have reacts := final.reactsAtMost (k := 1) p hX hY (by linarith [p.one_le_S])
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at reacts
  obtain ⟨D, -, state⟩ := final
  refine (Reaction.collision_le (by linarith) state.isState reacts out).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  calc _ ≤ (100 * Υ T S h ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := by rw [mul_pow, Υ_sq]; ring

/-- For `k ≤ 2S`, the probability of finding `k` disjoint collisions is at most `(W / (k² N)) ^ k`. -/
theorem FinalState.collisions_le {G : (X → Y) → Ket E} (final : FinalState T S G) (p : Parameters M N T S h ℓ)
    (hX : Fintype.card X ≤ M) (hY : Fintype.card Y ≤ N) (pos : 1 ≤ k) (le : k ≤ 2 * S) (out : E → Finset (X × X)) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => AreCollisions k f (out e)) ≤
      (W T S h ℓ / (k ^ 2 * Fintype.card Y)) ^ k := by
  have reacts (b : ℕ) (hb : b ≤ k) := final.reactsAtMost p hX hY (hb.trans le)
  have k_pos : (0 : ℝ) < k := by exact_mod_cast pos
  have N_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have large : k ≤ 2.56 * Υ T S h ℓ := by linarith [p.ten_mul_le_Υ, show (k : ℝ) ≤ 2 * S by exact_mod_cast le]
  have square : 256 * (2.56 * Υ T S h ℓ) ^ 2 ≤ W T S h ℓ := by rw [mul_pow, Υ_sq]; linarith [W_nonneg T S h ℓ]
  simp only [← mul_div_assoc, ← mul_pow] at reacts
  generalize 2.56 * Υ T S h ℓ = x at reacts large square
  have x_pos : 0 < x := by linarith
  -- The order `k` dominates.
  have increasing (b : ℕ) (hb : b ≤ k) : x ^ b / b.factorial ≤ x ^ k / k.factorial := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    have rest : ((b + d).descFactorial d : ℝ) ≤ x ^ d :=
      le_trans (by exact_mod_cast Nat.descFactorial_le_pow _ _) (pow_le_pow_left₀ k_pos.le large d)
    rw [le_div_iff₀ (by positivity), ← Nat.factorial_mul_descFactorial (Nat.le_add_left d b), Nat.add_sub_cancel, Nat.cast_mul,
      ← mul_assoc, div_mul_cancel₀ _ (by positivity), pow_add]
    exact mul_le_mul_of_nonneg_left rest (by positivity)
  have stirling : x ^ k / k.factorial ≤ (x / (k / 4)) ^ k := by
    rw [div_pow x]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans ?_ (Nat.div_exp_one_pow_le_factorial k))
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left k_pos.le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])) k
  refine (success_le_of_forall (fun b hb => (reacts b hb).mono
    (pow_le_pow_left₀ (by positivity) ((increasing b hb).trans stirling) 2)) out).trans ?_
  rw [← pow_mul, pow_mul', ← mul_pow, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right square (by positivity))) k
  field_simp
  norm_num

/-- **Lemma 6.17(b).** The effects of planting a collision, at all the pairs of positions, add up to at most `45 Υ²`. -/
theorem Accepts.abs_plantedEffect_le {a : (X → Y) → ℝ} (accepts : Accepts T S a) (p : Parameters M N T S h ℓ)
    (hX : Fintype.card X ≤ M) (hY : Fintype.card Y ≤ N) : |plantedEffect a| ≤ 45 * Υ T S h ℓ ^ 2 := by
  have S_ge : (1 : ℝ) ≤ S := by exact_mod_cast p.one_le_S
  have positions : (Fintype.card X : ℝ) ^ 2 ≤ M ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hX 2
  induction accepts with
  | mix μ _ ih =>
    refine le_trans (le_of_eq (congrArg _ ?_)) (μ.abs_ex_le_const ih)
    simp only [plantedEffect, Law.ex_sum, ← Law.ex_sub, Law.ex_comm _ μ]
  | @measure E _ G final event =>
    have accepts := Accepts.measure final event
    rcases lt_or_ge (Υ T S h ℓ) (8 * M * S) with nontrivial | trivial
    · obtain ⟨B, _, large, eq⟩ := p.exists_tiers
      have first := final.coeffNorm_le (k := 1) p hX hY large eq.le nontrivial (by linarith [p.one_le_S])
      have second := final.coeffNorm_le (k := 2) p hX hY large eq.le nontrivial (by linarith [p.one_le_S])
      simp only [pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at first second
      obtain ⟨D, -, state⟩ := final
      have dial : |clusterEffect (tiers Y B) fun r => outcomeProb (G (values r)) event| ≤
          2 * (2 * (collisionDial X Y B).coeffNorm G 2 + (collisionDial X Y B).coeffNorm G 1 ^ 2) :=
        abs_clusterEffect_le (tiers Y B) (G := fun r => G (values r)) (fun _ => state.isState _) event
      have ties := (abs_clusterEffect_sub_le (B := B) accepts.nonneg accepts.le_one).trans
        (div_le_one_of_le₀ (by rw [eq]; push_cast; linarith [sq_nonneg (M : ℝ)]) (Nat.cast_nonneg B))
      rw [abs_sub_comm] at ties
      replace ties := (abs_sub_abs_le_abs_sub _ _).trans ties
      rw [abs_mul, abs_of_nonneg visible_nonneg] at ties
      linarith [mul_le_mul_of_nonneg_right (le_visible large) (abs_nonneg (plantedEffect fun f => outcomeProb (G f) event)),
        pow_le_pow_left₀ (Dial.coeffNorm_nonneg _ _ _) first 2,
        one_le_pow₀ (n := 2) (show 1 ≤ Υ T S h ℓ by linarith [p.ten_mul_le_Υ])]
    · have each (f f' : X → Y) : |outcomeProb (G f') event - outcomeProb (G f) event| ≤ 1 :=
        abs_sub_le_of_nonneg_of_le (accepts.nonneg f') (accepts.le_one f') (accepts.nonneg f) (accepts.le_one f)
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => Law.abs_ex_le_const _ fun f => each _ _))).trans ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have M_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have M_le : M ≤ Υ T S h ℓ := by linarith [mul_le_mul_of_nonneg_left S_ge M_nonneg]
      linarith [pow_le_pow_left₀ M_nonneg M_le 2, sq_nonneg (Υ T S h ℓ)]

end CollisionMemory
