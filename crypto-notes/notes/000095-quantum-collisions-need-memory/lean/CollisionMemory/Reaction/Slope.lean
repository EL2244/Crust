import CollisionMemory.Reaction.Ranks
import CollisionMemory.Reaction.Finding
import CollisionMemory.Dial.Coefficients

/-!
# Finding a collision takes a slope of order √N (Lemmas 6.17(a) and 10.5)

We chain the three steps: an algorithm that finds collisions reacts to them, the dial sees a constant fraction of each
reaction, and what it sees of `k` collisions is a component of the coefficient `G_k`.
-/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum Reaction
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype E] {B : ℕ} [NeZero B]

/-- **The reaction to `k` collisions is at most `‖G_k‖²`,** up to a constant for each collision. -/
theorem reactsAtMost_of_coeffNorm (hB : 1000 ≤ B) {G : (X → Y) → Ket E} {k : ℕ} {A : ℝ}
    (coefficient : (collisionDial X Y B).coeffNorm G k ≤ A) : ReactsAtMost G k ((2.56 ^ k * A) ^ 2) := by
  refine ⟨fun e => (2.56 ^ k) ^ 2 * (collisionDial X Y B).coeffNorm (fun f (_ : Unit) => G f e) k ^ 2,
    fun _ => by positivity, ?_, ?_⟩
  · have amplitudes : ∑ e, (collisionDial X Y B).coeffNorm (fun f (_ : Unit) => G f e) k ^ 2 =
        (collisionDial X Y B).coeffNorm G k ^ 2 := by
      have entire (e : E) := (collisionDial X Y B).entire_pair (star fun f => G f e) fun f => G f e
      simp only [Dial.coeffNorm_sq, ← Complex.re_sum, taylorCoeff₂, Dial.overlap, Fintype.sum_unique]
      rw [← taylorCoeff_sum univ fun e => (entire e).coeff k]
      exact congrArg (fun F => (taylorCoeff k F).re) (funext fun α => (taylorCoeff_sum univ (fun e => (entire e).left α) k).symm)
    rw [← mul_sum, amplitudes, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) coefficient 2) (sq_nonneg _)
  · rintro e π matching rfl
    have entire : Entire₂ (component (tiers Y B) π fun r => G (values r) e) := entire_component _ _ _
    have part := (collisionDial X Y B).component_le (G := fun f (_ : Unit) => G f e)
      (K := fun β α => (β * α) ^ π.length * component (tiers Y B) π (fun r => G (values r) e) β α)
      (((contDiff_fst.mul contDiff_snd).pow _).mul entire)
      ((isGram_pair_sub_component (tiers Y B) matching fun r => G (values r) e).congr fun β α => by
        rw [Dial.overlap, Fintype.sum_unique]; rfl) π.length
    rw [taylorCoeff₂_pow_mul entire, component_zero, Complex.ofReal_re] at part
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((reaction_le_clusterReaction matching fun f => G f e).trans part) (sq_nonneg _))
    rw [← mul_assoc, ← pow_mul, pow_mul', ← mul_pow]
    exact le_mul_of_one_le_left (reaction_nonneg _ _) (one_le_pow₀ (by linarith [le_visible hB]))

/-- **Finding a collision takes a slope of order `√N`.** -/
theorem collision_le_slope (hB : 1000 ≤ B) {G : (X → Y) → Ket E} (unit : ∀ f, IsState (G f)) (out : E → X × X) {A : ℝ}
    (A_pos : 0 < A) (slope : (collisionDial X Y B).coeffNorm G 1 ≤ A) :
    (unif (X → Y)).ex (fun f => outcomeProb (G f) fun e => IsCollision f (out e)) ≤
      (3 + 2.56 * A) ^ 2 / Fintype.card Y :=
  collision_le (by positivity) unit (by simpa only [pow_one] using reactsAtMost_of_coeffNorm hB slope) out

end CollisionMemory
