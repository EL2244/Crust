import CollisionMemory.Surroundings.Shifts
import CollisionMemory.Clusters.Tiers

/-!
# The surroundings of a segment (equations 2.2 and 2.3)

The matrix element of a segment is an average of three factors: the past, the segment, and the state against which it is
tested. The Cauchy–Schwarz inequality separates the segment from the product of the other two, its surroundings
(`Product`). Each of those two states has read about `Δ` positions, and the dial puts about `Δ²|θ|²` pairs of them in a
common cluster, at a constant cost for each pair (`AtZero`). This remains true when the two states are taken at tiny
settings of their own (`TinySettings`, `Shifts`), which is what Cauchy's estimate needs.
-/

noncomputable section
namespace CollisionMemory
open Finset Shared.Quantum
variable {X Y L O E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype O] [Fintype E]

/-- **The matrix element of a segment is at most its size times that of its surroundings.** -/
theorem surroundings {B : ℕ} [NeZero B] {G' : (X → Y) → Ket (O × E)} (U : (X → Y) → Matrix O L ℂ)
    {G : (X → Y) → Ket (L × E)} {Δ C ε : ℝ} {β θ α : ℂ} (C_pos : 0 < C)
    (moments' : (tiers Y B).HasMoments Δ C fun g => G' (values g))
    (moments : (tiers Y B).HasMoments Δ C fun g => G (values g))
    (ε_pos : 0 < ε) (hβ : ‖β‖ = ε) (hα : ‖α‖ = ε) (ε_le : ε ≤ ‖θ‖) (θ_le : ‖θ‖ ≤ 1)
    (tiny : ε * (10 ^ 7 * Fintype.card X ^ 2 * (6 * B * Fintype.card Y) ^ 2) ≤ 1) :
    ‖(collisionDial X Y B).matrixElement G' U G β θ α‖ ≤
      √(∑ a, (collisionDial X Y B).size (fun f o => U f o a) θ ^ 2) *
        (C ^ 2 * Real.exp (1 / 2 + 3 / 2 * Δ ^ 2 * ‖θ‖ ^ 2)) := by
  have ne {x : ℂ} (hx : ε ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 (ε_pos.trans_le hx)
  have separate := Surroundings.norm_matrixElement_le (tiers Y B) (ne hβ.ge) (ne ε_le) (ne hα.ge)
    (fun g => G' (values g)) (fun g => U (values g)) fun g => G (values g)
  have product := Surroundings.norm_product_le sum_rate_le_one C_pos moments' moments ε_pos hβ hα ε_le θ_le
    (by simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using tiny)
  refine separate.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, product.trans_eq ?_⟩)
    (Real.sqrt_nonneg _))
  rw [mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add]
  exact congrArg (_ * Real.exp ·) (by ring)

end CollisionMemory
