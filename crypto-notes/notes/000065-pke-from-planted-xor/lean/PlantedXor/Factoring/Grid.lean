import PlantedXor.Factoring.Convexity
import PlantedXor.Hybrids.Setting

/-!
# The grid with one coordinate for each digit

Its dimension `b` is a constant. So the places between its points need one more digit, and the squared distances three.
-/

noncomputable section
namespace PlantedXor
open Complexity Filter

section
universe v
variable {α : Type v} {e : α → Tree} {b : ℕ} {n k i : α → ℕ} {z : ∀ a, Grid b (n a) × Grid b (n a)}

theorem listed_grid (hn : PTime e n) : Listed e fun a => Grid b (n a) := .piConst (Fin b) (.fin hn)

@[ptime] theorem ptime_sqDist (hz : PTime e z) : PTime e fun a => sqDist (z a) := by
  unfold sqDist Nat.dist
  polytime

@[ptime] theorem ptime_waypoint (hk : PTime e k) (hi : PTime e i) (hz : PTime e z) :
    PTime e fun a => waypoint (k a) (i a) (z a) := by
  unfold waypoint
  polytime

end

theorem card_grid (b n : ℕ) : Nat.card (Grid b n) = n ^ b := by simp

variable {D : ℕ} {α : Type} [Setting D α]

theorem Sized.grid (b : ℕ) : Sized (fun a : α => Grid b (q a)) b :=
  ⟨listed_grid ptime_q, .of_forall fun _ => (card_grid _ _).le⟩

theorem Sized.waypoints (b k : ℕ) : Sized (fun a : α => Grid b (k * q a + 1)) (b + 1) := by
  refine ⟨listed_grid (by ptime), (eventually_le_q ((k + 1) ^ b)).mono fun a le => ?_⟩
  calc Nat.card (Grid b (k * q a + 1)) = (k * q a + 1) ^ b := card_grid _ _
    _ ≤ (q a * (k + 1)) ^ b := by gcongr; linarith [q_pos a]
    _ ≤ q a ^ (b + 1) := by grw [mul_pow, le, pow_succ]

theorem Sized.sqDists (b : ℕ) : Sized (fun a : α => Fin (b * q a ^ 2 + 1)) 3 := by
  refine .fin (by polytime) ((eventually_le_q (b + 1)).mono fun a le => ?_)
  rw [pow_succ' (q a) 2]
  exact Nat.mul_lt_mul_of_pos_right le (Nat.pow_pos (q_pos a))

end PlantedXor
