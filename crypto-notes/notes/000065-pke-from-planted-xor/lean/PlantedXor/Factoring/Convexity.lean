import Mathlib

/-!
# Straight lines in a grid

Blocks of a matrix are indexed by pairs of integer points. As in Behrend's construction, the Euclidean norm is strictly
convex, (12.1). We use it in this form: among all steps that are no longer than `d`, only `d` itself makes full progress
in the direction of `d`.
-/

namespace PlantedXor
open Finset

/-- The points of `ℤ ^ b` with coordinates from `0` to `n - 1`. -/
abbrev Grid (b n : ℕ) : Type := Fin b → Fin n

variable {b n : ℕ}

/-- **Strict convexity.** A vector that is no longer than `d`, and goes at least as far in the direction of `d`, is `d`. -/
theorem eq_of_full_progress {d v : Fin b → ℤ} (short : v ⬝ᵥ v ≤ d ⬝ᵥ d) (far : d ⬝ᵥ d ≤ d ⬝ᵥ v) : v = d := by
  refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 (le_antisymm ?_ (dotProduct_self_star_nonneg _)))
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v d]
  linarith

/-- The vector from the first point of a pair to the second. -/
def direction (z : Grid b n × Grid b n) (j : Fin b) : ℤ := (z.2 j : ℤ) - z.1 j

/-- The squared distance between the two points of a pair. -/
def sqDist (z : Grid b n × Grid b n) : Fin (b * n ^ 2 + 1) :=
  ⟨∑ j, Nat.dist (z.1 j) (z.2 j) ^ 2, Nat.lt_succ_of_le <|
    (sum_le_card_nsmul _ _ (n ^ 2) fun j _ => Nat.pow_le_pow_left (by grind [Nat.dist]) 2).trans_eq (by simp)⟩

theorem sqDist_cast (z : Grid b n × Grid b n) : (sqDist z : ℤ) = direction z ⬝ᵥ direction z := by
  have side (j : Fin b) : (Nat.dist (z.1 j) (z.2 j) : ℤ) = |direction z j| := by grind [Nat.dist, direction]
  simp [sqDist, side, dotProduct, sq]

/-- The place after `i` of `k` equal steps from the first point to the second, scaled by `k`. -/
def waypoint (k i : ℕ) (z : Grid b n × Grid b n) : Grid b (k * n + 1) := fun j =>
  ⟨(k - i) * (z.1 j).val + min i k * (z.2 j).val, Nat.lt_succ_of_le <|
    (Nat.add_le_add (Nat.mul_le_mul_left _ (z.1 j).2.le) (Nat.mul_le_mul_left _ (z.2 j).2.le)).trans_eq <| by
      rw [← Nat.add_mul, show k - i + min i k = k by omega]⟩

/-- The same place, as a vector of integers. -/
def place (k i : ℕ) (z : Grid b n × Grid b n) : Fin b → ℤ := k • (fun j => (z.1 j : ℤ)) + i • direction z

theorem waypoint_cast {k i : ℕ} (le : i ≤ k) (z : Grid b n × Grid b n) (j : Fin b) :
    (waypoint k i z j : ℤ) = place k i z j := by
  simp only [waypoint, place, direction, min_eq_left le, Pi.add_apply, Pi.smul_apply]
  push_cast [le]
  ring

theorem place_congr {k i : ℕ} (le : i ≤ k) {z z' : Grid b n × Grid b n} (h : waypoint k i z = waypoint k i z') :
    place k i z = place k i z' := funext fun j => by rw [← waypoint_cast le, h, waypoint_cast le]

/-- Two lines that meet and have the same direction are equal. -/
theorem eq_of_place_eq {k i : ℕ} (pos : 0 < k) {z z' : Grid b n × Grid b n} (met : place k i z = place k i z')
    (same : direction z = direction z') : z = z' := by
  have start : z.1 = z'.1 := funext fun j => by simpa [place, same, pos.ne', Fin.val_inj] using congrFun met j
  exact Prod.ext start (funext fun j => by simpa [direction, start, Fin.val_inj] using congrFun same j)

/-! ## Keeping up with one line

Fix the pair `β`. A line that is no longer than `β` can never catch up with it, and it falls behind as soon as it leaves
the path of `β`. -/

/-- How far the line `z` has come after `i` of its `k` steps, measured in the direction of `β`. -/
def progress (β : Grid b n × Grid b n) (k i : ℕ) (z : Grid b n × Grid b n) : ℤ := direction β ⬝ᵥ place k i z

variable {β z z' : Grid b n × Grid b n} {k i : ℕ}

theorem progress_succ : progress β k (i + 1) z = progress β k i z + direction β ⬝ᵥ direction z := by
  simp only [progress, place, succ_nsmul, dotProduct_add, add_assoc]

theorem progress_congr (le : i ≤ k) (h : waypoint k i z = waypoint k i z') : progress β k i z = progress β k i z' :=
  congrArg (direction β ⬝ᵥ ·) (place_congr le h)

/-- A short line that has kept up with `β` after a step had kept up before it, and if it met `β` there then it is `β`. -/
theorem keeps_up (lt : i < k) (short : sqDist z ≤ sqDist β) (h : progress β k (i + 1) β ≤ progress β k (i + 1) z) :
    progress β k i β ≤ progress β k i z ∧ (waypoint k i z = waypoint k i β → z = β) := by
  rw [progress_succ, progress_succ] at h
  have parallel (behind : progress β k i z ≤ progress β k i β) : direction z = direction β :=
    eq_of_full_progress (by rw [← sqDist_cast, ← sqDist_cast]; exact Int.ofNat_le.2 short) (by linarith)
  refine ⟨not_lt.1 fun behind => ?_, fun met => ?_⟩
  · rw [parallel behind.le] at h
    linarith
  · exact eq_of_place_eq (by omega) (place_congr lt.le met) (parallel (progress_congr lt.le met).le)

theorem waypoint_zero (h : z.1 = z'.1) : waypoint k 0 z = waypoint k 0 z' := by
  funext j
  simp [waypoint, h]

theorem waypoint_last (h : z.2 = z'.2) : waypoint k k z = waypoint k k z' := by
  funext j
  simp [waypoint, h]

/-- The case of two steps, for Lemma 14.3. If a path changes from `z` to `z'` at their common midpoint and still covers the
same distance as both, then it has not changed at all. -/
theorem eq_of_midpoint_eq (mid : waypoint 2 1 z = waypoint 2 1 z') (h : sqDist z = sqDist (z.1, z'.2))
    (h' : sqDist z' = sqDist (z.1, z'.2)) : z = z' := by
  have second := keeps_up (β := (z.1, z'.2)) (z := z') (k := 2) (i := 1) one_lt_two h'.le
    (progress_congr le_rfl (waypoint_last (k := 2) (z := (z.1, z'.2)) (z' := z') rfl)).le
  have first : z = (z.1, z'.2) := (keeps_up (k := 2) (i := 0) two_pos h.le
    (second.1.trans (progress_congr one_le_two mid).ge)).2 (waypoint_zero rfl)
  exact first.trans (second.2 (mid.symm.trans (congrArg _ first))).symm

end PlantedXor
