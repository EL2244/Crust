import CellSpec.KeyedHashChunks
import Recursion.Verifier
/-! The counts on which the BLAKE3 trees of the cell design recurse do not run out. -/
namespace ClearedLeafRows.StepBounds
open TowerField RowChecker Leaf Cell
theorem parts {n} (h : ¬ n ≤ 1) : 0 < 2 ^ (n - 1).log2 ∧ 2 ^ (n - 1).log2 < n :=
  ⟨Nat.two_pow_pos _, by have := @Nat.log2_self_le (n - 1) (by omega); omega⟩
/-- All counts from the number of chunks on give the same digest, -/
theorem tree_count (k c) : ∀ f g r lo n, n ≤ f + 1 → n ≤ g + 1 → tree k c f r lo n = tree k c g r lo n
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, _, a, _ | _ + 1, 0, _, _, _, _, a => by simp only [tree, if_pos a]
  | f + 1, g + 1, r, lo, n, a, b => by
    simp only [tree]; split; rfl
    have := parts ‹_›; rw [tree_count k c f g _ _ _ (by omega) (by omega), tree_count k c f g _ _ (n - _) (by omega) (by omega)]
/-- and the same circuit. -/
theorem circuit_count [Ctx] (k c) : ∀ f g r lo n, n ≤ f + 1 → n ≤ g + 1 → (·.1) <$> treeG k c f r lo n = (·.1) <$> treeG k c g r lo n
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, _, a, _ | _ + 1, 0, _, _, _, _, a => by simp only [treeG, dif_pos a, map_pure]
  | f + 1, g + 1, r, lo, n, a, b => by
    by_cases h : n ≤ 1; · simp only [treeG, dif_pos h, map_pure]
    have step f : (·.1) <$> treeG k c (f + 1) r lo n = ((·.1) <$> treeG k c f false lo (2 ^ (n - 1).log2)) >>= fun x =>
        ((·.1) <$> treeG k c f false (lo + 2 ^ (n - 1).log2) (n - 2 ^ (n - 1).log2)) >>= fun y => (·.1) <$> cmpG (ck 0) 64 (20 + 8 * r.toNat) k (x.l ++ y.l) := by
      simp only [treeG, dif_neg h, map_bind, bind_map_left, map_pure, bind_pure_comp, Functor.map_map]
    have := parts h; rw [step, step, circuit_count k c f g _ _ _ (by omega) (by omega), circuit_count k c f g _ _ (n - _) (by omega) (by omega)]
open Recursion.Prog in
/-- The height 8 of the recursive verifier's trees holds 256 chaining values. -/
theorem parents_height (k) : ∀ a h cv r, 0 < cv.size → cv.size ≤ 2 ^ a → a ≤ h → parents k h cv r = parents k a cv r
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, p, f, _ => by simp only [parents]; rw [if_pos (by omega)]
  | a + 1, h + 1, cv, r, p, f, l => by
    simp only [parents]; split; rfl
    have n : ¬ cv.size ≤ 1 := by omega
    have e : lg cv.size - 1 = (cv.size - 1).log2 := by rw [lg, if_neg n]; rfl
    have ⟨u, v⟩ := parts n
    have w : (cv.size - 1).log2 < a + 1 := (Nat.log2_lt (by omega)).2 (by omega)
    have x := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt_succ w)
    have y := @Nat.lt_log2_self (cv.size - 1)
    rw [Nat.pow_succ] at f y
    rw [e, parents_height k a h _ _ (by simp; omega) (by simp; omega) (by omega), parents_height k a h (cv.extract _ cv.size) _ (by simp; omega) (by simp; omega) (by omega)]
end ClearedLeafRows.StepBounds
