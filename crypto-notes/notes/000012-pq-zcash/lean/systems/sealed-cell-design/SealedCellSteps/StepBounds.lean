import SealedCellSteps.KernelBlake3
import SealedCellSteps.Tower
/-! The counts on which the sealed-cell design's packed trees and field products recurse do not run out. -/
namespace SealedCell.StepBounds
theorem layer_le : ∀ l, 2 * (layer l).length ≤ l.length + 1
  | [] | [_] => by simp [layer]
  | _ :: _ :: l => by have := layer_le l; simp only [layer, List.length_cons]; omega
theorem pack_count : ∀ n m l, l.length ≤ n + 1 → l.length ≤ m + 1 → pack n l = pack m l
  | n, m, [], _, _ | n, m, [_], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _, f, _ | _ + 1, 0, _ :: _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: l, f, g => by
    have := layer_le (a :: b :: l)
    simp only [List.length_cons] at f g this
    simp only [pack]; exact pack_count n m _ (by omega) (by omega)
/-- 64 steps take in every bit of a word. -/
theorem mul_count : ∀ n m a b, b < 2 ^ n → n ≤ m → Fast.mul m a b = Fast.mul n a b
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, _, b, f, _ => by obtain rfl : b = 0 := by omega
                               simp [Fast.mul]
  | n + 1, m + 1, a, b, f, l => by
    simp only [Fast.mul, Fast.force_eq]
    rw [mul_count n m _ _ (by rw [Nat.pow_succ] at f; show b >>> 1 < _; omega) (by omega)]
end SealedCell.StepBounds
