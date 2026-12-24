import PlainWords.PlainStatements
import LedgerRules.StepBounds
/-! The counts in the plain statements do not run out. -/
namespace PlainRecursion.StepBounds
open LedgerRules.ChainCircuits Kit
open _root_.StepBounds (Under halves least_fits)
theorem pairs_le : ∀ l, 2 * (pairs l).1.length ≤ l.length + 1
  | a :: b :: r => by have := pairs_le r; simp only [pairs, List.length_cons]; omega
  | [_] | [] => by simp [pairs]
theorem join_count : ∀ n m l, l.length ≤ n + 1 → l.length ≤ m + 1 → join n l = join m l
  | n, m, [], _, _ | n, m, [_], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _, f, _ | _ + 1, 0, _ :: _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: r, f, g => by
    have := pairs_le (a :: b :: r)
    simp only [List.length_cons] at f g this
    simp only [join]; rw [join_count n m _ (by omega) (by omega)]
theorem word_count (b) {n} (l : (opens b).length ≤ n) : join n ((opens b).map hv) = word b := join_count _ _ _ (by simp; omega) (by simp)
theorem root_under (t) : ∀ d (l : List W4) x, l.length ≤ 2 ^ d → x ∈ l → Under (fun a b => H t [a, b]) x (root t d l)
  | 0, [_], _, _, m => by cases List.mem_singleton.1 m; exact .here
  | 0, _ :: _ :: _, _, f, _ => by simp at f
  | d + 1, a :: l, x, f, m => by
    have ⟨u, p, q⟩ := halves f m
    rw [root]; exact u.elim (.left _ <| root_under t d _ x p ·) (.right _ <| root_under t d _ x q ·); nofun
theorem tree_under (t) {l : List W4} {x} (m : x ∈ l) : Under (fun a b => H t [a, b]) x (tree t l) := root_under t _ l x (least_fits _) m
#print axioms word_count
#print axioms tree_under
end PlainRecursion.StepBounds
