import ShannonKEM.Background.MetricSums
/-! This file defines binomial coefficients `chF` and finite sums of natural numbers `ns` in forms
that Lean's kernel can evaluate, and proves that they agree with Mathlib's (`chF_eq` and
`ns_eq`). It also proves `div_up`, which bounds a quotient from above by the integer quotient plus
one. -/
noncomputable section
namespace ShannonKEM.Tables
open Counting Evaluation Metrics
namespace Metrics
/-- From C(N, t), take up to `2 ^ d` steps along row `N` of Pascal's triangle, stopping at C(N, j).
The steps are split into halves, so that the kernel's recursion has depth only `d`. -/
def go (N j d : ℕ) : ℕ → ℕ → ℕ := d.rec (fun t c => if t < j then c * (N - t) / (t + 1) else c) fun d ih t c => if t < j then force (ih t c) fun c => force (t + 2 ^ d) fun t => ih t c else c
theorem go_eq (N j : ℕ) : ∀ d t, go N j d t (Nat.choose N (min t j)) = Nat.choose N (min (t + 2 ^ d) j)
  | 0, t => by
    show (if _ then _ else _) = _
    split
    · rw [show min t j = t by omega, show min (t + 2 ^ 0) j = t + 1 by omega]; exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) (Nat.choose_succ_right_eq N t).symm
    · rw [show min (t + 2 ^ 0) j = min t j by omega]
  | d + 1, t => by
    show (if _ then force (go N j d t _) fun c => force (t + 2 ^ d) fun t => go N j d t c else _) = _
    split
    · rw [force_eq, force_eq, go_eq N j d, go_eq N j d, Nat.pow_succ, Nat.mul_two, Nat.add_assoc]
    · generalize 2 ^ (d + 1) = y; rw [show min (t + y) j = min t j by omega]
/-- The binomial coefficient C(N, j), in a form that the kernel evaluates quickly. -/
def chF (N j : ℕ) : ℕ := force N fun N => force j fun j => go N j (j.log2 + 1) 0 1
theorem chF_eq (N j : ℕ) : chF N j = Nat.choose N j := by
  have := go_eq N j (j.log2 + 1) 0
  rw [Nat.zero_min, Nat.choose_zero_right, Nat.zero_add, Nat.min_eq_right (Nat.le_of_lt Nat.lt_log2_self)] at this
  rw [chF, force_eq, force_eq, this]
/-- The sum `f 0 + ... + f (k - 1)`, in a form that the kernel evaluates quickly. -/
def ns (f : ℕ → ℕ) (k : ℕ) : ℕ := k.rec 0 fun i a => a + f i
theorem ns_eq (f : ℕ → ℕ) : ∀ k, (ns f k : ℚ) = ∑ i ∈ Finset.range k, (f i : ℚ)
  | 0 => rfl
  | k + 1 => by rw [Finset.sum_range_succ, ← ns_eq f k, ← Rat.natCast_add]; rfl
/-- A rational number that is at most `a / b` is at most the integer quotient plus one. -/
theorem div_up (a : ℕ) {b : ℕ} {x : ℚ} (h : 0 < b) (e : x * b ≤ a) : x ≤ (a / b + 1 : ℕ) :=
  Rat.le_of_mul_le_mul_right (Rat.le_trans e (by rw [← Rat.natCast_mul, Nat.mul_comm]; exact Rat.natCast_le_natCast.2 (Nat.le_of_lt (Nat.lt_mul_div_succ a h)))) (Rat.natCast_pos.2 h)
end Metrics
end ShannonKEM.Tables
