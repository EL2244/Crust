import SatTimeSpace.Slowdown.Formulas
import SatTimeSpace.Slowdown.SearchMachine
/-!
# The slowdown (Section 6)

A slowdown runs the supposed algorithm for satisfiability to remove a quantifier, and raises the
running time to the power c.

Read `Background/Programs.lean` (programs, sizes and time), the start of
`LocalReduction/Constraints.lean` (clauses) and `Slowdown/Hypothesis.lean` (the hypothesis to be
refuted) first. This file derives the slowdown from that hypothesis.

In the proofs here and later, `pt` shows that a function is computed in time q^O(1), and the lemmas
`NTime.…` of `Background/Nondeterminism.lean` assemble a nondeterministic machine from its parts.
-/
namespace SatTimeSpace

variable {c : ℚ}

open BinarySearch in
/-- **Lemma 6.9: a slowdown removes a universal quantifier.** Let the input `A` have at
most about 2^n bits, and let I be at most its length. If the truth value of `Q A i` is computed in
nondeterministic time 2^n, then a deterministic machine with short configurations decides
`∀ i < I, Q A i` in time 2^(c n).

The proof is a binary search for a counterexample. The paper's first form of the slowdown is one
round of it. -/
theorem slowdown (hc : 1 ≤ c) (W : Algorithm c) {α : Type} [Enc α] [Data α] (g : α → Tree)
    (x I n : α → ℕ) (Q : α → BitArray → ℕ → Prop)
    (hg : PolyTime g) (hx : Small x) (hI : PolyTime I) (hn : Small n) (hIx : ∀ p, I p ≤ 2 ^ x p)
    (input : (fun p => (x p : ℚ)) ≼ fun p => (n p : ℚ))
    (hQ : SingleValued W g Q fun p => (n p : ℚ)) :
    ∃ (M : Machine α) (K : ℕ), ((fun p => (M.clock p : ℚ)) ≼ fun p => c * (n p : ℚ)) ∧
      ∀ p (A : BitArray), A.logLength = x p → (∀ j ≤ K * (n p + lg p), W.Correct (g p) j) →
        ∀ T, 2 ^ M.clock p ≤ T → (M.ans p (M.run p A.bit T) = true ↔ ∀ i < I p, Q p A i) := by
  -- Each round has two formulas, which say that a counterexample lies in the left or the right
  -- half. In the last round they say that Q holds or fails at the index that was found.
  obtain ⟨addr, clause, la, K, haddr, hclause, hla, small, large, formulas⟩ :=
    formulas_of_accepted (ok := fun p => W.Correct (g p)) (B := fun p => 4 * x p + 3) hg hx hn (by pt)
      input (rightAnswer_accepted (ok := fun p => W.Correct (g p)) (n := fun p => (n p : ℚ))
        (Q := Q) hx hI hQ.1 hQ.2)
  -- The machine runs the algorithm on them, and computes each clause when it is read.
  obtain ⟨M, time, searches⟩ := exists_search_machine W hg hx hla haddr hclause
  refine ⟨M, K + 1, time.trans (LogLe.smul (zero_le_one.trans hc) ⟨K, fun p => ?_⟩),
    fun p A length correct T long => (searches p A.bit T long).trans ?_⟩
  · dsimp only
    exact_mod_cast small p
  -- The search is correct if the algorithm is correct in those rounds in which exactly one
  -- formula is satisfiable. In the other rounds either answer will do.
  refine search_correct (hIx p) fun r pre round spelled b right wrong => ?_
  have short (b : Bool) : sz (r, pre, b) ≤ 4 * x p + 3 := by
    simp only [sz_pair]
    linarith [sz_nat_le_self r, sz_nat_le spelled, sz_bool b]
  have formula (b) := formulas p (r, pre, b) A length (short b) fun j hj =>
    correct j (hj.trans (Nat.mul_le_mul_right _ K.le_succ))
  exact correct (la p) ((small p).trans (by simp only [Nat.add_mul, Nat.mul_add]; omega)) (large p) _
    (fun b => (formula b).1) b ((formula b).2.2 right) (mt (formula _).2.1 wrong)

end SatTimeSpace
