import Shared.Cryptography.Ideal.Presampling

/-! # Bit fixing

To a test that makes few queries, the oracles in any set that is not too rare look like random oracles with a few fixed
answers. That is Lemma 12.6. We prove the consequence that the paper draws from it: if every choice of fixed answers can be
told from the set, then the set is rare. -/

noncomputable section
namespace ShallowCiphers
open Cryptography

variable {Q R Ω : Type} {μ : Law (Q → R)}

private theorem given_given {τ τ' : List (Q × R)} (both : Possible μ (τ ++ τ')) :
    given (given μ τ) τ' = given μ (τ ++ τ') := by
  have pos := both.pos
  simp only [given, agrees_append] at pos ⊢
  exact Law.cond_cond pos

/-- Suppose that for each list τ of at most jT answers, some random test with T queries accepts every bad oracle with
probability at least b, and a random oracle with the answers τ with probability at most rb. Then the bad oracles have
probability at most r^j.

The test for the empty list gains one factor r. It fixes T answers, and given these the bad oracles are rare by
induction. -/
theorem bit_fixing {bad : (Q → R) → Prop} (coins : Law Ω) {T j : ℕ} {r b : ℝ} (nonneg : 0 ≤ r) (pos : 0 < b)
    (tests : ∀ τ, τ.length ≤ j * T → Possible μ τ → ∃ test : Ω → (Q → R) → Prop, (∀ ω, HasQueries (test ω) T) ∧
      (∀ O, bad O → b ≤ coins.pr (test · O)) ∧ ((given μ τ).ex fun O => coins.pr (test · O)) ≤ r * b) :
    μ.pr bad ≤ r ^ j := by
  classical
  induction j generalizing μ with
  | zero => simpa using μ.pr_le_one bad
  | succ j ih =>
    obtain ⟨test, queries, often, seldom⟩ := tests [] (Nat.zero_le _) (possible_nil μ)
    rw [given_nil] at seldom
    have later (τ) (short : τ.length ≤ T) (possible : Possible μ τ) : (given μ τ).pr bad ≤ r ^ j := by
      refine ih fun τ' short' ⟨O, drawn, agrees⟩ => ?_
      rw [possible.mem_support] at drawn
      have both : Possible μ (τ ++ τ') := ⟨O, drawn.1, agrees_append.2 ⟨drawn.2, agrees⟩⟩
      rw [given_given both]
      exact tests _ (by rw [List.length_append]; linarith) both
    refine le_of_mul_le_mul_left ?_ pos
    calc b * μ.pr bad ≤ μ.ex fun O => coins.pr (test · O) * if bad O then 1 else 0 := by
          rw [Law.pr_eq, ← Law.ex_const_mul]
          exact μ.ex_mono fun O => by split_ifs with h <;> simp [often O, h]
      _ = coins.ex fun ω => μ.ex fun O => (if test ω O then 1 else 0) * if bad O then 1 else 0 := by
          simp only [Law.ex_comm coins, Law.ex_mul_const, Law.pr_eq]
      _ ≤ coins.ex fun ω => μ.pr (test ω) * r ^ j := coins.ex_mono fun ω => by
          simpa only [decide_eq_true_eq, Law.pr_eq] using ((queries ω).map fun p => decide p).ex_ite_le later
      _ = (μ.ex fun O => coins.pr (test · O)) * r ^ j := by rw [Law.ex_mul_const]; exact congrArg (· * _) (Law.ex_comm ..)
      _ ≤ b * r ^ (j + 1) := by grw [seldom]; exact le_of_eq (by ring)

end ShallowCiphers
