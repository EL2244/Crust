import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# A few successes from many fresh draws

Both lemmas of Section 17 look at independent draws one at a time, in an order that may depend on what they have seen,
and need a few of them to succeed. This file has the tail bound for such a process.
-/

namespace CipherToDecoding.LowerBound
open Finset Function

variable {J Ω State : Type} [DecidableEq J] {step : J → Ω → State → State → Prop}

/-- From the state `s`, some `j` steps that use different draws `ω a`, with `a ∈ U`, lead to a state that is `done`. -/
def Wins (step : J → Ω → State → State → Prop) (done : State → Prop) (ω : J → Ω) : ℕ → Finset J → State → Prop
  | 0, _, s => done s
  | j + 1, U, s => ∃ a ∈ U, ∃ s', step a (ω a) s s' ∧ Wins step done ω j (U.erase a) s'

theorem Wins.mono {done : State → Prop} {ω ω' : J → Ω} {j : ℕ} {U V : Finset J} {s : State}
    (h : Wins step done ω j U s) (sub : U ⊆ V) (same : ∀ a ∈ U, ω' a = ω a) : Wins step done ω' j V s := by
  induction j generalizing U V s with
  | zero => exact h
  | succ j ih =>
    obtain ⟨a, ha, s', first, rest⟩ := h
    exact ⟨a, sub ha, s', same a ha ▸ first, ih rest (erase_subset_erase a sub) fun b hb =>
      same b (mem_of_mem_erase hb)⟩

/-- Let `Within j s` mean that `s` is `j` successes from the goal. Suppose that, while more than `reserve` draws are
unused, one of them succeeds with probability `p`. Then `m` further draws fail with probability at most
`2 ^ j (1 - p / 2) ^ m`. -/
theorem pr_not_wins_le [Finite J] (μ : Law Ω) (Within : ℕ → State → Prop) {p : ℝ} (hp : p ≤ 1) {reserve : ℕ}
    (progress : ∀ j s (U : Finset J), Within (j + 1) s → reserve < #U →
      ∃ a ∈ U, p ≤ μ.pr fun v => ∃ s', step a v s s' ∧ Within j s')
    {m j : ℕ} {s : State} {U : Finset J} (start : Within j s) (enough : reserve + m ≤ #U) :
    ((μ.iid J).pr fun ω => ¬Wins step (Within 0) ω j U s) ≤ 2 ^ j * (1 - p / 2) ^ m := by
  classical
  have nonneg (j m : ℕ) : 0 ≤ 2 ^ j * (1 - p / 2) ^ m := mul_nonneg (by positivity) (pow_nonneg (by linarith) m)
  induction m generalizing j s U with
  | zero => exact (Law.pr_le_one _ _).trans (by rw [pow_zero, mul_one]; exact one_le_pow₀ one_le_two)
  | succ m ih =>
    rcases j with _ | j
    · exact (Law.pr_eq_zero _ fun _ h => h start).trans_le (nonneg _ _)
    obtain ⟨a, ha, likely⟩ := progress j s U start (by omega)
    have left : reserve + m ≤ #(U.erase a) := by rw [card_erase_of_mem ha]; omega
    have unused (ω : J → Ω) (v) : ∀ b ∈ U.erase a, update ω a v b = ω b :=
      fun b hb => update_of_ne (ne_of_mem_erase hb) _ _
    rw [Law.pr_pi_update _ a]
    refine (Law.ex_comm _ μ _).trans_le <| (μ.ex_mono (ψ := fun v =>
      if ∃ s', step a v s s' ∧ Within j s' then 2 ^ j * (1 - p / 2) ^ m else 2 ^ (j + 1) * (1 - p / 2) ^ m)
      fun v => ?_).trans ?_
    · change ((μ.iid J).pr fun ω => ¬Wins step (Within 0) (update ω a v) (j + 1) U s) ≤ _
      split_ifs with success
      · obtain ⟨s', first, closer⟩ := success
        exact (Law.pr_mono _ fun ω lost wins =>
          lost ⟨a, ha, s', by rwa [update_self], Wins.mono wins subset_rfl (unused ω v)⟩).trans (ih closer left)
      · exact (Law.pr_mono _ fun ω lost wins => lost (Wins.mono wins (erase_subset a U) (unused ω v))).trans
          (ih start left)
    · rw [Law.ex_ite, pow_succ, pow_succ]
      linarith [mul_le_mul_of_nonneg_right likely (nonneg j m)]

/-- Distinct entries of a uniform list, arranged in a table, are independent draws. -/
theorem law_table {A B C : Type} [Finite A] [Finite B] [Finite C] [Finite Ω] [Nonempty Ω] {e : A → B → C}
    (distinct : Injective2 e) : (law fun (f : C → Ω) a b => f (e a b)) = unif _ :=
  (law_comp (law_restrict distinct.uncurry) (Equiv.curry A B Ω)).trans (law_bijective (Equiv.bijective _))

end CipherToDecoding.LowerBound
