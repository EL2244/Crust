import RamLinearTime.Background.Link
import RamLinearTime.Programming.Automaton

/-! # A consistent transcript is the true one -/

namespace RamLinearTime.Automaton

variable (A : Automaton)

/-- The claim that step `i` starts in the state `s i` and finds the value `v i` is consistent for `t` steps. -/
structure Consistent (s v : ℕ → ℕ) (t : ℕ) : Prop where
  start : s 0 = 0
  step : ∀ i < t, s (i + 1) = A.next i (s i) (v i)
  /-- The first step to access a cell finds 0. -/
  first : ∀ j < t, (∀ i < j, A.address i (s i) ≠ A.address j (s j)) → v j = 0
  /-- Every other step finds what the last access left. -/
  link : ∀ j < t, ∀ i, Link (fun k => A.address k (s k)) i j → v j = A.store i (s i) (v i)

theorem found_of_first {j : ℕ} (h : ∀ i < j, A.cell i ≠ A.cell j) : A.found j = 0 :=
  A.memory_eq_of_unaccessed (Nat.zero_le j) fun i _ => h i

theorem found_of_link {i j : ℕ} (h : Link A.cell i j) : A.found j = A.left i := by
  rw [found, h.2.1, A.memory_eq_left h.1 h.2.2]

variable {A}

theorem Consistent.eq_state {s v : ℕ → ℕ} {t : ℕ} (h : A.Consistent s v t) : s t = A.state t := by
  suffices ∀ j ≤ t, s j = A.state j ∧ (j < t → v j = A.found j) from (this t le_rfl).1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro le
    have before (i) (lt : i < j) : s i = A.state i ∧ v i = A.found i := (ih i lt (by omega)).imp_right (· (by omega))
    have state : s j = A.state j := by
      rcases j with _ | i
      · exact h.start
      · rw [h.step i le, (before i i.lt_succ_self).1, (before i i.lt_succ_self).2, state_succ]
    have cell (i) (le : i ≤ j) : A.address i (s i) = A.cell i :=
      congrArg _ (le.lt_or_eq.elim (fun lt => (before i lt).1) (· ▸ state))
    refine ⟨state, fun lt => ?_⟩
    by_cases earlier : ∃ i < j, A.cell i = A.cell j
    · obtain ⟨_, earlier, same⟩ := earlier
      obtain ⟨i, -, link⟩ := exists_link earlier same
      rw [A.found_of_link link, h.link j lt i (by grind [Link]), (before i link.1).1, (before i link.1).2, left]
    · rw [A.found_of_first (by grind), h.first j lt (by grind)]

end RamLinearTime.Automaton
