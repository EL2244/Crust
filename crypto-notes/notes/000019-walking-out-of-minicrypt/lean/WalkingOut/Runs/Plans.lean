import WalkingOut.Definitions.Conversation
import Shared.Probability.Basic

/-! # Averaging over Bob's plans -/

namespace WalkingOut
variable {l : List Strategy} {m : ℕ}

@[simp] theorem length_stopsAndRelays (m : ℕ) : (stopsAndRelays m).length = 4 * m := by
  simp [stopsAndRelays, mul_comm]

/-- The list has the stops at levels 0 to `m` and the relays at steps 1 to `m`. -/
theorem mem_stopsAndRelays {s : Strategy} (h : s ∈ stopsAndRelays m) :
    (∃ j ≤ m, s = .stop j) ∨ ∃ j < m, s = .relay (j + 1) := by
  simp only [stopsAndRelays, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, or_self] at h
  obtain ⟨j, lt, rfl | rfl | rfl⟩ := h
  exacts [.inl ⟨j, lt.le, rfl⟩, .inl ⟨j + 1, lt, rfl⟩, .inr ⟨j, lt, rfl⟩]

theorem Plan.strategy_mem (p : Plan l) : p.strategy ∈ Strategy.read :: l := List.get_mem _ _

/-- A sum over the stops and relays, one step at a time. -/
theorem sum_stopsAndRelays (f : Strategy → ℝ) (m : ℕ) : ((stopsAndRelays m).map f).sum =
    ∑ j ∈ Finset.range m, (f (.stop j) + f (.stop (j + 1)) + 2 * f (.relay (j + 1))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [stopsAndRelays, List.range_succ, two_mul, add_assoc]

/-- The mean of a function of the strategy, over a uniform plan. -/
theorem ex_plan (l : List Strategy) (f : Strategy → ℝ) :
    ((unif (Plan l)).ex fun p => f p.strategy) = (f .read + (l.map f).sum) / (l.length + 1) := by
  simp [ex_unif, Fin.sum_univ_succ, Plan.strategy]

end WalkingOut
