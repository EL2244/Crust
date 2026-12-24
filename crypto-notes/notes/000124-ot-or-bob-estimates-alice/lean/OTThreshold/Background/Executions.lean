import Shared.Probability.Basic
import OTThreshold.Definitions.Protocols

/-! # Executions of a protocol -/

namespace OTThreshold

theorem length_of_mem_randomTape {n : ℕ} {r : Tape} (h : r ∈ (randomTape n).support) : r.length = n := by
  obtain ⟨_, rfl⟩ := mem_support_law.1 h
  exact List.length_ofFn

theorem ex_randomTape_add (m n : ℕ) (φ : Tape → ℝ) :
    (randomTape (m + n)).ex φ = (randomTape m).ex fun r => (randomTape n).ex fun r' => φ (r ++ r') := by
  simp only [randomTape, law, Law.ex_map, ← List.ofFn_fin_append]
  rw [← ex_unif_equiv (Fin.appendEquiv m n), ex_unif_pair]
  rfl

namespace ProtocolWithInputs
variable {A B X Y : Type} (π : ProtocolWithInputs A B X Y) (x : A) (y : B) (r s : Tape)

theorem history_succ (k : ℕ) : π.history x y r s (k + 1) = π.history x y r s k ++
    [if k % 2 = 0 then π.sayA ⟨x, r, π.history x y r s k⟩ else π.sayB ⟨y, s, π.history x y r s k⟩] := rfl

@[simp] theorem length_history (k : ℕ) : (π.history x y r s k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [history_succ, List.length_append, ih, List.length_singleton]

theorem take_history {j k : ℕ} (h : j ≤ k) : (π.history x y r s k).take j = π.history x y r s j := by
  induction k, h using Nat.le_induction with
  | base => exact List.take_of_length_le (by simp)
  | succ k le ih => rw [history_succ, List.take_append_of_le_length (by simpa), ih]

/-- What is said does not depend on the outputs or on the number of messages. -/
theorem history_congr {X' Y' : Type} (π' : ProtocolWithInputs A B X' Y') (sayA : π'.sayA = π.sayA)
    (sayB : π'.sayB = π.sayB) : π'.history = π.history := by
  funext x y r s k
  induction k with
  | zero => rfl
  | succ k ih => rw [history_succ, history_succ, ih, sayA, sayB]

theorem ex_views (φ : View A × View B → ℝ) :
    (π.views x y).ex φ = (randomTape π.coins).ex fun r => (randomTape π.coins).ex fun s =>
      φ (⟨x, r, π.history x y r s π.rounds⟩, ⟨y, s, π.history x y r s π.rounds⟩) := rfl

end ProtocolWithInputs
end OTThreshold
