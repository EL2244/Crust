import EKEM.Machine.Computes
import EKEM.ChosenCiphertexts.Worlds

/-! # What it takes to run the attacker

A host answers the attacker's queries by straight-line computations. They may use its tables, a fixed argument, and a
state that it keeps from one query to the next. -/

noncomputable section
namespace EKEM
open Complexity

/-- A host, in each situation `x : X`. -/
structure Host (X α σ κ : Type) where
  hash : X → Hash
  table : κ → X → ℕ → Bool
  /-- The table that is the attacker's input. -/
  input : κ
  arg : X → α
  state : X → Record → σ
  world : X → World
  (marks target : X → Marks)

namespace Host
variable {X α σ κ : Type} [Bits α] [Bits σ] (h : Host X α σ κ)

/-- The host computes `v` from its argument, its state and a question of `a` bits. -/
abbrev Computes (mode : Mode) (a : ℕ) {β : Type} [Bits β] (v : X → Record → List Bool → β) (t : ℕ) : Prop :=
  EKEM.Computes (X := (X × Record) × (Fin a → Bool))
    ⟨mode, fun p => h.hash p.1.1, Set.range fun k p => h.table k p.1.1⟩
    (wires fun p => ((h.arg p.1.1, h.state p.1.1 p.1.2), p.2)) (fun p => v p.1.1 p.1.2 (.ofFn p.2)) t

open Classical in
/-- Every query is dealt with in `cost` steps, with the copying of the question, the answer and the state. -/
structure Answers (cost : ℕ) : Prop where
  target_le : ∀ x s kind q, h.target x s kind q → h.marks x s kind q
  start : ∀ x j, bit j (h.state x []) = 0
  /-- Whether the question is in the target, whether the run ends, the next state, and the answer. -/
  classical : ∀ kind, ∀ a ≤ maxQuery, ∀ b ≤ maxQuery, ∃ t, t + 2 * len α + 3 * len σ + 2 ^ 32 ≤ cost ∧
    h.Computes .classical a (fun x s q => (decide (h.target x s kind q),
      decide (h.marks x s kind q ∨ (h.world x).response s kind q = none), h.state x (s.next kind q),
      fun j : Fin b => ((h.world x).response s kind q).elim false (· j))) t
  superposed : ∀ a ≤ maxQuery, ∀ b ≤ maxQuery, ∃ t t', 4 * t + 2 * t' + 12 * (len α + len σ) + 2 ^ 31 ≤ cost ∧
    h.Computes .reversible a (fun x s q => decide (h.target x s none q)) t ∧
    h.Computes .reversible a (fun x s q => decide (h.marks x s none q)) t ∧
    h.Computes .reversible a (fun x s q (j : Fin b) => (h.world x).hash s q j) t'

end Host
end EKEM
