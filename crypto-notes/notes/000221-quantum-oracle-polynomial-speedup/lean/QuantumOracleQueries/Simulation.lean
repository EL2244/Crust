import QuantumOracleQueries.Fakes.Circuits
import QuantumOracleQueries.Rare
import QuantumOracleQueries.Simulation.AllInputs
import QuantumOracleQueries.Simulation.ClassicalEve
import QuantumOracleQueries.Simulation.QuantumEve
import QuantumOracleQueries.Simulation.Trees

/-!
# Section 6: simulation on all inputs at once

Each part of Theorem 6.1 is an algorithm that rarely fails on a fixed input, followed by the union bound. For part (b):

* a circuit can be run on fakes (`Description.fakeable`);
* so a quantum computer can follow Eve's strategy (`Fakeable.exists_quantum_eve`), and so can a classical one if
  `PromiseBQP ⊆ PromiseBPP` (`Fakeable.exists_classical_eve`);
* whoever follows it rarely fails (`IsEve.rarely_fails`).
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity

/-- **Theorem 6.1(a).** For each input, follow the decision tree of Theorem 5.1 and accept with the probability at the leaf. -/
theorem simulation_in_unlimited_time : SimulationInUnlimitedTime := by
  intro n m S T A ε γ hT few hε hε1 hγ hγ1
  have hk : 1 ≤ S + ⌈Real.logb 2 (3 / γ)⌉₊ :=
    le_add_left (Nat.ceil_pos.2 (Real.logb_pos one_lt_two ((one_lt_div hγ).2 (by linarith))))
  choose g depth bounded accurate using fun a => (A a).exists_tree [] hT (few a) hε hε1 hk
  choose B queries run using fun a => exists_algorithm_of_tree (depth a) coin
  refine ⟨B, fun a => ?_, pr_exists_input_le S 3 (by simp) hγ fun a => ?_⟩
  · rw [queries, ← Nat.cast_add]
    exact Nat.floor_le (by positivity)
  · simpa only [run, fake_nil, mass_coin (bounded a _).1 (bounded a _).2, ite_true] using accurate a

/-- An algorithm that follows Eve's strategy against every circuit simulates every circuit. -/
theorem simulatesAllCircuits_of_isEve {G : AlgebraicGates} {B : UniformAlgorithm (ℕ × ℕ) Bool}
    (follows : ∀ p, 1 ≤ p.2.2.1 → 1 ≤ p.2.2.2 → IsEve (p.1.guess G p.2.1) p.2.2.1 p.2.2.2 (B p)) :
    SimulatesAllCircuits G B := by
  intro n m S T E A γ hT few hE hγ hγ1 k eve
  have hk : 1 ≤ k := le_add_left <| Nat.ceil_pos.2 <| Real.logb_pos one_lt_two <| (one_lt_div hγ).2 <| by
    linarith [(Nat.one_le_cast (α := ℝ)).2 hE]
  have isEve (a : BitString S) := follows (A.describe, List.ofFn a, E, k) hE hk
  refine ⟨fun a => (isEve a).queries_le ((A.queries_attack a).trans_le (max_le hT few)),
    pr_exists_input_le S (16 * E) (by simp) hγ fun a => ?_⟩
  rw [QuantumCircuit.run_eq]
  exact (isEve a).rarely_fails hE hk (· = true)

/-- **Theorem 6.1(b)** on a quantum computer. -/
theorem simulation_in_quantum_time : SimulationInQuantumTime := fun G =>
  have ⟨B, efficient, follows⟩ :=
    (Description.fakeable_guess G (ℕ × ℕ)).exists_quantum_eve (E := (·.2.2.1)) (k := (·.2.2.2)) (by ptime) (by ptime)
  ⟨B, efficient, simulatesAllCircuits_of_isEve follows⟩

/-- **Theorem 6.1(b)** on a classical computer. -/
theorem simulation_in_probabilistic_time : SimulationInProbabilisticTime := fun collapse G =>
  have ⟨B, efficient, follows⟩ :=
    (Description.fakeable_guess G (ℕ × ℕ)).exists_classical_eve collapse (E := (·.2.2.1)) (k := (·.2.2.2)) (by ptime) (by ptime)
  ⟨B, efficient, simulatesAllCircuits_of_isEve follows⟩

end QuantumOracleQueries
