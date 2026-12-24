import QuantumIdealCipher.Statements
import QuantumIdealCipher.Composition.AttackerAndSimulator
import QuantumIdealCipher.Composition.Transitivity

/-! # Single-stage games

An attack on the construction, run together with the simulator, is an attack on the ideal object. If it won less often,
the game and the attacker together would tell the real world from the ideal one. The paper cites this argument. Here it
is carried out twice.

| Files | What they show |
|-|-|
| **Only queries are counted, and the interface is in superposition** | |
| `Reachable`, `GameAndAttacker` | The game and the attacker are one distinguisher. |
| `AttackerAndSimulator` | The attacker and the simulator are one attacker. |
| **The attacker is a sequence of circuits, and the interface is measured** | |
| `Strategies`, `Inlining`, `RunningCircuits` | A distinguisher can run a circuit herself. |
| `Codes`, `Substitution`, `Memories` | Circuits can answer the queries of a circuit. |
| `Stacking` | So a machine in the middle can be counted with either neighbour. |
| `Experiments`, `Games`, `Transitivity` | The asymptotic consequences. | -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum

theorem composition : Composition := by
  intro Q X Y X' Y' _ _ _ _ _ _ _ _ _ _ _ _ _ con q perCall ε ⟨S, few, secure⟩ A
  obtain ⟨B, queries, attacks⟩ := exists_attacker A S
  refine ⟨B, queries ▸ Nat.mul_le_mul_left _ few, fun game short => ?_⟩
  -- One distinguisher serves for all real and all ideal worlds. A uniform response register is idle in each.
  obtain ⟨D, queries, plays⟩ := exists_distinguisher A
    (Z := Sum.elim (fun F => memoryless (standardOracle F)) fun E => S.withOracle (standardOracle E))
    (O := fun world => standardOracle (world.elim con.build id)) (alike := by rintro (_ | _) _ <;> rfl)
    (idle := ⟨_, isState_uniformKet, fun _ => funext fun _ => standardOracle_mulVec ..⟩) game
  have real (F) := (acceptance_either_eq_probAgainst D _ _).trans
    ((plays (.inl F)).trans (probAgainst_nested_memoryless A game (standardOracle F) _).symm)
  have ideal (E) := (plays (.inr E)).trans (attacks game (standardOracle E)).symm
  refine le_of_eq_of_le ?_ (secure D (queries ▸ short))
  exact (congrArg₂ (|· - ·|) (con.primitive.ex_congr real) (con.target.ex_congr ideal)).symm

theorem efficient_composition : EfficientComposition := fun _ _ _ _ _ secure => secure.preservesSecurity

end QuantumIdealCipher
