import AaronsonAmbainis.Simulation.ProductSpaces

/-!
# The simulation conjecture

Theorem 1.1 is Corollary 7.2 for uniform bits and the phase oracle. The steps are in the folder `Simulation`:

* `Greedy`: the classical algorithm, which reads coordinates of large expected weight, and its number of queries;
* `Approximation`: it approximates `f` if small expected weights make `f` nearly constant, which `Concentration` proves;
* `Hybrid` and `Moments`: for an acceptance probability, the tree can stop at a threshold `T` times larger;
* `ProductSpaces`: Theorem 7.1 and Corollary 7.2.
-/

noncomputable section
namespace AaronsonAmbainis
open Shared.Quantum
open ProductSpace (uniform)

variable (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Access to a string of bits by the phase oracle. -/
abbrev phaseAccess : QuantumAccess (uniform X Bool) where
  Answer := Bool
  gate _ (v : Bool) := Matrix.diagonal fun b => if b && v then -1 else 1
  gate_isUnitary _ _ := isUnitary_diagonal fun _ => by split_ifs <;> simp

theorem phaseAccess_oracle (x : X → Bool) : (phaseAccess X).oracle x = phaseOracle x := by
  ext ⟨i, b⟩ ⟨j, c⟩
  simp only [QuantumAccess.oracle, controlled_apply, phaseOracle, Matrix.diagonal_apply, Prod.mk.injEq, ite_and]

/-- Access to a function by the standard oracle. -/
abbrev standardAccess : QuantumAccess (uniform X Y) where
  Answer := Y
  gate _ (v : Y) := basisMap (· + v)
  gate_isUnitary _ v := isIsometry_basisMap (add_left_injective v)

theorem standardAccess_oracle (H : X → Y) : (standardAccess X Y).oracle H = standardOracle H := by
  ext ⟨i, y⟩ ⟨j, z⟩
  obtain rfl | h := eq_or_ne i j <;> simp [QuantumAccess.oracle, controlled_apply, standardOracle, basisMap_apply, *]

/-- **Theorem 1.1.** -/
theorem simulation_theorem : SimulationTheorem := by
  refine ⟨2 ^ 26 * (4 / Real.log 2) ^ 3, fun n T A ε δ hT queries hε hε1 hδ hδ1 => ?_⟩
  obtain ⟨tree, depth, -, accurate⟩ :=
    simulation_on_product_spaces _ (phaseAccess (Fin n)) A T ε δ hT queries hε hε1 hδ (by linarith)
  obtain ⟨g, depth_g, eval_g⟩ := tree.hasDecisionTree depth
  refine ⟨g, ((Nat.cast_le.2 depth_g).trans (Nat.floor_le (by positivity))).trans ?_, ?_⟩
  · have two_le : 2 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith)
    have one_le : 1 ≤ Real.logb 2 (1 / δ) := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by rwa [Real.rpow_one])
    have cube : Real.logb 2 (3 / δ) ≤ 3 * Real.logb 2 (1 / δ) := by
      refine (Real.logb_le_logb_of_le one_lt_two (by positivity) ?_).trans_eq (Real.logb_pow 2 (1 / δ) 3)
      rw [div_eq_mul_one_div 3]
      nlinarith [mul_le_mul two_le two_le zero_le_two (by positivity)]
    have rounded : ⌈Real.logb 2 (3 / δ)⌉₊ ≤ 4 * Real.logb 2 (1 / δ) := by
      linarith [Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two ((one_le_div hδ).2 (by linarith : δ ≤ 3)))]
    calc _ ≤ 2 ^ 26 * T ^ 5 * (4 * Real.logb 2 (1 / δ)) ^ 3 / ε ^ 3 := by gcongr
      _ = _ := by rw [Real.logb]; ring
  · simpa only [law_uniform, phaseAccess_oracle, eval_g] using accurate

/-- **Theorem 1.1 for random oracles.** -/
theorem random_oracle_simulation : RandomOracleSimulation := by
  intro X Y _ _ _ _ _ T A ε δ hT queries hε hε1 hδ hδ1
  obtain ⟨tree, depth, bounded, accurate⟩ :=
    simulation_on_product_spaces _ (standardAccess X Y) A T ε δ hT queries hε hε1 hδ hδ1
  obtain ⟨g, cost, run⟩ := tree.exists_queryAlg depth
  exact ⟨g, cost, fun H => run H ▸ bounded H, by simpa only [law_uniform, standardAccess_oracle, run] using accurate⟩

end AaronsonAmbainis
