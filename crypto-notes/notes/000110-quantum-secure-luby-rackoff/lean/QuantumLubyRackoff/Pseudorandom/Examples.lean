import QuantumLubyRackoff.Pseudorandom

/-! # Tests of the circuit model

The notion of security in Corollary 13.1 can be met, and it can fail. Four more tests are in other files:
* Simon's algorithm is among the attackers (`three_rounds_not_prp`, `four_rounds_not_strong_prp`, in `Simon.lean`);
* the oracle gate is the usual query (`Reduction.oracleGate_mulVec_toBools`, in `Circuits.lean`);
* a keyed function that takes polynomial time has small circuits (`SmallCircuits.of_efficient`, in `Keys.lean`);
* the usual gates form a gate set (`isGateSet_standardGates`, in the shared library). -/

namespace QuantumLubyRackoff
open Equiv Matrix Shared.Quantum Reduction
open Complexity (Bits Idx len LinearBits)

theorem uniform_function_secure (gates : Set QGate) (r : ℕ) :
    QuantumSecure gates fun n => prfAdvantage (unif (Fin r × Word n → Word n)) := fun _ => .of_forall fun _ _ _ => by
  simp only [prfAdvantage, circuitAdvantage, sub_self, abs_zero]
  positivity

/-- A circuit with one call reads a bit of the oracle's value at 0. -/
theorem exists_circuit_reading (gates : Set QGate) {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] (j : Idx X) :
    ∃ D : CircuitAttacker gates X X, D.size = 1 + 2 * len X ∧
      ∀ world, circuitAccepts D world = world.pr fun O => toBools (O 0) j = true := by
  obtain ⟨D, -, length, qubits, same⟩ := exists_numbered (gates := gates) (X := X) (Y := X) [.query () (.refl _)] (.inr j)
  have start : zeros = ket (Sum.elim (toBools (0 : X)) (toBools (0 : X))) :=
    congrArg ket (funext (by rintro (_ | _) <;> simp [toBools, Complexity.bit_zero]))
  refine ⟨D, by simp [OracleCircuitAlgorithm.size, length, qubits, Complexity.card_idx, two_mul], fun world => ?_⟩
  rw [circuitAccepts_eq, Law.pr_eq]
  refine world.ex_congr fun O => ?_
  simp only [same, run, QOracleCircuit.op, Matrix.one_mul, onWires_refl]
  rw [start, oracleGate_mulVec_toBools, outcomeProb_ket, zero_add]
  rfl

/-- That circuit tells the identity from a uniform permutation with advantage 1/2. -/
theorem identity_insecure (gates : Set QGate) :
    ¬QuantumSecure gates fun n => prpAdvantage (Law.pure (1 : Perm (Block n))) := fun secure => by
  obtain ⟨n, bound, large⟩ := (Filter.Eventually.and (secure 2) (Filter.eventually_ge_atTop 5)).exists
  have j : Idx (Block n) := .inl ⟨⟨0, by omega⟩, ()⟩
  obtain ⟨D, size, reads⟩ := exists_circuit_reading gates j
  have half : ((unif (Perm (Block n))).pr fun π => toBools (π 0) j = true) = 1 / 2 := by
    obtain ⟨ones, h⟩ := toBools_surjective (Y := Block n) fun _ => true
    have flip := pr_unif_comp (law_mul_left (Equiv.addRight ones)) fun π : Perm (Block n) => ¬toBools (π 0) j = true
    rw [Law.pr_congr _ (F := fun π => toBools (π 0) j = true) fun π => by simp [toBools_add, h], Law.pr_not] at flip
    linarith
  have small : D.size ≤ n ^ 2 := by
    rw [size, show len (Block n) = n + n by simp]
    nlinarith
  have advantage : prpAdvantage (Law.pure 1) D = 1 / 2 := by
    rw [prpAdvantage, circuitAdvantage, reads, reads, Law.pr_map, Law.pr_map, half, Law.pr_pure]
    simp [toBools, Complexity.bit_zero]
  exact (advantage.ge.trans (bound D small)).not_gt
    (one_div_lt_one_div_of_lt two_pos (mod_cast (by nlinarith : 2 < n ^ 2)))

/-- So the identity is not a strong pseudorandom permutation either. -/
theorem identity_insecure_bothWays {gates : Set QGate} (hG : IsGateSet gates) :
    ¬QuantumSecure gates fun n => strongPrpAdvantage (Law.pure (1 : Perm (Block n))) := fun secure =>
  identity_insecure gates (LookAlike.forward hG secure)

/-- The function 0 is not pseudorandom, since its network is the identity. -/
theorem zero_function_insecure {gates : Set QGate} (hG : IsGateSet gates) :
    ¬QuantumSecure gates fun n => prfAdvantage (Law.pure (0 : Fin 4 × Word n → Word n)) := fun secure => by
  have identity (n : ℕ) : keyedNetwork (Law.pure (0 : Fin 4 × Word n → Word n)) = Law.pure 1 :=
    congrArg Law.pure (Equiv.ext fun x => show (x.1 + 0 + 0, x.2 + 0 + 0) = x by simp)
  exact identity_insecure gates (by simpa only [identity] using four_rounds_prp gates hG _ secure)

/-- The hypothesis of `NetworkEfficient` can be met. -/
theorem adding_key_efficient (r : ℕ) :
    Cryptography.Efficient fun n => Function.uncurry fun (k : Word n) (p : Fin r × Word n) => k + p.2 := by
  efficient

end QuantumLubyRackoff
