import QuantumLubyRackoff.Corollaries
import QuantumLubyRackoff.Pseudorandom.Reduction
import QuantumLubyRackoff.Pseudorandom.Efficient
import QuantumLubyRackoff.Pseudorandom.Keys
import QuantumLubyRackoff.Pseudorandom.Multiplication
import Shared.Cryptography.Spaces

/-! # Pseudorandom round functions (Corollary 13.1)

An attacker against the network becomes an attacker against `F` by computing the network itself. If `F` is uniform, then by
Theorems 1.2 and 1.3 it accepts about as often as with a uniform permutation. So the rest of its advantage tells `F` from a
uniform function.

The steps are in the folder `Pseudorandom`:
1. `Circuits`: a circuit is a query algorithm, so the theorems apply to it.
2. `Reversible`, `Substitution`: a small classical circuit can take the place of an oracle.
3. `Rounds`: such a circuit answers a query to the network with 9 or 7 calls to `F` and O(n) gates.
4. `Reduction`: the triangle inequality, and the passage to attackers of polynomial size.

`Efficient` shows that the network itself takes polynomial time. `Keys` treats the two other ways to key the rounds, with the
general tools of `Classical` and `Hybrids`, and `Multiplication` puts field multiplications in the outer rounds. `Simon`
breaks one round fewer with circuits of polynomial size, and `Examples` tests the definitions. -/

namespace QuantumLubyRackoff
open Function Shared.Quantum Reduction
open Complexity (len)

/-- **Corollary 13.1**, for five rounds. -/
theorem five_round_reduction : FiveRoundReduction := by
  refine ⟨11 * (4 * len (Fin 5) + 21), fun gates hG n pos D => ?_⟩
  have secure := five_or_more_rounds n 5 le_rfl
  rw [← keyedNetwork_unif] at secure
  obtain ⟨D', few, small, breaks⟩ := (answers_bothWays (G := Word n) hG).reduction hG toBools_bool_prod_surjective secure D
  refine ⟨D', few, small.length.trans ?_, small.ancillas.trans ?_, breaks⟩ <;>
    linarith [Nat.mul_le_mul_right D.circuit.queries (stepSize_le (Fin 5) pos)]

/-- **Corollary 13.1**, for four rounds. -/
theorem four_round_reduction : FourRoundReduction := by
  refine ⟨9 * (4 * len (Fin 4) + 21), fun gates hG n pos D => ?_⟩
  have secure := four_rounds n
  rw [← keyedNetwork_unif] at secure
  obtain ⟨D', few, small, breaks⟩ := (answers_forward (G := Word n) hG 3).reduction hG toBools_surjective secure D
  refine ⟨D', few, small.length.trans ?_, small.ancillas.trans ?_, breaks⟩ <;>
    linarith [Nat.mul_le_mul_right D.circuit.queries (stepSize_le (Fin 4) pos)]

theorem five_rounds_strong_prp : FiveRoundsStrongPRP := fun gates hG F secure => by
  obtain ⟨c, reduction⟩ := five_round_reduction
  refine secure_of_reduction secure (2 * c) fun n pos D => ?_
  obtain ⟨D', -, length, qubits, breaks⟩ := reduction gates hG n pos D
  exact ⟨D', by linarith [breaks (F n), fiveRoundBound_le n D.circuit.queries],
    by unfold OracleCircuitAlgorithm.size; linarith⟩

theorem four_rounds_prp : FourRoundsPRP := fun gates hG F secure => by
  obtain ⟨c, reduction⟩ := four_round_reduction
  refine secure_of_reduction secure (2 * c) fun n pos D => ?_
  obtain ⟨D', -, length, qubits, breaks⟩ := reduction gates hG n pos D
  exact ⟨D', by linarith [breaks (F n), fourRoundBound_le n D.circuit.queries],
    by unfold OracleCircuitAlgorithm.size; linarith⟩

/-- The remark after Corollary 13.1: three pseudorandom rounds between two multiplications by secret field elements. -/
theorem multiplications_strong_prp {gates : Set QGate} (hG : IsGateSet gates) {F : ∀ n, Law (Fin 3 × Word n → Word n)}
    (secure : QuantumSecure gates fun n => prfAdvantage (F n)) :
    QuantumSecure gates fun n => strongPrpAdvantage <| ((secretMultiplier n).prod (secretMultiplier n)).bind fun (h, h') =>
      (F n).map fun f => feistel ![h, f.curry 0, f.curry 1, f.curry 2, h'] :=
  universal_outer_rounds gates hG _ secretMultiplier_qualifies.1 secretMultiplier_qualifies.2 F secure

end QuantumLubyRackoff
