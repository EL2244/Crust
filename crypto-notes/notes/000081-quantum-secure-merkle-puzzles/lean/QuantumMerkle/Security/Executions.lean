import QuantumMerkle.Definitions.Protocols
import Shared.Probability.Basic

/-! # The execution of a protocol, and of independent copies of it -/

noncomputable section
namespace QuantumMerkle.Protocol
open Cryptography Shared.Quantum
variable {X M₁ Mem M₂ : Type} [Fintype X] {b t : ℕ} (P : Protocol X b M₁ Mem M₂)

/-- The oracle, Alice's message and memory, and Bob's message and key. -/
def execution : Law ((X → Str b) × (M₁ × Mem) × M₂ × Str b) :=
  (randomOracle X (Str b)).bind fun H => (P H).gen.bind fun alice => ((P H).encaps alice.1).map fun bob => (H, alice, bob)

theorem error_eq : P.error = P.execution.pr fun e => (P e.1).decaps e.2.1.2 e.2.2.1 ≠ some e.2.2.2 := rfl

theorem advantage_eq [DecidableEq X] (Eve) : P.advantage Eve = |P.execution.ex fun e =>
    (Eve (e.2.1.1, e.2.2.1) e.2.2.2).acceptance (standardOracle e.1) -
      (unif (Str b)).ex fun random => (Eve (e.2.1.1, e.2.2.1) random).acceptance (standardOracle e.1)| := by
  simp only [advantage, execution, KEM.session, Law.ex_bind, Law.ex_map]

theorem execution_copies : (P.copies t).execution = (P.execution.iid (Fin t)).map fun e =>
    (fun x => (e x.1).1 x.2, (fun j => (e j).2.1.1, fun j => (e j).2.1.2), fun j => (e j).2.2.1, ∑ j, (e j).2.2.2) := by
  refine Law.ext' fun φ => ?_
  simp only [execution, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi, Law.ex_bind, Law.ex_map]
  exact (ex_unif_equiv (Equiv.curry (Fin t) X (Str b)).symm _).symm

/-- The XORs agree if the keys agree in every copy. -/
theorem error_copies_le : (P.copies t).error ≤ t * P.error := by
  have union := (P.execution.iid (Fin t)).pr_exists_le_card_mul_const fun j =>
    (Law.pr_pi_apply (fun _ => P.execution) j fun e => (P e.1).decaps e.2.1.2 e.2.2.1 ≠ some e.2.2.2).le
  rw [Fintype.card_fin, ← error_eq] at union
  rw [error_eq, execution_copies, Law.pr_map]
  refine (Law.pr_mono _ fun e differ => not_forall.1 fun agree => differ ?_).trans union
  simp [copies, agree]

end QuantumMerkle.Protocol
