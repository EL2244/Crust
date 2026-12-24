import ThreeXors.PostQuantum.Assumptions
import ThreeXors.PostQuantum.ChosenCiphertexts
import ThreeXors.PostQuantum.ExtraGates
import ThreeXors.PostQuantum.Obfuscation

/-! # Proof of the quantum theorem (Section 30)

The classical reductions treat the attacker as a fixed function, and a quantum circuit has no coins that could be fixed.
So we fix its answers instead, and hand them to classical circuits as extra gates.

1. `ExtraGates` (Proposition 30.6): the classical proof works for attackers with any set G of extra gates.
2. `FixingAnswers` (Proposition 30.10) and `Assumptions`: some G distinguishes almost as well as quantum circuits do,
   and yet the assumption holds against G.
3. `Obfuscation` (Corollary 30.4) and `ChosenCiphertexts` (Proposition 30.12): each conclusion comes down to the
   indistinguishability of two distributions that small circuits sample, so it passes from G to quantum circuits.

The paper goes through abstract classes of adversaries (Theorem 30.3). Here we treat quantum circuits directly. -/

namespace ThreeXors.PostQuantum
open Cryptography Shared.Quantum

section
variable {G : GateSet} {Q : Set QGate} {advice : Advice} (hQ : IsUniversal Q) (simulates : Simulates G Q advice)
include hQ simulates

/-- The conclusions of the polynomial case pass from the gates G to quantum circuits. -/
theorem polynomial_conclusions : AgainstGates.Polynomial G → PolynomialConclusions Q advice
  | ⟨encryption, short⟩ => ⟨polynomial_encryption hQ simulates encryption, short_input_obfuscators simulates short⟩

/-- So do those of the subexponential case. -/
theorem subexponential_conclusions : AgainstGates.Subexponential G → SubexponentialConclusions Q advice
  | ⟨encryption, perfect, setup, plain⟩ => ⟨subexponential_encryption hQ simulates encryption,
    perfect_obfuscators simulates perfect, setup_obfuscator simulates setup, plain_obfuscator simulates plain⟩

end

/-- Corollary 30.4 and Proposition 30.12, from one-wayness. -/
theorem from_one_wayness : FromOneWayness := by
  intro Q advice hQ k P m balanced stretch η hη
  -- Choose gates that simulate quantum distinguishers, and against which the function is still one-way.
  obtain ⟨G, simulates, carries_over⟩ := one_wayness_carries_over advice hQ P stretch hη
  -- The classical proof gives schemes that are secure against these gates, and so against quantum circuits.
  exact carries_over.inBothCases ((against_extra_gates G).oneWayness k P m balanced stretch)
    (polynomial_conclusions hQ simulates) (subexponential_conclusions hQ simulates)

/-- The same from a local generator and a hard hint problem. The gates are chosen first, since the advantage 1/e may
depend on them. -/
theorem from_local_generators : FromLocalGenerators := by
  intro Q advice hQ k d hd
  obtain ⟨G, simulates, hints, generators⟩ := generators_carry_over advice hQ k d
  obtain ⟨e, he, with_gates⟩ := (against_extra_gates G).localGenerators k d hd
  exact ⟨2 * e, by omega, fun c => (generators c e he).bothGive hints (with_gates c)
    (polynomial_conclusions hQ simulates) (subexponential_conclusions hQ simulates)⟩

/-- The same from the pseudorandomness of Goldreich's function. -/
theorem from_pseudorandomness : FromPseudorandomness := by
  intro Q advice hQ k d hd
  obtain ⟨G, simulates, carries_over⟩ := pseudorandomness_carries_over advice hQ k d
  obtain ⟨e, he, with_gates⟩ := (against_extra_gates G).pseudorandomness k d hd
  exact ⟨2 * e, by omega, fun P => (carries_over P e he).inBothCases (with_gates P)
    (polynomial_conclusions hQ simulates) (subexponential_conclusions hQ simulates)⟩

end ThreeXors.PostQuantum
