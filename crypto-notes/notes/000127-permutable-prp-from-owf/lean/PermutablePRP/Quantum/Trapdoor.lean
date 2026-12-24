import PermutablePRP.Quantum.Attackers
import PermutablePRP.Trapdoor

/-!
# The trapdoor permutation against quantum attackers

Proposition 9.3 was proved for any attacker that forms one test together with its challenger. A quantum attacker does: the
challenger's circuits are made reversible, and the measurements of the queries are deferred.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Matrix Shared.Quantum Shared.Quantum.Interactive Trapdoor

variable {gates : Set QGate} {advice : Advice} (universal : Universal gates)

theorem Trapdoor.runs_quantum {q m : ℕ} {R X : Type} [Bits R] [Bits X] (A : QuantumAttacker gates advice q R X m) :
    Runs (.quantum universal advice) (A.outputLaw universal) A.size := by
  classical
  rintro V _ oracle input goal w room answers wires ⟨judge, circ, iff⟩
  simp only [QuantumAttacker.size, len_fun, len_F2, Fintype.card_fin] at room
  -- The game, from its last step to its first.
  have judged := QuantumAttacker.isControlledTest_bit.measure universal.contains A.output circ
  have played := judged.run universal.contains (cost := 14 * w) answers (by omega) A.steps
  obtain ⟨D, small, accepts⟩ :=
    (played.write universal.contains A.input (wires.hasCirc (s := 0))).exists_hasQCirc universal.unitary A.allowed
  refine ⟨D, small.mono ?_, funext fun v => ?_⟩
  · have : A.steps.length * (14 * w) ≤ 14 * w ^ 2 := (Nat.mul_le_mul_right _ (by omega : _ ≤ w)).trans_eq (by ring)
    have : w ≤ w ^ 2 := Nat.le_self_pow two_ne_zero w
    simp only [len_F2, Fintype.card_fin]
    omega
  · simp only [accepts, A.pr_outputLaw, iff]

theorem Trapdoor.postQuantumAdaptivelyOneWay {L : Level} [L.IsStandard] {p : ℕ → ℕ}
    {F : ∀ n, TrapdoorPermutation n (Str (p n)) (Str n)} (h : L fun n => OneWayAgainst (.quantum universal advice) (F n)) :
    L fun n => PostQuantumAdaptivelyOneWay gates advice (F n) := by
  refine Level.imp h (by monotonic) (.of_forall fun n S ε h A size => ?_)
  simp only [← A.mass_outputLaw universal]
  exact h _ (Runs.mono (runs_quantum universal A) size)

/-- Against quantum attackers too, obfuscation, a generator and a permutable PRP give a trapdoor permutation. -/
theorem PostQuantumPermutablePRPExists.trapdoorPermutationExists {L : Level} [L.IsStandard]
    (cipher : PostQuantumPermutablePRPExists gates advice L) (obfuscation : PostQuantumPerfectObfuscationExists gates advice L)
    {G : ∀ n, Str n → Str n × Str n} (hG : Efficient G) (generator : L fun n => (Tests.quantum universal advice).FooledBy (G n)) :
    PostQuantumTrapdoorPermutationExists gates advice L := by
  obtain ⟨P, hP, correct, hides⟩ := cipher
  simp only [← Tests.quantum_indist (universal := universal)] at hides
  obtain ⟨p, F, efficient, correct, oneWay⟩ := exists_oneWayAgainst (.quantum universal advice) (L := L)
    hG generator hP correct (swapsHidden_of_permutable hides)
    (by simp only [ObfuscationAgainst, Tests.quantum_indist]; exact obfuscation)
  exact ⟨p, id, F, efficient, correct, postQuantumAdaptivelyOneWay universal oneWay⟩

end PermutablePRP
