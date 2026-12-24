import WorstCaseEquivalence.Scheme.Attackers
import Shared.Quantum.Interactive.Controlled

/-!
# A quantum attacker gives a quantum test (Remark 10.2)

The attacker is run once, on classical inputs. The measurement of its messages is deferred, so the attacker and its challenger
form one circuit.
-/

noncomputable section
namespace WorstCaseEquivalence.QuantumAttacker
open Complexity Cryptography Filter Matrix Scheme Shared Shared.Quantum Interactive

variable {gates : Set QGate} {n : ℕ} (A : QuantumAttacker gates n)

/-- The state after the first stage, in the branch where the messages are `μ`. -/
def afterChoosing (pk : PublicKey n) (μ : F2 × Fin n → F2) : Ket (Fin A.qubits → Bool) :=
  collapse A.messages μ (A.choose.op *ᵥ (writeBits A.key pk *ᵥ A.start))

/-- The probability that the branch `ψ` occurs, and that the ciphertext `c` then leads to the guess `b`. -/
def guesses (b : Bool) (c : Ciphertext n) (ψ : Ket (Fin A.qubits → Bool)) : ℝ :=
  outcomeProb (A.guess.op *ᵥ (writeBits A.challenge c *ᵥ ψ)) fun z => z A.output = b

theorem success_eq (E : Algorithms n) : A.success E = E.gen.ex fun keys => (unif F2).ex fun b =>
    ∑ μ, (E.enc keys.1 fun i => μ (b, i)).ex fun c => A.guesses (decide (b = 1)) c (A.afterChoosing keys.1 μ) := by
  simp only [success, measureBits_eq, guesses, afterChoosing]

variable (unitary : UnitaryGates gates) (start : IsState A.start)

include unitary in
theorem guesses_false (c ψ) : A.guesses false c ψ = normSq ψ - A.guesses true c ψ := by
  rw [← normSq_writeBits A.challenge c, ← (A.guess.isUnitary_op unitary).normSq_mulVec, guesses, guesses,
    ← outcomeProb_add_not _ fun z => z A.output = true]
  simp

include unitary in
theorem guesses_mem (b c ψ) : A.guesses b c ψ ∈ Set.Icc 0 (normSq ψ) := by
  have nonneg (b) : 0 ≤ A.guesses b c ψ := outcomeProb_nonneg ..
  exact ⟨nonneg b, by cases b <;> linarith [nonneg true, nonneg false, A.guesses_false unitary c ψ]⟩

include unitary start in
theorem sum_normSq_afterChoosing (pk) : ∑ μ, normSq (A.afterChoosing pk μ) = 1 := by
  simp only [afterChoosing, sum_normSq_collapse, (A.choose.isUnitary_op unitary).normSq_mulVec, normSq_writeBits]
  exact start

def behavior : Behavior n where
  guessesOne pk reply := ∑ μ, A.guesses true (reply fun b i => μ (b, i)) (A.afterChoosing pk μ)
  isProbability pk _ := by
    rw [← A.sum_normSq_afterChoosing unitary start pk]
    exact ⟨Finset.sum_nonneg fun _ _ => (A.guesses_mem unitary ..).1, Finset.sum_le_sum fun _ _ => (A.guesses_mem unitary ..).2⟩
  asksOnce pk := by
    refine ⟨fun μ c => A.guesses true c (A.afterChoosing pk fun p => μ p.1 p.2), fun reply => ?_⟩
    exact Fintype.sum_equiv (.curry ..) _ _ fun _ => rfl

theorem success_behavior : (A.behavior unitary start).success = A.success (scheme n) := by
  rw [success_eq]
  refine Law.ex_congr _ fun ⟨pk, _⟩ => ?_
  trans (unif F2).ex fun b => (blank pk).ex fun x =>
    ∑ μ, A.guesses (decide (b = 1)) (fillIn x fun i => μ (b, i)) (A.afterChoosing pk μ)
  · unfold Behavior.wins
    simp only [behavior, ex_unif_F2, zero_ne_one, decide_false, decide_true, A.guesses_false unitary, Finset.sum_sub_distrib,
      A.sum_normSq_afterChoosing unitary start, Law.ex_div_const, Law.ex_add]
  · simp only [enc_eq, Law.ex_map, Law.ex_sum]

private theorem isControlledTest_circuit {X : Type} [Bits X] {q s : ℕ} {F : X → Ket (Fin q → Bool) → ℝ}
    (h : IsControlledTest gates F s) (C : QCircuit gates (Fin q)) :
    IsControlledTest gates (fun x ψ => F x (C.op *ᵥ ψ)) (s + C.length) := by
  induction C with
  | nil => simpa [QCircuit.op] using h
  | cons g C ih => simpa only [QCircuit.op, mulVec_mulVec, List.length_cons, add_assoc] using ih.gate g

/-- **Lemma 6.3 for quantum circuits.** -/
theorem exists_test : ∃ extra : ℕ → ℕ, PolyBounded extra ∧ ∀ᶠ n in atTop, ∀ gates advice (universal : toffoliHadamard ⊆ gates),
    UnitaryGates gates → ∀ (A : QuantumAttacker gates n) S, A.size ≤ S → advice.Allows A.start →
      ∃ T : Test n, Separates T A.advantage ∧ (quantumCircuits universal advice).Has T (3 * S + extra n) := by
  obtain ⟨cost, _, reply⟩ := exists_reply_circuit
  obtain ⟨extra, _, test⟩ := exists_test_circuit
  have := polyBounded_len Ciphertext
  refine ⟨fun n => 9 * cost n + 4 * n + 2 * len (Ciphertext n) + extra n, by fun_prop,
    test.mono fun n test gates advice universal unitary A S small allowed => ?_⟩
  -- The attack, from its last step to its first.
  have output := (IsTest.qubit (G := gates) A.output).controlled (X := Ciphertext n)
  have guess := (isControlledTest_circuit output A.guess).write universal A.challenge (IsProj.id.hasCirc (s := 0))
  have messages := guess.measure universal A.messages
    ((reply n).comp_proj (f := fun p : Deal n × (F2 × Fin n → F2) => (p.1, fun b i => p.2 (b, i))) (by fun_prop))
  have choose := (isControlledTest_circuit messages A.choose).write universal A.key (IsProj.id.fst.hasCirc (s := 0))
  obtain ⟨play, circuit, plays⟩ := choose.exists_hasQCirc unitary allowed
  rw [advantage, ← A.success_behavior unitary (isState_of_allows allowed), ← add_assoc]
  refine test (quantumCircuits universal advice) _ play _ (fun _ _ _ => (plays _).trans (measureBits_eq ..)) (circuit.mono ?_)
  rw [size] at small
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  omega

end WorstCaseEquivalence.QuantumAttacker
