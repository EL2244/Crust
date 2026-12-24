import PermutablePRP.Quantum.Tests
import Shared.Quantum.Interactive.Controlled

/-! # The output of a quantum attacker has a probability distribution -/

noncomputable section
namespace PermutablePRP.QuantumAttacker
open Complexity Cryptography Matrix Shared.Quantum Shared.Quantum.Interactive

variable {gates : Set QGate} {advice : Advice} {q m : ℕ} {R X : Type} [Bits R] [Bits X]
  (A : QuantumAttacker gates advice q R X m) (universal : Universal gates) (O : Str q → R) (x : X)

/-- The attacker ends by measuring its output qubits. -/
theorem prob_eq (y : Str m) :
    A.prob O x y = runSteps O A.steps (writeBits A.input x *ᵥ A.start) fun ψ => normSq (collapse A.output y ψ) := by
  simp only [prob, collapse, ← outcomeProb_eq_normSq, readBits_eq_iff]

include universal

theorem prob_nonneg (y : Str m) : 0 ≤ A.prob O x y :=
  (withinBranch_runSteps O universal.unitary A.steps (fun _ => ⟨outcomeProb_nonneg .., outcomeProb_le_normSq ..⟩) _).1

theorem sum_prob : ∑ y, A.prob O x y = 1 := by
  obtain ⟨I, _, φ, total, branches⟩ := exists_branches O universal.unitary A.steps (writeBits A.input x *ᵥ A.start)
  simp only [prob_eq, branches]
  rw [Finset.sum_comm]
  simp only [sum_normSq_collapse, total, normSq_writeBits]
  exact isState_of_allows A.allowed

/-- The distribution of the output. -/
def outputLaw : Law (Str m) := .ofMass (A.prob O x) (A.prob_nonneg universal O x) (A.sum_prob universal O x)

theorem mass_outputLaw (y : Str m) : (A.outputLaw universal O x).pr (· = y) = A.prob O x y := Law.mass_ofMass ..

theorem pr_outputLaw (E : Str m → Prop) [DecidablePred E] : (A.outputLaw universal O x).pr E =
    runSteps O A.steps (writeBits A.input x *ᵥ A.start) fun ψ =>
      measureBits A.output ψ fun y φ => if E y then normSq φ else 0 := by
  obtain ⟨I, _, φ, -, branches⟩ := exists_branches O universal.unitary A.steps (writeBits A.input x *ᵥ A.start)
  rw [Law.pr_eq, outputLaw, Law.ex_ofMass]
  simp only [prob_eq, branches, measureBits_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

omit universal in
/-- The test that accepts if its classical bit is 1, whatever its quantum state is. -/
theorem isControlledTest_bit {n : ℕ} :
    IsControlledTest gates (fun (b : F2) (ψ : Ket (Fin n → Bool)) => if b = 1 then normSq ψ else 0) 0 := by
  let _ : DecidableEq (Idx F2) := Classical.decEq _
  refine ⟨_, IsTest.qubit (ι := Idx F2 ⊕ Fin n) (.inl ()), fun b ψ => ?_⟩
  refine Eq.trans ?_ (outcomeProb_dependent (ket (toBools b)) (fun _ => ψ) _).symm
  rw [Finset.sum_eq_single (toBools b) (fun y _ ne => by simp [ket_of_ne ne]) (by simp)]
  by_cases h : b = 1 <;> simp [toBools, h, ket_apply, outcomeProb_true, outcomeProb_false]

end PermutablePRP.QuantumAttacker
