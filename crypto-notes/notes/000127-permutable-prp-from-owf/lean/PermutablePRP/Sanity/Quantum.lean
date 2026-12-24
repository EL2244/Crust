import PermutablePRP.Quantum.Attackers
import Shared.Probability.Birthday
import Shared.Quantum.Interactive.Eavesdropper

/-!
# Checks on the quantum definitions

The usual sets of gates are universal. The attackers of `QuantumAttacker` include all quantum circuits of the shared library, and
they do see the answers of their oracle. So the identity is neither one-way nor pseudorandom. (That the numbers `A.prob O x y`
form a probability distribution is `prob_nonneg` and `sum_prob`, in `Quantum/Attackers.lean`.)
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Function Matrix Shared.Quantum Shared.Quantum.Interactive

theorem universal_standardGates : Universal standardGates :=
  ⟨invertibleGates_standardGates.unitary, toffoliHadamard_subset_standardGates⟩

theorem universal_gatesOn_three : Universal (gatesOn 3) := ⟨fun _ h => h.2, toffoliHadamard_subset_gatesOn⟩

/-- A Hadamard gate on one qubit. -/
def placedHadamard : PlacedGate standardGates (Fin 1) :=
  ⟨.hadamard, toffoliHadamard_subset_standardGates (by simp [toffoliHadamard]), .refl _⟩

variable {gates : Set QGate} {advice : Advice} {m n S : ℕ} {X PK SK : Type} [Bits X] [Bits PK] {ε : ℝ}

/-- Every quantum circuit, with its advice, is an attacker that ignores its oracle. -/
theorem QuantumAttacker.exists_of_circuit (q : ℕ) (R : Type) [Bits R] {f : X → Law (Str m)} (h : HasQCirc gates advice f S) :
    ∃ A : QuantumAttacker gates advice q R X m, A.size ≤ S + len X ∧ ∀ O x y, A.prob O x y = (f x).pr (· = y) := by
  let _ : DecidableEq (Idx X) := Classical.decEq _
  obtain ⟨g, ⟨⟨a, C, output⟩, σ, small, allowed, computes⟩, agrees⟩ := h
  have e : Idx X ⊕ Fin a ≃ Fin (len X + a) := Fintype.equivFinOfCardEq (by simp [card_idx])
  refine ⟨⟨len X + a, fun z => inputState (fun _ => false) σ (z ∘ e), ?_, Embedding.inl.trans e.toEmbedding,
    (C.relabel e.toEmbedding).map .gate, fun j => e (output ⟨j, ()⟩)⟩, ?_, fun O x y => ?_⟩
  · cases advice
    · obtain rfl : σ = zeros := allowed
      exact funext fun z => (congrFun sideBySide_zeros _).trans (zeros_comp_equiv e z)
    · exact (normSq_comp_equiv _ (renameBits e)).trans ((isState_ket _).sideBySide allowed)
  · simp only [CircuitAlgorithm.size] at small
    simp only [size, List.length_map, QCircuit.length_relabel]
    omega
  have written : writeBits (Embedding.inl.trans e.toEmbedding) x *ᵥ (fun z => inputState (fun _ => false) σ (z ∘ e)) =
      fun z => inputState (toBools x) σ (z ∘ e) := by
    simp only [writeBits_eq_onWires, ← onWires_onWires, onWires_equiv_mulVec, inputState_eq, onWires_inl_sideBySide,
      basisMap_mulVec_ket, Bool.false_xor]
  refine (runSteps_gates _ (C.relabel e.toEmbedding) _ _).trans ?_
  dsimp only
  rw [written, QCircuit.op_relabel, onWires_equiv_mulVec]
  have renamed := outcomeProb_comp_equiv (C.op *ᵥ inputState (toBools x) σ)
    (fun z => ∀ j : Fin m, z (output ⟨j, ()⟩) = decide (y j = 1)) (renameBits e)
  have measured := computes (toBools x) fun v => ∀ j : Fin m, v ⟨j, ()⟩ = decide (y j = 1)
  rw [agrees, Law.pr_map] at measured
  refine renamed.trans (measured.symm.trans ?_)
  exact Law.pr_congr _ fun y' => (forall_congr' fun j =>
    (by decide : ∀ u v : F2, decide (u = 1) = decide (v = 1) ↔ u = v) (y' j) (y j)).trans funext_iff.symm

/-- An attacker can toss fair coins, although it may have to start with all qubits in |0⟩. -/
theorem QuantumAttacker.exists_tossing (universal : Universal gates) (q : ℕ) (R : Type) [Bits R] :
    ∃ A : QuantumAttacker gates advice q R Unit m, A.size ≤ 2 * m ∧ ∀ O y, A.prob O () y = 1 / 2 ^ m := by
  obtain ⟨A, small, same⟩ := exists_of_circuit q R (hasQCirc_coins (X := Unit) (advice := advice) universal.contains m)
  exact ⟨A, by simpa using small, fun O y => by rw [same, pr_unif_eq]; simp⟩

/-- An attacker can ask one question and report a bit of the answer. -/
theorem QuantumAttacker.exists_asking (q : ℕ) {r : ℕ} (j : Fin r) :
    ∃ A : QuantumAttacker gates advice q (Str r) Unit 1, A.size = r + 1 ∧ ∀ O, A.prob O () 1 = if O 0 j = 1 then 1 else 0 := by
  let nowhere : Idx Unit ↪ Fin r := ⟨Empty.elim, fun i => Empty.elim i⟩
  let everywhere : Idx (Str r) ↪ Fin r := ⟨Sigma.fst, by rintro ⟨i, ⟨⟩⟩ ⟨_, ⟨⟩⟩ ⟨⟩; rfl⟩
  refine ⟨⟨r, zeros, Advice.allows_iff.2 Advice.permits_zeros, nowhere, [.query (fun _ => j) everywhere], fun _ => j⟩, rfl,
    fun O => ?_⟩
  have blank : writeBits nowhere () *ᵥ zeros = ket fun _ => false := by
    rw [writeBits_eq, zeros, basisMap_mulVec_ket]
    exact congrArg ket (funext fun i => by rw [placeBits_of_notMem nowhere () fun ⟨i, _⟩ => Empty.elim i]; rfl)
  have answer : placeBits everywhere (O 0) j = decide (O 0 j = 1) := placeBits_apply everywhere (O 0) ⟨j, ()⟩
  simp only [prob, runSteps, blank]
  rw [measureBits_of_certain (x := 0) (fun z hz => ?_) fun _ => by simp [outcomeProb]]
  · rw [writeBits_eq, basisMap_mulVec_ket, outcomeProb_ket]
    simp [answer]
  · obtain rfl : z = fun _ => false := by_contra fun ne => hz (ket_of_ne ne)
    rfl

/-- Adaptive one-wayness includes plain one-wayness against the quantum circuits of the shared library. -/
theorem PostQuantumAdaptivelyOneWay.oneWay {T : TrapdoorPermutation n PK SK}
    (h : PostQuantumAdaptivelyOneWay gates advice T (S + (len PK + n)) ε) {f : PK × Str n → Law (Str n)}
    (hf : HasQCirc gates advice f S) :
    (T.gen.ex fun k => (unif (Str n)).ex fun y => (f (k.1, y)).pr (· = T.invert k.2 y)) ≤ ε := by
  obtain ⟨A, small, same⟩ := QuantumAttacker.exists_of_circuit n (Option (Str n)) hf
  simpa only [same] using h A (by simpa using small)

/-- The identity is not one-way. -/
theorem not_postQuantumAdaptivelyOneWay_identity {T : TrapdoorPermutation n PK SK} (identity : ∀ sk y, T.invert sk y = y)
    (hε : ε < 1) : ¬PostQuantumAdaptivelyOneWay gates advice T (len PK + n) ε := fun h => by
  have := PostQuantumAdaptivelyOneWay.oneWay (S := 0) (by rwa [Nat.zero_add]) (hasQCirc_id (G := gates) (advice := advice)).snd
    (T := T) (ε := ε)
  simp [identity, Law.pr_pure] at this
  linarith

/-- The identity is not a strong PRP. -/
theorem not_postQuantumStrongPRP_identity (hε : ε < 1 / 2) :
    ¬PostQuantumStrongPRP gates advice (fun _ : Str n => (1 : Perm (Fin 2))) 2 ε := fun h => by
  have width : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 one_lt_two
  obtain ⟨A, size, reports⟩ := QuantumAttacker.exists_asking (gates := gates) (advice := advice) (Nat.clog 2 2 + 1)
    (⟨0, by omega⟩ : Fin (Nat.clog 2 2))
  have accepts (π : Perm (Fin 2)) : A.prob (cipherOracle π) () 1 = if π 1 = 0 then 1 else 0 := by
    have answer : cipherOracle π 0 = bin _ (π.symm 0).val := by simp [cipherOracle, num, Fin.tail, Cryptography.bothWays]
    have digit : ∀ x : Fin 2, binDigit x.val 0 = 1 ↔ x = 1 := by decide
    rw [reports, answer]
    exact if_congr ((digit _).trans (π.symm_apply_eq.trans eq_comm)) rfl rfl
  have ideal : (law fun π : Perm (Fin 2) => π 1).pr (· = 0) = 1 / 2 := by rw [law_perm_apply, pr_unif_eq]; simp
  have bound := (abs_le.1 (h A (by omega))).1
  rw [Law.pr_eq, ex_law] at ideal
  simp only [accepts, ex_law, ideal] at bound
  norm_num at bound
  linarith

end PermutablePRP
