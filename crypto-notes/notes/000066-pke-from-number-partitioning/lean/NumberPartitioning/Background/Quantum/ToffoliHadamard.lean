import NumberPartitioning.Background.Calls
import NumberPartitioning.Background.Coefficients
import NumberPartitioning.Background.Quantum.ApproximatingGates
import NumberPartitioning.Background.Quantum.RealAmplitudes
import NumberPartitioning.Background.Quantum.Decoding
import NumberPartitioning.Background.Polynomial

/-!
# Toffoli and Hadamard gates suffice

A circuit with arbitrary gates on three qubits can be simulated, to within `2 ^ (-t)`, by one that has only NOT, CNOT,
Toffoli and Hadamard gates and is larger by a factor `poly(t)`. So it makes no difference to the paper's assumptions which of
these gate sets is meant. The amplitudes are made real, each gate is approximated, and the errors add up.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Complexity Cryptography Shared.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A whole circuit, gate by gate. -/
theorem approximable_circuit (t : ℕ) : ∀ C : QCircuit (gatesOn 3) ι,
    Approximable (realify C.op) (C.length * (2 ^ 52 * (t + 1))) (C.length * (2 ^ 25 / 2 ^ t))
  | [] => ⟨1, .one, by simp [realify_one]⟩
  | g :: C => by
    have gate := approximable_of_real (by simpa using Nat.lt_succ_of_le g.mem.1) (isUnitary_realify g.mem.2)
      (fun _ _ => ⟨_, rfl⟩) t
    rw [QCircuit.op_cons, realify_mul, PlacedGate.op, realify_onWires, List.length_cons, Nat.cast_succ,
      add_one_mul, add_one_mul]
    exact .mul (isUnitary_realify (QCircuit.isUnitary_op (invertibleGates_gatesOn 3).unitary C)) (approximable_circuit t C)
      (gate.onWires _)

/-- If a distribution gives at least the probabilities of a vector near `ψ`, it gives nearly those of `ψ`. -/
theorem outcomeProb_le_of_near {μ : Law ι} {φ ψ : Ket ι} {ε : ℝ} (state : IsState ψ) (near : ‖φ - ψ‖₂ ≤ ε)
    (likely : ∀ y, ‖φ y‖ ^ 2 ≤ μ.mass y) (E : ι → Prop) : outcomeProb ψ E ≤ μ.pr E + 2 * ε := by
  classical
  have dominated : outcomeProb φ E ≤ μ.pr E := by
    rw [outcomeProb_eq, ← Finset.sum_filter, Law.pr_eq_sum]
    exact Finset.sum_le_sum fun y _ => likely y
  have roots := (abs_le.1 ((abs_sqrt_outcomeProb_sub_le φ ψ E).trans near)).1
  have small : √(outcomeProb ψ E) ≤ 1 := Real.sqrt_le_one.2 (state.outcomeProb_le_one E)
  rw [← Real.sq_sqrt (outcomeProb_nonneg _ E)] at dominated ⊢
  have nonneg := Real.sqrt_nonneg (outcomeProb ψ E)
  generalize √(outcomeProb ψ E) = a, √(outcomeProb φ E) = b at *
  linarith [sq_nonneg (a - b), mul_le_mul_of_nonneg_left roots nonneg,
    mul_le_of_le_one_left ((norm₂_nonneg _).trans near) small]

/-- **Toffoli and Hadamard gates suffice,** for a circuit whose output is a list of signs. -/
theorem toffoli_hadamard_suffice : ∃ c : ℕ, ∀ (X : Type) [Bits X] (N s t : ℕ) (f : X → Law (Fin N → Coeff 1)),
    2 ≤ t → N ≤ s → s ≤ 2 ^ t → HasQuantumCirc f s →
    ∃ g, HasQCirc toffoliHadamard .classical g (s * t ^ c) ∧ ∀ x, Close (1 / 2 ^ t) (g x) (f x) := by
  apply Exists.intro
  intro X _ N s t f ht outputs short circuit
  let := Classical.decEq (Idx X)
  rcases Nat.eq_zero_or_pos N with empty | pos
  · have : IsEmpty (Fin N) := empty ▸ inferInstance
    exact ⟨_, (((IsProj.const 0).hasCirc (s := 0)).hasQCirc subset_rfl).mono
      (le_of_eq_of_le (by simp [empty]) (Nat.zero_le _)), fun x => .of_eq (Subsingleton.elim _ _) (by positivity)⟩
  obtain ⟨F, ⟨⟨a, C, out⟩, σ, size : C.length + a ≤ s, rfl, prob⟩, same⟩ := hasQCirc_iff.1 circuit
  obtain ⟨B, simulation, error⟩ := approximable_circuit (2 * t + 26) C
  obtain ⟨g, gates, likely⟩ := simulation.measure (X := X) (Function.Embedding.inl.trans .inl)
  refine ⟨_, (hasQCirc_decode (ι := Fin N) (Y := Coeff 1) gates (out.trans .inl)).mono ?_,
    fun x => (close_of_pr_le fun E => ?_).symm⟩
  · rw [show Fintype.card ((Idx X ⊕ Fin a) ⊕ Fin 1) - len X = a + 1 by simp [card_idx]; omega]
    polynomial [outputs, (Nat.le_add_right _ _).trans size, (Nat.le_add_left _ _).trans size]
  let start : Ket ((Idx X ⊕ Fin a) ⊕ Fin 1 → Bool) := ket (Sum.elim (Sum.elim (qubits x) fun _ => false) fun _ => false)
  have exact : (f x).pr E = outcomeProb (realify C.op *ᵥ start) fun z => E (decode ((z ∘ .inl) ∘ out)) := by
    rw [outcomeProb_realify C.op _ fun z => E (decode (z ∘ out)), ← inputState_zeros]
    refine Eq.trans ?_ (prob (toBools x) fun b => E (decode b))
    rw [same, Law.pr_map]
    exact Law.pr_congr _ fun y => iff_of_eq (congrArg E (decode_qubits y).symm)
  have near : ‖B *ᵥ start - realify C.op *ᵥ start‖₂ ≤ 1 / 2 ^ t / 2 := calc
    _ ≤ C.length * (2 ^ 25 / 2 ^ (2 * t + 26)) * ‖start‖₂ := sub_mulVec B _ start ▸ l2Norm_mulVec_le_of_opNorm_le error start
    _ ≤ 2 ^ t * (2 ^ 25 / 2 ^ (2 * t + 26)) := by
      rw [(isState_ket _).norm₂_eq, mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : C.length ≤ 2 ^ t)) (by positivity)
    _ = 1 / 2 ^ t / 2 := by field_simp; ring
  rw [exact, ← mul_div_cancel₀ (1 / 2 ^ t : ℝ) two_ne_zero]
  exact outcomeProb_le_of_near (μ := g x)
    ((isUnitary_realify (C.isUnitary_op (invertibleGates_gatesOn 3).unitary)).isState_mulVec (isState_ket _)) near
    (fun y => by simpa only [pad_trans, pad_inl, start, mulVec_ket] using likely x y) _

end NumberPartitioning
