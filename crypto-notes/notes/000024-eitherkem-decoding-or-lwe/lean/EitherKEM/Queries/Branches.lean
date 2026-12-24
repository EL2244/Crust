import ShannonKEM.Quantum.Programs.Basic
/-!
# What one instruction does

An instruction splits a run into branches, one for each outcome of its measurements. This uniform description lets the
proofs about queries treat all instructions alike. States are not normalized, so a restart keeps the length of the
state.
-/
noncomputable section
namespace EitherKEM.Punctured
open Classical ShannonKEM.KEM Shared.Quantum
open ShannonKEM (Bits)
variable {I : QuantumInterface} {W Q : Type}

/-- The number of qubits that an instruction measures. -/
def measured : Instruction I W Q → ℕ
  | .measure n .. => n
  | _ => 0

/-- An instruction that measures nothing has a single outcome. -/
abbrev Outcome (i : Instruction I W Q) : Type := Bits (Fin (measured i))

theorem sum_one_outcome (r : ℝ) : ∑ _x : Bits (Fin 0), r = r := by simp

/-- The classical state in one branch. -/
def nextState (O : I.Oracles) (s : State W) : (i : Instruction I W Q) → Outcome i → State W
  | .classical step, _ => step.run O s
  | .measure _ _ outcomes, x => s.write outcomes x
  | _, _ => s

variable [Fintype Q] [DecidableEq Q]

/-- The quantum state in one branch. -/
def nextKet (O : I.Oracles) (s : State W) (ψ : Ket (Bits Q)) : (i : Instruction I W Q) → Outcome i → Ket (Bits Q)
  | .classical _, _ => ψ
  | .gates layer _, _ => applyGates s.wires layer ψ
  | .queries _ registers, _ => applyQueries (O I.hash) registers ψ
  | .measure _ qubits _, x => collapse qubits x ψ
  | .rename w a b, _ => applyRename (s.wires w) a b ψ
  | .restart, _ => ((‖ψ‖₂ : ℝ) : ℂ) • zeroState

variable (O : I.Oracles) (s : State W) (φ ψ : Ket (Bits Q)) (i : Instruction I W Q)

theorem norm_length_sq : ‖((‖ψ‖₂ : ℝ) : ℂ)‖ ^ 2 = normSq ψ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm₂_sq]

/-- After a restart, the length of the state is only a factor. -/
theorem mean_restarted (f : State W → ℝ) (l : List (Instruction I W Q)) :
    mean O f l s (((‖ψ‖₂ : ℝ) : ℂ) • zeroState) = normSq ψ * mean O f l s zeroState := by
  rw [mean_smul, norm_length_sq]

theorem mean_cons (f : State W → ℝ) (l : List (Instruction I W Q)) :
    mean O f (i :: l) s ψ = ∑ x, mean O f l (nextState O s i x) (nextKet O s ψ i x) := by
  cases i with
  | measure => rfl
  | restart => exact ((sum_one_outcome _).trans (mean_restarted O s ψ f l)).symm
  | _ => exact (sum_one_outcome _).symm

/-- The probabilities of the branches add up. -/
theorem sum_normSq_nextKet : ∑ x, normSq (nextKet O s ψ i x) = normSq ψ := by
  simpa only [mean_const, mul_one] using (mean_cons O s ψ i (fun _ => 1) []).symm

theorem nextKet_zero (x : Outcome i) : nextKet O s 0 i x = 0 :=
  normSq_eq_zero.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1
    ((sum_normSq_nextKet O s 0 i).trans normSq_zero) x (Finset.mem_univ x)

/-- No instruction moves two states apart. -/
theorem sum_normSq_nextKet_sub_le : ∑ x, normSq (nextKet O s φ i x - nextKet O s ψ i x) ≤ normSq (φ - ψ) := by
  have unitary {U : Ket (Bits Q) → Ket (Bits Q)} (h : ActsUnitarily U) :
      ∑ _x : Bits (Fin 0), normSq (U φ - U ψ) ≤ normSq (φ - ψ) := by
    rw [sum_one_outcome, ← h.map_sub, h.normSq_eq]
  cases i with
  | classical => exact (unitary ActsUnitarily.id :)
  | gates layer => exact (unitary (actsUnitarily_applyGates s.wires layer) :)
  | queries _ registers => exact (unitary (actsUnitarily_applyQueries (O I.hash) registers) :)
  | rename w a b => exact (unitary (actsUnitarily_applyRename (s.wires w) a b) :)
  | measure n qubits =>
    exact (Finset.sum_congr rfl fun x _ => congrArg normSq (collapse_sub qubits x φ ψ).symm).trans_le
      (sum_normSq_collapse qubits _).le
  | restart =>
    refine (sum_one_outcome
      (normSq (((‖φ‖₂ : ℝ) : ℂ) • zeroState - ((‖ψ‖₂ : ℝ) : ℂ) • (zeroState : Ket (Bits Q))))).trans_le ?_
    rw [← sub_smul, normSq_smul, normSq_zeroState, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← norm₂_sq]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm₂_sub_le φ ψ) 2

end EitherKEM.Punctured
