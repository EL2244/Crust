import LossyFunctions.OneShot.HardProblem
import Shared.Quantum.Circuits.Indist
import Shared.Quantum.Circuits.Uniform
import Shared.Quantum.Circuits.Universal

/-!
# The definitions about quantum attackers are not empty
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Matrix Shared.Quantum

/-- The usual gates, with either kind of advice. -/
def QuantumModel.standard (advice : Advice) : QuantumModel :=
  ⟨standardGates, isGateSet_standardGates.isUnitary, toffoliHadamard_subset_standardGates, advice⟩

/-- A problem that is hard for quantum circuits is hard for Boolean ones. -/
theorem QuantumModel.HardInWorstCase.classical {M : QuantumModel} {α : Type} [Coded α] {A : PromiseProblem α}
    (h : M.HardInWorstCase A) : LossyFunctions.HardInWorstCase A := by
  intro c
  filter_upwards [h (c + 1), eventually_ge_atTop 11] with s h large D hD
  have size : 9 * s ^ c + 2 * len Bool ≤ s ^ (c + 1) := by
    have := Nat.one_le_pow c s (by omega)
    have := Nat.mul_le_mul_left (s ^ c) large
    rw [pow_succ, len_bool]
    omega
  obtain ⟨a, short, errs⟩ := h _ ((hD.hasQCirc M.universal).mono size)
  refine ⟨a, short, fun right => ?_⟩
  classical
  rw [Law.pr_pure, ite_eq_left right] at errs
  norm_num at errs

theorem isUnitary_code (q : ℕ) (code : QuantumCode) : IsUnitary (codeOp numberedGate q code) :=
  isUnitary_codeOp (fun g => isGateSet_standardGates.isUnitary _ (numberedGate_mem g)) code

theorem outcomeProb_code_le {q : ℕ} (code : QuantumCode) (ψ : Ket (Fin q → Bool)) (E : (Fin q → Bool) → Prop) :
    outcomeProb (codeOp numberedGate q code *ᵥ ψ) E ≤ normSq ψ :=
  (outcomeProb_le_normSq _ _).trans_eq (IsIsometry.normSq_mulVec (isUnitary_code q code) ψ)

/-- Measuring the public key splits the state into parts whose weights add up to one. -/
theorem sum_normSq_secret {q m : ℕ} (code : QuantumCode) :
    ∑ key : Str m, normSq (proj (firstBits m · = key) *ᵥ codeOp numberedGate q code *ᵥ zeros) = 1 := by
  simp only [← outcomeProb_eq_normSq, sum_outcomeProb, IsIsometry.normSq_mulVec (isUnitary_code q code)]
  simp [zeros]

/-- The probability of acceptance is a probability. -/
theorem OneShotScheme.acceptance_le_one {l : ℕ} (E : OneShotScheme l) (reference message) :
    E.acceptance reference message ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => outcomeProb_code_le _ _ _).trans_eq (sum_normSq_secret (E.generate reference))

/-- In a correct scheme, one key has valid signatures of any two messages. So forgeries exist, and security says that
they are hard to find. -/
theorem OneShotScheme.exists_forgery {l : ℕ} (E : OneShotScheme l) {reference m m'} (h : E.acceptance reference m = 1)
    (h' : E.acceptance reference m' = 1) :
    ∃ key s s', E.verify (reference, key, m, s) ∧ E.verify (reference, key, m', s') := by
  by_contra none
  suffices E.acceptance reference m + E.acceptance reference m' ≤ 1 by linarith
  rw [acceptance, acceptance, ← Finset.sum_add_distrib, ← sum_normSq_secret (q := E.qubits reference) (m := E.keyLength)
    (E.generate reference)]
  refine Finset.sum_le_sum fun key _ => ?_
  have : (∀ s, ¬ E.verify (reference, key, m, s)) ∨ ∀ s, ¬ E.verify (reference, key, m', s) := by grind
  rcases this with never | never <;>
    simpa only [eq_false (never _), outcomeProb_false, zero_add, add_zero] using outcomeProb_code_le _ _ _

/-- A scheme is broken if a classical algorithm can make a key and sign two messages. -/
theorem OneShotScheme.SignsOnlyOnce.classical {l S : ℕ} {E : OneShotScheme l} {M : QuantumModel} {ε : ℝ}
    {A : Str E.referenceLength → Law (Str E.keyLength × E.Signed × E.Signed)} (circuit : HasRandomCirc A S)
    (signs : ∀ reference key first second, (key, first, second) ∈ (A reference).support →
      first.1 ≠ second.1 ∧ E.verify (reference, key, first) ∧ E.verify (reference, key, second))
    (h : E.SignsOnlyOnce M (13 * S + 4 * E.referenceLength + 2 * (E.keyLength + 2 * (l + E.signatureLength))) ε) :
    1 ≤ ε :=
  (Law.const_le_ex _ fun reference => (Law.pr_eq_one_iff.2 fun f => signs reference f.1 f.2.1 f.2.2).ge).trans
    (h A ((circuit.hasQCirc M.universal).mono (by simp; omega)))

/-- Security against circuits over the standard gates covers the attackers of Shmueli and Zhandry's definition, which run
in quantum polynomial time. -/
theorem IsOneShotSignature.secure_against_qpt {l : ℕ → ℕ} {E : ∀ n, OneShotScheme (l n)} {M : QuantumModel}
    (h : IsOneShotSignature E M) (hl : PolyTime l) (standard : standardGates ⊆ M.gates)
    {A : ∀ n, Str (E n).referenceLength → Law (Str (E n).keyLength × (E n).Signed × (E n).Signed)} (hA : QPT A) :
    Negligible fun n => (E n).setup.ex fun reference => (A n reference).pr fun (key, first, second) =>
      first.1 ≠ second.1 ∧ (E n).verify (reference, key, first) ∧ (E n).verify (reference, key, second) := by
  have reference := h.setup.length
  have key : PTime enc fun n => (E n).keyLength := h.lengths.ptime.fst
  have signature : PTime enc fun n => (E n).signatureLength := h.lengths.ptime.snd
  have message := hl.ptime
  obtain ⟨c, runs⟩ := hA.hasQCirc
  refine negligible_def.2 fun d => ?_
  filter_upwards [h.secure (c + 1 + d), eventually_ge_atTop (c + 2)] with n secure large
  have size : poly c n ≤ n ^ (c + 1 + d) := by
    have := Nat.one_le_pow c n (by omega)
    have := Nat.mul_le_mul_left (n ^ c) large
    exact le_trans (by rw [poly, pow_succ]; nlinarith) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right (c + 1) d))
  rw [abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)]
  refine (secure _ (((runs n).of_subset standard).of_classical.mono size)).trans ?_
  exact_mod_cast one_div_natCast_le (Nat.pow_pos (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))

/-- The scheme that accepts everything. -/
def OneShotScheme.accepting (l : ℕ) : OneShotScheme l := ⟨0, 0, 0, .pure 0, fun _ => 0, fun _ => [], fun _ => [], fun _ => true⟩

/-- It is correct. -/
theorem OneShotScheme.acceptance_accepting {l : ℕ} (reference message) :
    (accepting l).acceptance reference message = 1 := by
  refine .trans (Finset.sum_congr rfl fun key _ => ?_) (sum_normSq_secret (q := 0) (m := 0) [])
  exact ((outcomeProb_congr _ fun _ _ => iff_true_intro rfl).trans (outcomeProb_true _)).trans
    (IsIsometry.normSq_mulVec (isUnitary_code 0 []) _)

/-- It is not secure, as soon as there are two messages. -/
theorem OneShotScheme.not_signsOnlyOnce_accepting {l : ℕ} (M : QuantumModel) {ε : ℝ}
    (h : (accepting (l + 1)).SignsOnlyOnce M (4 * (l + 1)) ε) : 1 ≤ ε := by
  refine SignsOnlyOnce.classical (S := 0) (E := accepting (l + 1)) (M := M) (A := fun _ => .pure (0, (0, 0), 1, 0))
    ⟨0, le_rfl, fun _ => (0, (0, 0), 1, 0), (IsProj.const _).hasCirc, fun _ => (law_const _).symm⟩ ?_
    (by convert h using 1; simp only [accepting]; omega)
  intro reference key first second mem
  obtain ⟨-, rfl, rfl⟩ : key = 0 ∧ first = (0, 0) ∧ second = (1, 0) := by simpa using mem
  exact ⟨fun e => by simpa using congrFun e 0, rfl, rfl⟩

end LossyFunctions
