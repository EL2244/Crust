import Forrelation.Oracle.Repetition
import Forrelation.Oracle.Tables
import Forrelation.Quantum
import Shared.Complexity.Definitions.CircuitClasses

/-!
# The language is in BQP

We write down the circuit gate by gate. It applies `H`, the signs of `y`, `H`, the signs of `x` and `H` to `|0⟩`, after
which the amplitude of `|0⟩` is `⟨x| H |y⟩`, the forrelation. This is Aaronson's original algorithm. It makes two queries
where the paper's makes one, and in return needs no controlled Hadamard gates, which are not among the standard gates.
-/

noncomputable section
namespace Forrelation
open Complexity Function Matrix Shared.Quantum

theorem languageGate_matrix (O : Lang) (n : ℕ) : (languageGate O n).matrix =
    basisMap fun y : Fin (n + 1) → Bool => update y (Fin.last n) (y (Fin.last n) ^^ atLength O n (Fin.init y)) :=
  congrArg basisMap (funext fun y => (Fin.update_snoc_last ..).symm.trans (congrArg (update · _ _) (Fin.snoc_init_self y)))

theorem isUnitary_languageGate (O : Lang) (n : ℕ) : IsUnitary (languageGate O n).matrix := by
  rw [languageGate_matrix]
  exact isIsometry_basisMap (Involutive.injective fun y => by simp [Fin.init_update_last])

namespace QuantumCircuit

/-! ## The circuit

Qubit 0 receives the answers of the oracle, qubit 1 says which list is asked for, and the next `k` qubits hold a position. -/

/-- A list of standard gates and oracle gates, each with its qubits. -/
abbrev Code : Type := List ((ℕ ⊕ ℕ) × List ℕ)

def negate (i : ℕ) : Code := [(.inl 0, [i])]

def hadamard (i : ℕ) : Code := [(.inl 3, [i])]

/-- A Hadamard gate on each qubit of the position. -/
def transform (k : ℕ) : Code := renumber (· + 2) ((List.range k).map fun i => (.inl 3, [i]))

/-- Ask whether the string on the qubits `1, …, k + 1` is in the oracle, and add the answer to qubit 0. -/
def query (k : ℕ) : Code := [(.inr (k + 1), List.ofFn (fun i : Fin (k + 1) => i.val + 1) ++ [0])]

def circuit (k : ℕ) : Code :=
  negate 0 ++ hadamard 0 ++
  transform k ++ (negate 1 ++ query k ++ negate 1) ++ transform k ++ query k ++ transform k ++
  hadamard 0 ++ negate 0

/-- Run the circuit for the length of the input, and accept if every qubit shows 0. -/
def program : QProgram ℕ (List Bool) fun _ => Bool where
  qubits x := x.length + 2
  code x := circuit x.length
  output _ outcome := outcome.all (!·)

theorem isPolyTime_program : program.IsPolyTime := by
  constructor <;> simp only [program, circuit, negate, hadamard, transform, query, renumber] <;> polytime

/-! ## What each part does -/

variable {O : Lang} {k : ℕ} {χ : Ket (Fin 1 → Bool)} {b : Bool} {φ : Ket (Position k)} {ψ : Ket (Fin (k + 2) → Bool)}

/-- The state to which the gates lead from `ψ`. -/
def run (O : Lang) (code : Code) (ψ : Ket (Fin (k + 2) → Bool)) : Ket (Fin (k + 2) → Bool) :=
  codeOp (Sum.elim numberedGate (languageGate O)) (k + 2) code *ᵥ ψ

def positions (k : ℕ) : Fin k ↪ Fin (k + 2) := ⟨fun i => i.succ.succ, fun _ _ h => by simpa using h⟩

/-- The answer qubit is in the state `χ`, the list `b` is selected, and the position is in the state `φ`. -/
def state (χ : Ket (Fin 1 → Bool)) (b : Bool) (φ : Ket (Position k)) : Ket (Fin (k + 2) → Bool) :=
  fun y => if y 1 = b then χ (fun _ => y 0) * φ (y ∘ positions k) else 0

/-- The state `|−⟩`, which turns an answer into a sign. -/
def minus : Ket (Fin 1 → Bool) := QGate.hadamard.matrix *ᵥ QGate.not.matrix *ᵥ zeros

@[simp] theorem positions_ne_zero (i : Fin k) : positions k i ≠ 0 := Fin.succ_ne_zero i.succ

@[simp] theorem positions_ne_one (i : Fin k) : positions k i ≠ 1 := Fin.succ_succ_ne_one _

theorem run_append (first second : Code) : run O (first ++ second) ψ = run O second (run O first ψ) := by
  simp only [run, codeOp_append, mulVec_mulVec]

theorem run_gate (g : ℕ ⊕ ℕ) (w : Fin (Sum.elim numberedGate (languageGate O) g).arity ↪ Fin (k + 2)) :
    run O [(g, List.ofFn fun i => (w i).val)] ψ = onWires w (Sum.elim numberedGate (languageGate O) g).matrix *ᵥ ψ := by
  rw [run, codeOp_singleton, gateAt_ofFn]

theorem onWires_answer (U : Op (Fin 1 → Bool)) : onWires (wire₁ 0) U *ᵥ state χ b φ = state (U *ᵥ χ) b φ := by
  have factor (χ) : state χ b φ = fun y => χ (y ∘ wire₁ 0) * if y 1 = b then φ (y ∘ positions k) else 0 :=
    funext fun y => (mul_ite_zero ..).symm
  rw [factor, factor, onWires_mulVec_mul _ _ _ fun v y => ?_]
  rw [overwrite_of_notMem _ _ _ (by simp), overwrite_comp_of_disjoint _ _ _ fun _ i => (positions_ne_zero i).symm]

theorem run_negate_answer : run O (negate 0) (state χ b φ) = state (QGate.not.matrix *ᵥ χ) b φ :=
  (run_gate (.inl 0) (wire₁ 0)).trans (onWires_answer _)

theorem run_hadamard_answer : run O (hadamard 0) (state χ b φ) = state (QGate.hadamard.matrix *ᵥ χ) b φ :=
  (run_gate (.inl 3) (wire₁ 0)).trans (onWires_answer _)

theorem run_negate_list : run O (negate 1) (state χ b φ) = state χ (!b) φ := by
  refine (run_gate (.inl 0) (wire₁ 1)).trans ((congrArg (· *ᵥ _) (onWires_not _)).trans ?_)
  rw [basisMap_mulVec_of_involutive fun y => by simp]
  simp [state, comp_def, funext_iff]

theorem run_transform : run O (transform k) (state χ b φ) = state χ b (hadamardTransform (Fin k) *ᵥ φ) := by
  have factor (φ) : state χ b φ = fun y => φ (y ∘ positions k) * if y 1 = b then χ fun _ => y 0 else 0 :=
    funext fun y => by rw [mul_ite_zero, mul_comm, state]
  rw [run, transform, codeOp_renumber (positions k) (fun _ => rfl) (fun _ => by omega), codeOp_hadamards, factor, factor,
    onWires_mulVec_mul _ _ _ fun v y => ?_]
  rw [overwrite_of_notMem _ _ _ (by simp), overwrite_of_notMem _ _ _ (by simp)]

/-- A query multiplies the amplitude of each position by its sign in the selected list. -/
theorem run_query : run O (query k) (state minus b φ) = state minus b fun i => (bitSign (table O k (b, i)) : ℝ) * φ i := by
  obtain ⟨w, first, last⟩ : ∃ w : Fin (k + 2) ↪ Fin (k + 2), (∀ i, w (Fin.castSucc i) = i.succ) ∧ w (Fin.last _) = 0 :=
    ⟨⟨Fin.snoc Fin.succ 0, Fin.snoc_injective_of_injective (Fin.succ_injective _) (by simp)⟩,
      by simp, by simp⟩
  have wires : query k = [(.inr (k + 1), List.ofFn fun i => (w i).val)] := by
    simp only [query, List.ofFn_succ_last (n := k + 1), first, last, Fin.val_succ, Fin.val_zero]
  have question (y : Fin (k + 2) → Bool) : atLength O (k + 1) (Fin.init (y ∘ w)) = table O k (y 1, y ∘ positions k) := by
    rw [atLength, show Fin.init (y ∘ w) = y ∘ Fin.succ from funext fun i => congrArg y (first i), List.ofFn_succ]
    rfl
  have gate : onWires w (languageGate O (k + 1)).matrix =
      basisMap fun y => update y 0 (y 0 ^^ table O k (y 1, y ∘ positions k)) := by
    rw [languageGate_matrix, onWires_basisMap]
    simp only [overwrite_update, question, Function.comp_apply, last]
  have kickback (a c : Bool) : minus (fun _ => a ^^ c) = minus (fun _ => a) * (bitSign c : ℝ) := by
    rw [minus, zeros, basisMap_mulVec_ket, mulVec_ket]
    cases a <;> cases c <;> simp [oneQubit]
  refine wires ▸ (run_gate (.inr (k + 1)) w).trans ((congrArg (· *ᵥ _) gate).trans ?_)
  rw [basisMap_mulVec_of_involutive fun y => by simp [comp_def]]
  simp +contextual [state, comp_def, funext_iff, kickback, mul_assoc]

/-! ## The probability of accepting -/

/-- The amplitude of returning to `|0⟩` is the forrelation. -/
theorem run_circuit : run (k := k) O (circuit k) zeros (fun _ => false) = forr (table O k) := by
  have start : zeros = state zeros false (zeros : Ket (Position k)) := by
    funext y
    have all : (y = fun _ => false) ↔ y 0 = false ∧ y 1 = false ∧ y ∘ positions k = fun _ => false := by
      simp only [funext_iff, Fin.forall_fin_succ]
      rfl
    simp only [zeros, state, ket_apply, all, oneBit_eq_iff]
    split_ifs <;> simp_all
  have clean : QGate.not.matrix *ᵥ QGate.hadamard.matrix *ᵥ minus = zeros := by
    rw [minus, mulVec_mulVec _ QGate.hadamard.matrix, QGate.hadamard_mul_self, one_mulVec, zeros, basisMap_mulVec_ket,
      basisMap_mulVec_ket]
    exact congrArg ket (by decide)
  have row (i : Position k) : hadamardTransform (Fin k) (fun _ => false) i = star (uniformKet _ i) := by
    simp [hadamardTransform_apply, uniformKet]
  simp only [circuit, run_append]
  rw [start, run_negate_answer, run_hadamard_answer, ← minus]
  simp only [run_transform, run_negate_list, run_query, hadamardTransform_mulVec_zeros]
  rw [run_hadamard_answer, run_negate_answer, clean, ← braket_listState, state, ite_eq_left (by rfl), zeros, ket_self, one_mul]
  refine Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  rw [Pi.star_apply, listState, star_mul, ← row]
  exact congrArg _ (Complex.conj_ofReal _).symm

theorem prob_program (x : List Bool) : program.prob (languageGate O) x (· = true) = forr (table O x.length) ^ 2 := by
  have accept (y : Fin (x.length + 2) → Bool) : (List.ofFn y).all (!·) = true ↔ y = fun _ => false := by
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Bool.not_eq_true', funext_iff]
  refine (outcomeProb_congr (run O (circuit x.length) zeros) fun y _ => accept y).trans ?_
  rw [outcomeProb_single, run_circuit, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QuantumCircuit

/-- If the oracle keeps the promise, one run accepts with probability at least 0.36 or at most 0.0001. -/
theorem forrelatedLengths_mem_BQP {O : Lang} (promised : ∀ k, Promised (table O k)) : forrelatedLengths O ∈ BQPWith O := by
  refine inBQPWith_of_weak (isUnitary_languageGate O) QuantumCircuit.isPolyTime_program
    (fun x member => ?_) fun x outside => ?_
  all_goals rw [QuantumCircuit.prob_program]
  · have yes : 3 / 5 ≤ forr (table O x.length) := member
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) yes 2)
  · have no : |forr (table O x.length)| ≤ 1 / 100 := (promised x.length).resolve_left outside
    exact (sq_abs _).ge.trans ((pow_le_pow_left₀ (abs_nonneg _) no 2).trans (by norm_num))

end Forrelation
