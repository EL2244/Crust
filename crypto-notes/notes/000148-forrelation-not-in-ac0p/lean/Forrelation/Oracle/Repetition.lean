import Mathlib
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Quantum.Circuits.Uniform

/-!
# Running copies of a quantum circuit side by side

A circuit is written as a list of gates with the numbers of their qubits, so it is moved to other qubits by renumbering.
Copies on disjoint qubits have independent outcomes, which reduces the error of a uniform algorithm in the usual way.
-/

noncomputable section
namespace Forrelation
open Complexity Function Matrix Shared.Quantum

variable {N M α : Type} {n n' : ℕ}

/-! ## Renumbering the qubits -/

/-- The same circuit, with the qubit `f j` in the role of the qubit `j`. -/
def renumber (f : ℕ → ℕ) (code : List (N × List ℕ)) : List (N × List ℕ) := code.map fun c => (c.1, c.2.map f)

section Renumber
variable (w : Fin n ↪ Fin n') {f : ℕ → ℕ} (inside : ∀ j : Fin n, f j = w j) (outside : ∀ j, f j < n' → j < n)
include inside outside

theorem gateAt_map (g : QGate) (l : List ℕ) : gateAt n' g (l.map f) = onWires w (gateAt n g l) := by
  by_cases valid : ∃ u : Fin g.arity ↪ Fin n, l = List.ofFn fun i => (u i).val
  · obtain ⟨u, rfl⟩ := valid
    rw [gateAt_ofFn, onWires_onWires, ← gateAt_ofFn, List.map_ofFn]
    exact congrArg _ (congrArg _ (funext fun i => inside (u i)))
  -- A gate on an invalid list of qubits does nothing, and the list stays invalid.
  rw [gateAt, gateAt, dite_eq_right valid, onWires_one, dite_eq_right]
  rintro ⟨u, same⟩
  have length : l.length = g.arity := by simpa using congrArg List.length same
  have entry (i : Fin g.arity) : f l[i.val] = u i := by simpa [length] using congrArg (·[i.val]?) same
  refine valid ⟨⟨fun i => ⟨l[i.val], outside _ ((entry i).trans_lt (u i).2)⟩, fun i j e => u.injective (Fin.ext ?_)⟩,
    List.ext_getElem (by simp [length]) fun i _ _ => by rw [List.getElem_ofFn]; rfl⟩
  rw [← entry, ← entry, Fin.mk.inj e]

theorem codeOp_renumber (gate : N → QGate) (code : List (N × List ℕ)) :
    codeOp gate n' (renumber f code) = onWires w (codeOp gate n code) := by
  induction code with
  | nil => exact (onWires_one w).symm
  | cons c code ih => rw [codeOp, onWires_mul, ← ih, ← gateAt_map w inside outside]; rfl

end Renumber

/-! ## Copies -/

/-- `m` copies of a circuit. Qubit `j` of copy `c` has the number `c + m j`. -/
def copies (m : ℕ) (code : List (N × List ℕ)) : List (N × List ℕ) :=
  (List.range m).flatMap fun c => renumber (c + m * ·) code

/-- This numbering. -/
def interleave (m n : ℕ) : Fin m × Fin n ≃ Fin (n * m) := (Equiv.prodComm _ _).trans finProdFinEquiv

theorem codeOp_copies (gate : N → QGate) (m : ℕ) (code : List (N × List ℕ)) :
    codeOp gate (n * m) (copies m code) = onWires (interleave m n).toEmbedding (blockwise fun _ => codeOp gate n code) := by
  suffices first : ∀ t ≤ m, codeOp gate (n * m) ((List.range t).flatMap fun c => renumber (c + m * ·) code) =
      onWires (interleave m n).toEmbedding (blockwise fun c : Fin m => if c.val < t then codeOp gate n code else 1) by
    simpa [copies] using first m le_rfl
  intro t le
  induction t with
  | zero => simp [codeOp, blockwise_one]
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, codeOp_append, ih (Nat.le_of_lt le), List.flatMap_singleton,
      codeOp_renumber (f := (t + m * ·)) ((Embedding.sectR (⟨t, le⟩ : Fin m) (Fin n)).trans (interleave m n).toEmbedding)
        (fun _ => rfl) (fun j lt => Nat.lt_of_mul_lt_mul_left (a := m) (by linarith)),
      ← onWires_onWires, onWires_block, ← onWires_mul, blockwise_mul]
    refine congrArg _ (congrArg _ (funext fun ⟨c, _⟩ => ?_))
    by_cases last : c = t
    · simp [last]
    · simp [last, show c < t + 1 ↔ c < t by omega]

/-- The outcomes of the copies are independent. -/
theorem outcomeProb_copies (gate : N → QGate) (m : ℕ) (code : List (N × List ℕ)) (E : (Fin n → Bool) → Prop) :
    outcomeProb (codeOp gate (n * m) (copies m code) *ᵥ zeros) (fun y => ∀ c, E fun j => y (interleave m n (c, j))) =
      outcomeProb (codeOp gate n code *ᵥ zeros) E ^ m := by
  classical
  obtain ⟨split, parts⟩ : ∃ split : (Fin (n * m) → Bool) ≃ (Fin m → Fin n → Bool),
      ∀ y c, (fun j => y (interleave m n (c, j))) = split y c :=
    ⟨((interleave m n).symm.arrowCongr (.refl _)).trans (Equiv.curry _ _ _), fun _ _ => rfl⟩
  have amplitude (y) :
      (codeOp gate (n * m) (copies m code) *ᵥ zeros) y = ∏ c, (codeOp gate n code *ᵥ zeros) (split y c) := by
    rw [codeOp_copies]
    simp only [zeros, mulVec_ket, onWires_equiv_apply, ← parts]
    rfl
  rw [← Fin.prod_const, outcomeProb_eq, outcomeProb_eq, Finset.prod_univ_sum, Fintype.piFinset_univ, ← split.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_ite_zero, amplitude, norm_prod, Finset.prod_pow]
  simp only [parts]
  congr

/-! ## Reducing the error -/

theorem prob_reject {O : M → QGate} (unitary : ∀ k, IsUnitary (O k).matrix) (P : QProgram M α fun _ => Bool) (a : α) :
    P.prob O a (¬· = true) = 1 - P.prob O a (· = true) := by
  simp only [← P.pr_law O unitary, Law.pr_not]

/-- Run `m` copies of `P`, and accept if one of them does. -/
def anyOf (m : ℕ) (P : QProgram M α fun _ => Bool) : QProgram M α fun _ => Bool where
  qubits a := P.qubits a * m
  code a := copies m (P.code a)
  output a l := decide (∃ c : Fin m, P.output a (List.ofFn fun j : Fin (P.qubits a) => l.getD (c + m * j) false) = true)

theorem prob_anyOf {O : M → QGate} (unitary : ∀ k, IsUnitary (O k).matrix) (m : ℕ) (P : QProgram M α fun _ => Bool) (a : α) :
    (anyOf m P).prob O a (· = true) = 1 - (1 - P.prob O a (· = true)) ^ m := by
  have read (y : Fin (P.qubits a * m) → Bool) (c : Fin m) (j : Fin (P.qubits a)) :
      (List.ofFn y).getD (c + m * j) false = y (interleave m _ (c, j)) := by
    change (List.ofFn y).getD (interleave m _ (c, j)) false = _
    simp
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← prob_reject unitary, ← prob_reject unitary, QProgram.prob,
    ← outcomeProb_copies]
  exact outcomeProb_congr _ fun y _ => by simp only [anyOf, read, decide_eq_true_eq, not_exists]

variable [Coded M] [Coded α]

theorem isPolyTime_anyOf (m : ℕ) {P : QProgram M α fun _ => Bool} (fast : P.IsPolyTime) : (anyOf m P).IsPolyTime := by
  obtain ⟨qubits, code, output⟩ := P
  obtain ⟨_ : PolyTime qubits, _ : PolyTime code, _ : PolyTime fun p : α × List Bool => output p.1 p.2⟩ := fast
  constructor <;> simp only [anyOf, copies, renumber] <;> polytime

/-- To be in BQP, it is enough to accept with probability at least 1/3 or at most 1/9. -/
theorem inBQPWith_of_weak {O : M → QGate} (unitary : ∀ k, IsUnitary (O k).matrix) {A : PromiseProblem α}
    {P : QProgram M α fun _ => Bool} (fast : P.IsPolyTime) (yes : ∀ a ∈ A.yes, 1 / 3 ≤ P.prob O a (· = true))
    (no : ∀ a ∈ A.no, P.prob O a (· = true) ≤ 1 / 9) : InBQPWith O A := by
  refine ⟨anyOf 3 P, isPolyTime_anyOf 3 fast, fun a ha => ?_, fun a ha => ?_⟩ <;> rw [prob_anyOf unitary]
  · have nonneg := (outcomeProb_nonneg _ _).trans_eq (prob_reject unitary P a)
    have : (1 - P.prob O a (· = true)) ^ 3 ≤ (2 / 3) ^ 3 := pow_le_pow_left₀ nonneg (by linarith [yes a ha]) 3
    linarith
  · have : (8 / 9) ^ 3 ≤ (1 - P.prob O a (· = true)) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [no a ha]) 3
    linarith

end Forrelation
